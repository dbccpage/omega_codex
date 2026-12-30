import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteExtensionCoefficients
set_option autoImplicit false

open scoped Matrix

namespace ArtinGaloisProofs.LimitEulerDescent
noncomputable section

section Sol
variable (K L : Type) [Field K] [Field L] [Algebra K L] {n : Type} [Fintype n]
  (S : Set (Matrix n n K))

def commonFixedVectors₂ : Submodule K (n → K) where
  carrier := {y | ∀ M ∈ S, M *ᵥ y = y}
  zero_mem' := fun M _ => by simp
  add_mem' := fun {x y} hx hy M hM => by rw [Matrix.mulVec_add, hx M hM, hy M hM]
  smul_mem' := fun c x hx M hM => by rw [Matrix.mulVec_smul, hx M hM]

def commonFixedVectorsBaseChange : Submodule L (n → L) where
  carrier := {x | ∀ M ∈ S, (M.map (algebraMap K L)) *ᵥ x = x}
  zero_mem' := fun M _ => by simp
  add_mem' := fun {x y} hx hy M hM => by rw [Matrix.mulVec_add, hx M hM, hy M hM]
  smul_mem' := fun c x hx M hM => by rw [Matrix.mulVec_smul, hx M hM]

theorem finrank_sol : Module.finrank L (commonFixedVectorsBaseChange K L S) = Module.finrank K (commonFixedVectors₂ K S) := by
  classical
  set r := Module.finrank K (commonFixedVectors₂ K S)
  let B := Module.finBasis K (commonFixedVectors₂ K S)
  let κ := Module.Basis.ofVectorSpace K L
  let φ : (n → K) → (n → L) := fun y k => algebraMap K L (y k)
  have hφ : ∀ y ∈ commonFixedVectors₂ K S, φ y ∈ commonFixedVectorsBaseChange K L S := by
    intro y hy M hM
    funext k
    have := congrArg (fun z : n → K => algebraMap K L (z k)) (hy M hM)
    simpa [φ, Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  have hrep : ∀ (c : L) (a : K) (m : _), κ.repr (c * algebraMap K L a) m = a * κ.repr c m := by
    intro c a m
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    rfl
  let f : Fin r → commonFixedVectorsBaseChange K L S := fun i => ⟨φ (B i), hφ _ (B i).2⟩
  have hli : LinearIndependent L f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∀ m, ∀ j, κ.repr (g j) m = 0 := by
      intro m
      have hB := Fintype.linearIndependent_iff.1 B.linearIndependent (fun j => κ.repr (g j) m)
      refine hB (Subtype.ext (funext fun k => ?_))
      have := congrArg (fun z : commonFixedVectorsBaseChange K L S => κ.repr ((z : n → L) k) m) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, φ,
        map_sum, Finsupp.coe_finsetSum, hrep, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero,
        Finsupp.coe_zero] at this
      simpa [mul_comm] using this
    exact κ.repr.map_eq_zero_iff.1 (Finsupp.ext fun m => h1 m i)
  have hsp : ⊤ ≤ Submodule.span L (Set.range f) := by
    rintro ⟨x, hx⟩ -
    let y : _ → n → K := fun m k => κ.repr (x k) m
    have hy : ∀ m, y m ∈ commonFixedVectors₂ K S := by
      intro m M hM
      funext k
      have := congrArg (fun z : n → L => κ.repr (z k) m) (hx M hM)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply, mul_comm (algebraMap K L _), hrep] at this
      simpa [y, Matrix.mulVec, dotProduct] using this
    have hym : ∀ m, (⟨φ (y m), hφ _ (hy m)⟩ : commonFixedVectorsBaseChange K L S) ∈ Submodule.span L (Set.range f) := by
      intro m
      have e : (⟨φ (y m), hφ _ (hy m)⟩ : commonFixedVectorsBaseChange K L S) = ∑ j, algebraMap K L (B.repr ⟨y m, hy m⟩ j) • f j := by
        apply Subtype.ext
        funext k
        have h2 := congrArg (fun z : commonFixedVectors₂ K S => algebraMap K L ((z : n → K) k)) (B.sum_repr ⟨y m, hy m⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          map_sum, map_mul] at h2
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, φ]
        rw [← h2]
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let T := Finset.univ.biUnion fun k => (κ.repr (x k)).support
    have ex : (⟨x, hx⟩ : commonFixedVectorsBaseChange K L S) = ∑ m ∈ T, κ m • (⟨φ (y m), hφ _ (hy m)⟩ : commonFixedVectorsBaseChange K L S) := by
      apply Subtype.ext
      funext k
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, y]
      have hk := κ.linearCombination_repr (x k)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun k => (κ.repr (x k)).support) (Finset.mem_univ k)) (fun m a => a • κ m)
        (fun m _ => zero_smul K _)] at hk
      conv_lhs => rw [← hk]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, mul_comm]
    rw [ex]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hym m)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
end Sol

open ArtinSoluble.P PadicHodge
open ArtinGalois.TateEulerLimit
variable {p : ℕ} [Fact p.Prime]

theorem invariants_baseChange {E : IntermediateField ℚ_[p] (Qp p)} {H : Subgroup (Γ p)} {V U : Type} [AddCommGroup V]
    [Module E V] [AddCommGroup U] [Module (Qp p) U] {ρE : Γ p → Module.End E V} {ρ : Γ p → Module.End (Qp p) U}
    {ι : V →+ U} (h : IsBC p (E := E) (H := H) ρE ρ ι) :
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) = Module.finrank E (galoisInvariantsSpan H ρE) := by
  classical
  obtain ⟨nn, b, li, sp⟩ := h.basis
  let Bq : Module.Basis (Fin nn) (Qp p) U := Module.Basis.mk li sp.ge
  have hBq : ∀ i, Bq i = ι (b i) := fun i => Module.Basis.mk_apply li sp.ge i
  have hι : ∀ v, Bq.equivFun (ι v) = fun k => (b.repr v k : Qp p) := by
    intro v
    have e : ι v = Bq.equivFun.symm (fun k => (b.repr v k : Qp p)) := by
      rw [Module.Basis.equivFun_symm_apply]
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.smul, hBq]
    rw [e, LinearEquiv.apply_symm_apply]
  let ME : Γ p → Matrix (Fin nn) (Fin nn) E := fun g => LinearMap.toMatrix b b (ρE g)
  let S : Set (Matrix (Fin nn) (Fin nn) E) := {M | ∃ g ∈ H, M = ME g}
  have keyE : ∀ g v, b.equivFun (ρE g v) = ME g *ᵥ b.equivFun v := by
    intro g v
    simp only [Module.Basis.equivFun_apply, ME, LinearMap.toMatrix_mulVec_repr]
  have keyQ : ∀ g ∈ H, ∀ u, Bq.equivFun (ρ g u) = (ME g).map (algebraMap E (Qp p)) *ᵥ Bq.equivFun u := by
    intro g hg u
    have hm : LinearMap.toMatrix Bq Bq (ρ g) = (ME g).map (algebraMap E (Qp p)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, hBq, h.comm g hg, Matrix.map_apply, ← Module.Basis.equivFun_apply, hι]
      simp [ME, LinearMap.toMatrix_apply]
    rw [← hm]
    simp only [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  have h1 : ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ = (commonFixedVectorsBaseChange E (Qp p) S).comap Bq.equivFun.toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.2 fun u hu => ?_
      rintro M ⟨g, hg, rfl⟩
      show (ME g).map (algebraMap E (Qp p)) *ᵥ Bq.equivFun u = Bq.equivFun u
      rw [← keyQ g hg u, hu g hg]
    · intro u hu
      refine Submodule.subset_span fun g hg => Bq.equivFun.injective ?_
      rw [keyQ g hg u]
      exact hu (ME g) ⟨g, hg, rfl⟩
  have h2 : galoisInvariantsSpan H ρE = (commonFixedVectors₂ E S).comap b.equivFun.toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.2 fun v hv => ?_
      rintro M ⟨g, hg, rfl⟩
      show ME g *ᵥ b.equivFun v = b.equivFun v
      rw [← keyE g v, hv g hg]
    · intro v hv
      refine Submodule.subset_span fun g hg => b.equivFun.injective ?_
      rw [keyE g v]
      exact hv (ME g) ⟨g, hg, rfl⟩
  rw [h1, h2, Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, finrank_sol]

theorem eps_coe (E : IntermediateField ℚ_[p] (Qp p)) (g : Γ p) : ((cyclotomicCharInExtension E g : E) : Qp p) = (epsL g : Qp p) := by
  simp only [cyclotomicCharInExtension, epsL, Units.coe_map]
  change algebraMap ℚ_[p] (Qp p) _ = algebraMap ℤ_[p] (Qp p) _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem dual_baseChange {E : IntermediateField ℚ_[p] (Qp p)} {H : Subgroup (Γ p)} {V U : Type} [AddCommGroup V]
    [Module E V] [AddCommGroup U] [Module (Qp p) U] {ρE : Γ p → Module.End E V} {ρ : Γ p → Module.End (Qp p) U}
    {ι : V →+ U} (h : IsBC p (E := E) (H := H) ρE ρ ι) :
    ∃ ι' : Module.Dual E V →+ Module.Dual (Qp p) U,
      IsBC p (E := E) (H := H) (twistedDualRepOverField (cyclotomicCharInExtension E) ρE) (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) ι' := by
  classical
  obtain ⟨nn, b, li, sp⟩ := h.basis
  let Bq : Module.Basis (Fin nn) (Qp p) U := Module.Basis.mk li sp.ge
  have hBq : ∀ i, Bq i = ι (b i) := fun i => Module.Basis.mk_apply li sp.ge i
  let ι' : Module.Dual E V →+ Module.Dual (Qp p) U :=
    { toFun := fun φ => Bq.constr (Qp p) (fun k => ((φ (b k) : E) : Qp p))
      map_zero' := by
        rw [show (fun k => (((0 : Module.Dual E V) (b k) : E) : Qp p)) = 0 from funext fun k => by simp, map_zero]
      map_add' := fun φ ψ => by
        rw [← map_add]
        congr 1 }
  have hev : ∀ φ k, ι' φ (Bq k) = ((φ (b k) : E) : Qp p) := fun φ k => Bq.constr_basis _ _ _
  have hιv : ∀ φ v, ι' φ (ι v) = ((φ v : E) : Qp p) := by
    intro φ v
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum, map_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.smul, map_smul, ← hBq, hev, map_smul, smul_eq_mul, smul_eq_mul, IntermediateField.coe_mul]
  refine ⟨ι', ⟨fun c φ => Bq.ext fun k => ?_, ⟨nn, b.dualBasis, ?_⟩, fun g hg φ => Bq.ext fun k => ?_⟩⟩
  · rw [hev, LinearMap.smul_apply, LinearMap.smul_apply, hev, smul_eq_mul, smul_eq_mul, IntermediateField.coe_mul]
  · have hd : ⇑ι' ∘ ⇑b.dualBasis = ⇑Bq.dualBasis := by
      funext i
      refine Bq.ext fun k => ?_
      simp only [Function.comp_apply, hev, Module.Basis.dualBasis_apply_self]
      split_ifs <;> simp
    rw [hd]
    exact ⟨Bq.dualBasis.linearIndependent, Bq.dualBasis.span_eq⟩
  · rw [hBq]
    show (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ g (ι' φ)) (ι (b k)) = (ι' (twistedDualRepOverField (cyclotomicCharInExtension E) ρE g φ)) (ι (b k))
    rw [hιv]
    simp only [ArtinGalois.TateSenFontaineInputs.tateDualRep, twist, twistedDualRepOverField, LinearMap.smul_apply, LinearMap.dualMap_apply, smul_eq_mul]
    rw [h.comm _ (H.inv_mem hg), hιv, IntermediateField.coe_mul, eps_coe]

theorem baseChangeInvariants_holds : InvariantsBaseChangeDimension p := by
  intro E H V U _ _ _ _ _ _ ρE ρ ι _ _ _ _ h
  obtain ⟨ι', h'⟩ := dual_baseChange h
  exact ⟨invariants_baseChange h, invariants_baseChange h'⟩

end
end ArtinGaloisProofs.LimitEulerDescent

theorem ArtinGaloisProofs.LimitEulerDescent.baseChangeInvariantsAllPrimes_holds : ArtinGalois.TateEulerLimit.BCInvC := fun q _ => ArtinGaloisProofs.LimitEulerDescent.baseChangeInvariants_holds (p := q)
