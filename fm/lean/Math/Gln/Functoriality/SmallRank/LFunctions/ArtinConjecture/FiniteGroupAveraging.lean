import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open Matrix
noncomputable section
namespace ArtinSatoTate.FiniteGroupAveraging
variable {N : ℕ}
theorem det_restr {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e g : V →ₗ[ℂ] V) (he : e ∘ₗ e = e) (U : Submodule ℂ V) (hU : U = LinearMap.range e)
    (f : U →ₗ[ℂ] U) (hf : ∀ u : U, (f u : V) = g u) :
    LinearMap.det f = LinearMap.det (g ∘ₗ e + (1 - e)) := by
  have hee : ∀ x, e (e x) = e x := fun x => LinearMap.congr_fun he x
  have hUe : ∀ u : U, e u = u := by
    rintro ⟨u, hu⟩
    rw [hU] at hu
    obtain ⟨y, rfl⟩ := hu
    exact hee y
  have hc : IsCompl U (LinearMap.ker e) := by
    subst hU
    exact (LinearMap.IsIdempotentElem.isCompl (show IsIdempotentElem e from he))
  set E := Submodule.prodEquivOfIsCompl U (LinearMap.ker e) hc with hE
  have key : (g ∘ₗ e + (1 - e)) = (E : (U × LinearMap.ker e) →ₗ[ℂ] V) ∘ₗ
      (LinearMap.prodMap f LinearMap.id) ∘ₗ (E.symm : V →ₗ[ℂ] U × LinearMap.ker e) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u, w⟩, rfl⟩ := E.surjective x
    have hw : e (w : V) = 0 := w.2
    simp [hE, hUe, hf, hw]
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap]
  simp
section avg
variable {H : Type} [Group H] [Fintype H]
def avg (M : H →* Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h, M h
theorem card_ne : (Fintype.card H : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero
theorem mul_avg (M : H →* Matrix (Fin N) (Fin N) ℂ) (g : H) : M g * avg M = avg M := by
  rw [avg, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
theorem avg_idem (M : H →* Matrix (Fin N) (Fin N) ℂ) : avg M * avg M = avg M := by
  conv_lhs => enter [1]; rw [avg]
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [mul_avg]
  simp [Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
theorem range_avg (M : H →* Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.range (avg M).mulVecLin = {u | ∀ h, M h *ᵥ u = u} := by
  ext u
  constructor
  · rintro ⟨y, rfl⟩ h
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_avg]
  · intro hu
    refine ⟨u, ?_⟩
    have hu' : ∀ h, M h *ᵥ u = u := hu
    simp only [Matrix.mulVecLin_apply, avg, Matrix.smul_mulVec, Matrix.sum_mulVec, hu']
    simp [Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
def contragredientMatrixHom (M : H →* Matrix (Fin N) (Fin N) ℂ) : H →* Matrix (Fin N) (Fin N) ℂ where
  toFun h := (M h⁻¹)ᵀ
  map_one' := by simp
  map_mul' a b := by simp [Matrix.transpose_mul]
theorem avg_dual (M : H →* Matrix (Fin N) (Fin N) ℂ) : avg (contragredientMatrixHom M) = (avg M)ᵀ := by
  rw [avg, avg, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun _ => rfl)
end avg
theorem det_on (e A : Matrix (Fin N) (Fin N) ℂ) (x : ℂ) (he : e * e = e)
    (U : Submodule ℂ (Fin N → ℂ)) (hU : U = LinearMap.range e.mulVecLin)
    (f : U →ₗ[ℂ] U) (hf : ∀ u : U, (f u : Fin N → ℂ) = (1 - x • A) *ᵥ (u : Fin N → ℂ)) :
    LinearMap.det f = (1 - x • (A * e)).det := by
  have h1 : e.mulVecLin ∘ₗ e.mulVecLin = e.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, he]
  rw [det_restr e.mulVecLin (1 - x • A).mulVecLin h1 U hU f (fun u => hf u)]
  have h2 : (1 - x • A).mulVecLin ∘ₗ e.mulVecLin + (1 - e.mulVecLin) = (1 - x • (A * e)).mulVecLin := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    abel
  rw [h2, ← Matrix.toLin'_apply', LinearMap.det_toLin']
end ArtinSatoTate.FiniteGroupAveraging
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
section
variable {k : Fld} [NumberField k] {N : ℕ}
def IsAbs (π : UC k) : Prop := ∃ t : ℝ, ∀ v (s : ℂ),
  ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + t * Complex.I))
def dualI (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) : CharactersWithLocalConditions.Gal k →* Mat N ℂ where
  toFun g := ((ρ (IntermediateField.fixingSubgroupEquiv k g))⁻¹).valᵀ
  map_one' := by
    have : IntermediateField.fixingSubgroupEquiv k (1 : CharactersWithLocalConditions.Gal k) = 1 := map_one _
    simp [this]
  map_mul' a b := by
    have : IntermediateField.fixingSubgroupEquiv k (a * b) = _ := map_mul _ a b
    rw [this, map_mul, _root_.mul_inv_rev, Units.val_mul, transpose_mul]; rfl
end
def GodementJacquetLFunction₂ : Prop := ∀ (k : Fld) [NumberField k] (π : UC k), ¬ IsAbs π → ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
  ∀ s : ℂ, x₀ < s.re → HasProd (fun v => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) s)⁻¹) (f s)
def ContragredientHypotheses : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ), Continuous ρ →
  (rep ρ).IsIrreducible → ComplexConjActsByScalars ρ → Continuous (dualI ρ) ∧ Irred (dualI ρ) ∧
    ∀ (v : InfinitePlace k) (c : CharactersWithLocalConditions.Gal k), IsConjAt k v c → ∃ a : ℂ, dualI ρ c = a • 1
def FrobeniusContragredientCompat : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ), Finite ρ.range →
  ∀ (v : Pl k) (V : WeilDeligneRep₂ k (ptV k v).P ℂ N), V.N = 0 →
  (∀ w (g : CharactersWithLocalConditions.Gal k), (g : G) = w.1 → V.ρ w = dualI ρ g) →
  ∃ Φ : FrobAt Qb v, ∀ s, V.InverseLFactor₂ s = Φ.euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
def NonTriv : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ), Continuous ρ →
  ∀ (Φ : ∀ v : Pl k, FrobAt Qb v) (t : ℝ), (∀ v (s : ℂ), (Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
    1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + t * Complex.I))) → ρ = 1
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
namespace DualRepresentation₂

theorem cont_of_open {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Monoid M]
    [TopologicalSpace M] (f : H →* M) (U : Set H) (hU : IsOpen U) (h1 : (1 : H) ∈ U)
    (hf : ∀ u ∈ U, f u = 1) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun x =>
    ⟨(fun y => x⁻¹ * y) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using h1,
      fun y hy => ?_⟩)
  have h2 : f (x⁻¹ * y) = 1 := hf _ hy
  have h3 : y = x * (x⁻¹ * y) := by group
  rw [h3, map_mul, h2, mul_one]

variable {k : Fld} [NumberField k] {N : ℕ}

theorem galois_k : IsGalois k Qb := inferInstance

theorem contragredientGalois_apply (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (g : CharactersWithLocalConditions.Gal k) :
    dualI ρ g = ((ρ (IntermediateField.fixingSubgroupEquiv k g))⁻¹).valᵀ := rfl

theorem cont_dual (h : OpenKer) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) :
    Continuous (dualI ρ) := by
  have := galois_k (k := k)
  obtain ⟨M, hM, h1⟩ := ((h k Qb N ρ).1).1 hc
  have : FiniteDimensional ℚ M := Module.Finite.trans k M
  let M' : IntermediateField ℚ Qb := M.restrictScalars ℚ
  let e : M ≃ₗ[ℚ] M' :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ M' := Module.Finite.equiv e
  refine cont_of_open _ (Subtype.val ⁻¹' (M'.fixingSubgroup : Set G))
    (M'.fixingSubgroup_isOpen.preimage continuous_subtype_val) (one_mem M'.fixingSubgroup) ?_
  intro u hu
  have h2 : IntermediateField.fixingSubgroupEquiv k u ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h3 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu x hx
    exact h3
  rw [contragredientGalois_apply, h1 _ h2]
  simp

theorem pos_of_irr (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hI : (rep ρ).IsIrreducible) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · obtain ⟨a, b, hab⟩ := hI.toNontrivial
    exact (hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))).elim
  · exact h

theorem irr_dual (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hI : (rep ρ).IsIrreducible) :
    Irred (dualI ρ) := by
  refine ⟨pos_of_irr ρ hI, fun V hV => ?_⟩
  have hV' : ∀ (g : Gal(Qb/k)), ∀ v ∈ V, ((ρ g)⁻¹).valᵀ *ᵥ v ∈ V := by
    intro g v hv
    let u : CharactersWithLocalConditions.Gal k := (IntermediateField.fixingSubgroupEquiv k).symm g
    have hu : IntermediateField.fixingSubgroupEquiv k u = g := MulEquiv.apply_symm_apply _ g
    have h1 := hV u v hv
    rw [contragredientGalois_apply, hu] at h1
    exact h1
  let W0 : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {w | ∀ v ∈ V, w ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c a ha v hv => by rw [smul_dotProduct, ha v hv, smul_zero] }
  let W : Subrepresentation (rep ρ) := ⟨W0, fun g w hw v hv => by
    have h1 := hw _ (hV' g⁻¹ v hv)
    have h2 : ((ρ g⁻¹)⁻¹).val = (ρ g).val := by rw [map_inv, inv_inv]
    rw [h2, dotProduct_mulVec, vecMul_transpose] at h1
    exact h1⟩
  rcases hI.eq_bot_or_eq_top W with h | h
  · right
    by_contra hne
    obtain ⟨f, hf, hk⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hw : (fun i => f (Pi.single i 1)) ∈ W.toSubmodule := by
      intro v hv
      have h1 : f v = 0 := hk hv
      rw [LinearMap.pi_apply_eq_sum_univ f v] at h1
      rw [← h1]
      simp only [dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [congrArg Subrepresentation.toSubmodule h] at hw
    have h0 : (fun i => f (Pi.single i 1)) = 0 := (Submodule.mem_bot ℂ).1 hw
    apply hf
    ext i
    simpa using congrFun h0 i
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    have hw : (Pi.single i 1 : Fin N → ℂ) ∈ W.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule h]; trivial
    simpa using hw v hv

theorem scal_dual (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hS : ComplexConjActsByScalars ρ) (v : InfinitePlace k) (c : CharactersWithLocalConditions.Gal k)
    (hc : IsConjAt k v c) : ∃ a : ℂ, dualI ρ c = a • 1 := by
  obtain ⟨φ, -, hφ⟩ := hc
  set σ := IntermediateField.fixingSubgroupEquiv k c with hσ
  have hconj : ComplexEmbedding.IsConj φ σ := by
    ext1 z
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply]
    exact (hφ z).symm
  obtain ⟨a, ha⟩ := hS φ σ hconj
  have hA : (ρ σ).val = a • 1 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_smul, map_one]
    exact ha
  have hB : a • ((ρ σ)⁻¹).val = 1 := by
    have h1 : ((ρ σ)⁻¹).val * (ρ σ).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hA, Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1
  by_cases h0 : a = 0
  · refine ⟨0, ?_⟩
    rw [h0, zero_smul] at hB
    rw [contragredientGalois_apply, ← hσ, zero_smul]
    have h2 : ((ρ σ)⁻¹).val = 0 := by
      rw [← Matrix.mul_one ((ρ σ)⁻¹).val, ← hB, Matrix.mul_zero]
    rw [h2, transpose_zero]
  · refine ⟨a⁻¹, ?_⟩
    rw [contragredientGalois_apply, ← hσ]
    have h2 : ((ρ σ)⁻¹).val = a⁻¹ • 1 := by
      rw [← hB, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [h2, transpose_smul, transpose_one]

end DualRepresentation₂
end ArtinSatoTate
end
end
section
namespace ArtinSatoTate

theorem contragredientHypotheses_of_openKer (h : OpenKer) : ContragredientHypotheses := fun _ _ _ ρ hc hI hS =>
  ⟨DualRepresentation₂.cont_dual h ρ hc, DualRepresentation₂.irr_dual ρ hI, fun v c hv => DualRepresentation₂.scal_dual ρ hS v c hv⟩

end ArtinSatoTate
end
section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.FiniteGroupAveraging
open CharactersWithLocalConditions WeilDeligneTheory
theorem core {N : ℕ} {H : Type} [Group H] [Fintype H] (M : H →* Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) (x : ℂ) (U U' : Submodule ℂ (Fin N → ℂ))
    (hU : ∀ u, u ∈ U ↔ ∀ h, M h *ᵥ u = u) (hU' : ∀ u, u ∈ U' ↔ ∀ h, contragredientMatrixHom M h *ᵥ u = u)
    (f : U →ₗ[ℂ] U) (hf : ∀ u : U, (f u : Fin N → ℂ) = (1 - x • A) *ᵥ (u : Fin N → ℂ))
    (hN : ∀ h, ∃ h', A * M h = M h' * A) :
    detOn (1 - x • Aᵀ) U' = LinearMap.det f := by
  have hs : ∀ v ∈ U', (1 - x • Aᵀ).mulVecLin v ∈ U' := by
    intro v hv
    rw [hU'] at hv ⊢
    intro h
    obtain ⟨h', hh⟩ := hN h⁻¹
    have h1 : contragredientMatrixHom M h * Aᵀ = Aᵀ * contragredientMatrixHom M h'⁻¹ := by
      show (M h⁻¹)ᵀ * Aᵀ = Aᵀ * (M h'⁻¹⁻¹)ᵀ
      rw [inv_inv, ← transpose_mul, ← transpose_mul, hh]
    have h2 : contragredientMatrixHom M h *ᵥ (Aᵀ *ᵥ v) = Aᵀ *ᵥ v := by
      rw [mulVec_mulVec, h1, ← mulVec_mulVec, hv]
    simp only [mulVecLin_apply, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, h2, hv h]
  have e1 : U = LinearMap.range (avg M).mulVecLin := by
    ext u; rw [hU]; exact (Set.ext_iff.1 (range_avg M) u).symm
  have e2 : U' = LinearMap.range (avg (contragredientMatrixHom M)).mulVecLin := by
    ext u; rw [hU']; exact (Set.ext_iff.1 (range_avg (contragredientMatrixHom M)) u).symm
  rw [detOn, dif_pos hs, det_on (avg (contragredientMatrixHom M)) Aᵀ x (avg_idem _) U' e2 _ (fun u => rfl),
    det_on (avg M) A x (avg_idem _) U e1 f hf, avg_dual, ← transpose_mul, ← det_transpose]
  simp only [transpose_sub, transpose_smul, transpose_one, transpose_transpose]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, det_one_sub_mul_comm]
variable {k : Fld} [NumberField k]
omit [NumberField k] in
theorem sm (g : CharactersWithLocalConditions.Gal k) (z : Zb) : (IntermediateField.fixingSubgroupEquiv k g) • z = (g : G) • z := by
  apply RingOfIntegers.ext; rfl
theorem smI (g : CharactersWithLocalConditions.Gal k) (P : Ideal Zb) : (IntermediateField.fixingSubgroupEquiv k g) • P = (g : G) • P := by
  ext z
  have h : (IntermediateField.fixingSubgroupEquiv k g)⁻¹ =
      IntermediateField.fixingSubgroupEquiv k (g⁻¹ : CharactersWithLocalConditions.Gal k) := (map_inv _ _).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h, sm]
  rfl
theorem aux2 {N : ℕ} (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hfin : Finite ρ.range) (v : Pl k)
    (Φ : FrobAt Qb v) (V : WeilDeligneRep₂ k Φ.P ℂ N) (hN : V.N = 0)
    (hV : ∀ w (g : CharactersWithLocalConditions.Gal k), (g : G) = w.1 → V.ρ w = dualI ρ g)
    (hII : LocalInertiaGroup k Φ.P ≤ WW k Φ.P) (φ : WW k Φ.P) (φ' : CharactersWithLocalConditions.Gal k) (h1 : (φ' : G) = φ.1)
    (h2 : φ.1 = Phi k Φ.P)
    (hσ : (Φ.σ : Gal(Qb/k)) = IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k)) (x : ℂ) :
    detOn (1 - x • V.Fr) V.invN = Φ.euler ρ x := by
  let D := MulAction.stabilizer Gal(Qb/k) Φ.P
  let I := Φ.P.inertia D
  let R : I →* GL (Fin N) ℂ := ρ.comp (D.subtype.comp I.subtype)
  have hRf : Finite R.range := by
    have hle : R.range ≤ ρ.range := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  let _ := Fintype.ofFinite R.range
  let M : R.range →* Matrix (Fin N) (Fin N) ℂ := (Units.coeHom _).comp R.range.subtype
  let A : Matrix (Fin N) (Fin N) ℂ := (ρ (Φ.σ : Gal(Qb/k))).val
  have hinvN : V.invN = V.inv := by
    simp [WeilDeligneRep₂.invN, hN]
  have hFr : V.Fr = Aᵀ := by
    have hm : Phi k Φ.P ∈ WW k Φ.P := h2 ▸ φ.2
    have e1 : V.Fr = V.ρ φ := by
      unfold WeilDeligneRep₂.Fr subgroupExtendByZero₃
      rw [dif_pos hm]
      exact congrArg V.ρ (Subtype.ext h2.symm)
    have e2 : IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k) =
      (IntermediateField.fixingSubgroupEquiv k φ')⁻¹ := map_inv _ _
    rw [e1, hV φ φ' h1]
    show ((ρ (IntermediateField.fixingSubgroupEquiv k φ'))⁻¹).valᵀ = (ρ (Φ.σ : Gal(Qb/k))).valᵀ
    rw [hσ, e2, map_inv]
  have hU : ∀ u, u ∈ Representation.invariants (((rep ρ).comp D.subtype).comp I.subtype) ↔
      ∀ h, M h *ᵥ u = u := by
    intro u
    constructor
    · rintro hu ⟨_, i, rfl⟩
      exact hu i
    · intro hu i
      exact hu ⟨R i, i, rfl⟩
  have hU' : ∀ u, u ∈ V.inv ↔ ∀ h, contragredientMatrixHom M h *ᵥ u = u := by
    intro u
    simp only [WeilDeligneRep₂.inv, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec,
      sub_eq_zero]
    constructor
    · rintro hu ⟨_, i, rfl⟩
      let g : CharactersWithLocalConditions.Gal k := (IntermediateField.fixingSubgroupEquiv k).symm i.1.1
      have hg : IntermediateField.fixingSubgroupEquiv k g = i.1.1 := MulEquiv.apply_symm_apply _ _
      have hgI : (g : G) ∈ LocalInertiaGroup k Φ.P := by
        refine Subgroup.mem_inf.2 ⟨fun z => ?_, g.2⟩
        rw [← sm, hg]
        exact i.2 z
      have := hu ⟨g, hII hgI⟩ hgI
      rw [hV _ g rfl] at this
      have e : contragredientMatrixHom M ⟨R i, i, rfl⟩ = dualI ρ g := by
        show ((R i)⁻¹).valᵀ = ((ρ (IntermediateField.fixingSubgroupEquiv k g))⁻¹).valᵀ
        rw [hg]
        rfl
      rw [e]
      exact this
    · intro hu w hw
      have hw' : (w : G) ∈ Ine Φ.P ⊓ CharactersWithLocalConditions.Gal k := hw
      obtain ⟨ha, hb⟩ := Subgroup.mem_inf.1 hw'
      let g : CharactersWithLocalConditions.Gal k := ⟨w.1, hb⟩
      have hgD : IntermediateField.fixingSubgroupEquiv k g ∈ D := by
        rw [MulAction.mem_stabilizer_iff, smI]
        exact Ideal.inertia_le_stabilizer Φ.P ha
      let i : I := ⟨⟨IntermediateField.fixingSubgroupEquiv k g, hgD⟩, fun z => by
        show IntermediateField.fixingSubgroupEquiv k g • z - z ∈ Φ.P
        rw [sm]
        exact ha z⟩
      have := hu ⟨R i, i, rfl⟩
      rw [hV w g rfl]
      exact this
  have hNm : ∀ h, ∃ h', A * M h = M h' * A := by
    rintro ⟨_, i, rfl⟩
    let i' : I := ⟨Φ.σ * i.1 * Φ.σ⁻¹, Subgroup.Normal.conj_mem inferInstance _ i.2 _⟩
    refine ⟨⟨R i', i', rfl⟩, ?_⟩
    have : ρ (Φ.σ : Gal(Qb/k)) * R i = R i' * ρ (Φ.σ : Gal(Qb/k)) := by
      show _ = ρ ((Φ.σ * i.1 * Φ.σ⁻¹ : D) : Gal(Qb/k)) * _
      simp
      rfl
    exact congrArg Units.val this
  rw [hinvN, hFr]
  refine core M A x _ V.inv hU hU' _ (fun u => ?_) hNm
  show (u : Fin N → ℂ) - x • (A *ᵥ (u : Fin N → ℂ)) = _
  simp [sub_mulVec, smul_mulVec]
end ArtinSatoTate.FiniteGroupAveraging
end
end
