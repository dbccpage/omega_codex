import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TraceComputation
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D

theorem gal_build {k : Fld} {N l : ℕ} [Fact l.Prime] {Rw : Rep N (Ql l)} (hR : IsRepQ (Gal k) Rw) :
    ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
      (∀ g ∈ Gal k, (gen r g).val.trace = (Rw g).val.trace) ∧ ∀ g ∈ Gal k, Rw g = 1 → r g = 1 := by
  let ρ₀ : Gal k →* Matrix (Fin N) (Fin N) (Ql l) :=
    { toFun := fun g => (Rw g.1).val
      map_one' := by
        change (Rw 1).val = 1
        rw [IsHom.one hR.1]; rfl
      map_mul' := fun a b => by
        change (Rw (a.1 * b.1)).val = (Rw a.1).val * (Rw b.1).val
        rw [hR.1 _ a.2 _ b.2]; rfl }
  let T : Gal k → Ql l := fun g => (ρ₀ g).trace
  obtain ⟨ρ', htr, hss, s, _, gs, Cs, hfm⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.taylor T (N := N) (fun Q h => h ρ₀)
  let u : Gal k →* GL (Fin N) (Ql l) := ρ'.toHomUnits
  let R' : Rep N (Ql l) := fun g => if h : g ∈ Gal k then u ⟨g, h⟩ else 1
  have hR' : ∀ g (h : g ∈ Gal k), R' g = u ⟨g, h⟩ := fun g h => dif_pos h
  have hv : ∀ g (h : g ∈ Gal k), (R' g).val = ρ' ⟨g, h⟩ := fun g h => by rw [hR' g h]; rfl
  have hcT : ContinuousOn (fun g => (Rw g).val.trace) (Gal k) :=
    (continuous_id.matrix_trace).comp_continuousOn hR.2
  have hrep : IsRepQ (Gal k) R' := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · rw [hR' _ (mul_mem ha hb), hR' a ha, hR' b hb, ← map_mul]; rfl
    · have hc : ContinuousOn (fun g : G => ∑ i, (Rw (g * (gs i).1)).val.trace • Cs i) (Gal k) :=
        continuousOn_finset_sum _ fun i _ => ContinuousOn.smul
          (hcT.comp (continuous_mul_right _).continuousOn fun g hg => mul_mem hg (gs i).2)
          continuousOn_const
      refine hc.congr fun g hg => ?_
      rw [hv g hg, hfm]
      rfl
  obtain ⟨r, hr, X, hX⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat hrep
  have hSS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) R' := fun V hV => by
    obtain ⟨V', h1, h2⟩ := hss V fun x v hv' => by
      have := hV x.1 x.2 v hv'
      rwa [hv x.1 x.2] at this
    exact ⟨V', fun g hg v hv' => by rw [hv g hg]; exact h1 ⟨g, hg⟩ v hv', h2⟩
  have htrR : ∀ g ∈ Gal k, (gen r g).val.trace = (R' g).val.trace := fun g hg => by
    rw [hX g hg]
    simp only [Units.val_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  refine ⟨r, hr, UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso ⟨X, hX⟩ hSS, fun g hg => ?_, fun g hg h1 => ?_⟩
  · rw [htrR g hg, hv g hg, htr]; rfl
  · have hx : ρ₀ ⟨g, hg⟩ = 1 := by
      change (Rw g).val = 1
      rw [h1]; rfl
    have e1 : ρ' ⟨g, hg⟩ = 1 := by
      rw [hfm, ← map_one ρ', hfm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [T, map_mul, hx, one_mul]
    have e2 : R' g = 1 := Units.ext (by rw [hv g hg, e1]; rfl)
    have e3 : gen r g = 1 := by
      rw [hX g hg, e2, mul_one, mul_inv_cancel]
    apply gen_inj
    change gen r g = _
    rw [e3]
    simp

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

theorem rw_build {k : Fld} {N l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module (Ql l) V]
    {W : Submodule (Ql l) V} (b : Module.Basis (Fin N) (Ql l) W) (Fa : G → Module.End (Ql l) V)
    (hW : ∀ g, ∀ x ∈ W, Fa g x ∈ W) (hone : Fa 1 = 1) (hmul : ∀ a ∈ Gal k, ∀ c ∈ Gal k, Fa (a * c) = Fa a * Fa c)
    (hcont : ∀ i j, ContinuousOn (fun g => b.repr ⟨Fa g (b j), hW g _ (b j).2⟩ i) (Gal k)) :
    ∃ Rw : Rep N (Ql l), IsRepQ (Gal k) Rw ∧
      ∀ g ∈ Gal k, (Rw g).val = LinearMap.toMatrix b b ((Fa g).restrict (hW g)) := by
  let A : G → Matrix (Fin N) (Fin N) (Ql l) := fun g => LinearMap.toMatrix b b ((Fa g).restrict (hW g))
  have hA1 : A 1 = 1 := by
    have : (Fa 1).restrict (hW 1) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (by simp [hone])
    simp only [A, this, LinearMap.toMatrix_id]
  have hAm : ∀ a ∈ Gal k, ∀ c ∈ Gal k, A (a * c) = A a * A c := fun a ha c hc => by
    have : (Fa (a * c)).restrict (hW _) = (Fa a).restrict (hW a) ∘ₗ (Fa c).restrict (hW c) :=
      LinearMap.ext fun x => Subtype.ext (by simp [hmul a ha c hc])
    simp only [A, this, LinearMap.toMatrix_comp b b b]
  let u : G → GL (Fin N) (Ql l) := fun g => if h : g ∈ Gal k then
    ⟨A g, A g⁻¹, by rw [← hAm g h _ (inv_mem h), mul_inv_cancel, hA1],
      by rw [← hAm _ (inv_mem h) g h, inv_mul_cancel, hA1]⟩ else 1
  have hu : ∀ g ∈ Gal k, (u g).val = A g := fun g h => by simp only [u, dif_pos h]
  refine ⟨u, ⟨fun a ha c hc => Units.ext ?_, ?_⟩, fun g hg => hu g hg⟩
  · rw [Units.val_mul, hu _ (mul_mem ha hc), hu a ha, hu c hc, hAm a ha c hc]
  · have : ContinuousOn A (Gal k) := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      refine (hcont i j).congr fun g _ => ?_
      simp only [A, LinearMap.toMatrix_apply]
      rfl
    exact this.congr fun g hg => hu g hg

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem galois_fixedBaseChangeEnd_congr {Γ : Type} [Group Γ] {K : Subgroup Γ} {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V₀] [Module F V₀] {R₀ : Γ →* Module.End F V₀} {f f' : Module.End F V₀} (e : f = f')
    (h : CommutesWithGroup R₀ f) (h' : CommutesWithGroup R₀ f') : galoisRestrictFixedVectorsBaseChange L K h = galoisRestrictFixedVectorsBaseChange L K h' := by
  subst e; rfl

theorem galois_fixedBaseChangeEnd_mul {Γ : Type} [Group Γ] {K : Subgroup Γ} {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V₀] [Module F V₀] {R₀ : Γ →* Module.End F V₀} {f f' : Module.End F V₀}
    (h : CommutesWithGroup R₀ f) (h' : CommutesWithGroup R₀ f') : galoisRestrictFixedVectorsBaseChange L K (h.mul h') = galoisRestrictFixedVectorsBaseChange L K h * galoisRestrictFixedVectorsBaseChange L K h' := by
  have : galoisRestrictFixedVectors K (h.mul h') = galoisRestrictFixedVectors K h ∘ₗ galoisRestrictFixedVectors K h' := LinearMap.ext fun y => Subtype.ext rfl
  rw [galoisRestrictFixedVectorsBaseChange, this, LinearMap.baseChange_comp]; rfl

def GaloisOnFixedVectors (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) (g : G) :
    Module.End (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) :=
  if h : g ∈ Gal k then galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h) else 1

theorem galoisOnFixedVectors_of_mem (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) {g : G} (h : g ∈ Gal k) :
    GaloisOnFixedVectors X K g = galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h) := dif_pos h

theorem galoisOnFixedVectors_one (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) : GaloisOnFixedVectors X K 1 = 1 := by
  have h1 : (1 : G) ∈ Gal k := one_mem _
  rw [galoisOnFixedVectors_of_mem X K h1]
  have e := (X.hom (N - 1)).2
  have : galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h1) = galoisRestrictFixedVectorsBaseChange (Ql l) K (CommutesWithGroup.one (R₀ := X.R (N - 1))) := galois_fixedBaseChangeEnd_congr e _ _
  have h2 := galoisRestrictFixedVectorsBaseChange_pow (L := Ql l) (K := K) (CommutesWithGroup.one (R₀ := X.R (N - 1))) 0
  rw [pow_zero] at h2
  rw [this]
  rw [h2]
  exact galois_fixedBaseChangeEnd_congr (by simp) _ _

theorem galoisOnFixedVectors_mul (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) {a c : G} (ha : a ∈ Gal k) (hc : c ∈ Gal k) :
    GaloisOnFixedVectors X K (a * c) = GaloisOnFixedVectors X K a * GaloisOnFixedVectors X K c := by
  rw [galoisOnFixedVectors_of_mem X K ha, galoisOnFixedVectors_of_mem X K hc, galoisOnFixedVectors_of_mem X K (mul_mem ha hc), ← galois_fixedBaseChangeEnd_mul]
  exact galois_fixedBaseChangeEnd_congr ((X.hom (N - 1)).1 a ha c hc) _ _

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem galoisOnFixedVectors_tmul (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) {g : G} (h : g ∈ Gal k) (c : Ql l)
    (x : subgroupFixedVectors K (X.R (N - 1))) : GaloisOnFixedVectors X K g (c ⊗ₜ[ℚ_[l]] x) = c ⊗ₜ[ℚ_[l]] galoisRestrictFixedVectors K (pack_cg X (N - 1) h) x := by
  rw [galoisOnFixedVectors_of_mem X K h]; rfl

theorem continuousOn_galoisOnFixedVectors (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hsm : T.sm K)
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))]
    (φ : (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) →ₗ[Ql l] Ql l) (t : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) :
    ContinuousOn (fun g => φ (GaloisOnFixedVectors X K g t)) (Gal k) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add t t' h h' =>
    simp only [map_add]
    exact h.add h'
  | tmul c x =>
    let bU := Module.finBasis ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))
    let ψ : subgroupFixedVectors K (X.R (N - 1)) →ₗ[ℚ_[l]] Ql l :=
      (φ.restrictScalars ℚ_[l]) ∘ₗ (TensorProduct.mk ℚ_[l] (Ql l) (subgroupFixedVectors K (X.R (N - 1))) 1)
    choose u hu using fun s => LinearMap.exists_extend (bU.coord s)
    have hc : ContinuousOn (fun g => c * ∑ s, algebraMap ℚ_[l] (Ql l) (u s (X.ρ (N - 1) g x)) * ψ (bU s))
        (Gal k) := by
      refine continuousOn_const.fun_mul (continuousOn_finsetSum _ fun s _ => ContinuousOn.fun_mul ?_ continuousOn_const)
      exact (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        (X.cont (N - 1) K hsm x x.2 (u s))
    refine hc.congr fun g hg => ?_
    have hy := pack_cg X (N - 1) hg
    rw [galoisOnFixedVectors_tmul X K hg]
    set y := galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) x
    have e1 : c ⊗ₜ[ℚ_[l]] y = c • ((1 : Ql l) ⊗ₜ[ℚ_[l]] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e2 : φ ((1 : Ql l) ⊗ₜ[ℚ_[l]] y) = ψ y := rfl
    rw [e1, map_smul, e2, smul_eq_mul]
    congr 1
    conv_lhs => rw [← bU.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Algebra.smul_def]
    congr 2
    have := LinearMap.congr_fun (hu s) y
    simpa [y] using this.symm

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem isSubquotientOfBaseChange_of_iso (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    {W : Submodule (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1)))} (b : Module.Basis (Fin N) (Ql l) W)
    (hW : ∀ g, ∀ x ∈ W, GaloisOnFixedVectors X K g x ∈ W) {H : Subgroup G} (hH : H ≤ Gal k) {Rw : Rep N (Ql l)}
    (hRw : ∀ g ∈ Gal k, (Rw g).val = LinearMap.toMatrix b b ((GaloisOnFixedVectors X K g).restrict (hW g)))
    {r₀ : Rep N (Ol l)} (hIso : AutomorphyLiftingStatement.Iso (Gal k) Rw (gen r₀)) :
    IsSubquotientOfBaseChange H (X.ρ (N - 1)) (subgroupFixedVectors K (X.R (N - 1))) (gen r₀) := by
  obtain ⟨Y, hY⟩ := hIso
  let j₀ := (subgroupFixedVectors K (X.R (N - 1))).subtype.baseChange (Ql l)
  have hj : Function.Injective j₀ := by
    have : (j₀ : _ → _) = (subgroupFixedVectors K (X.R (N - 1))).subtype.lTensor (Ql l) := LinearMap.baseChange_eq_ltensor _
    rw [this]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let e := Submodule.equivMapOfInjective j₀ hj W
  let π : W.map j₀ →ₗ[Ql l] (Fin N → Ql l) :=
    (Matrix.toLin' Y.val) ∘ₗ b.equivFun.toLinearMap ∘ₗ e.symm.toLinearMap
  have hkey : ∀ g ∈ Gal k, ∀ w', (X.ρ (N - 1) g).baseChange (Ql l) (j₀ w') = j₀ (GaloisOnFixedVectors X K g w') := fun g hg w' => by
    rw [galoisOnFixedVectors_of_mem X K hg]
    have h1 : (X.ρ (N - 1) g) ∘ₗ (subgroupFixedVectors K (X.R (N - 1))).subtype =
        (subgroupFixedVectors K (X.R (N - 1))).subtype ∘ₗ galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) := rfl
    have h2 := congrArg (LinearMap.baseChange (Ql l)) h1
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
    exact LinearMap.congr_fun h2 w'
  refine ⟨W.map j₀, π, Submodule.map_le_iff_le_comap.2 fun x _ => LinearMap.mem_range_self _ x, ?_, ?_⟩
  · intro t
    refine ⟨e (b.equivFun.symm (Y⁻¹.val *ᵥ t)), ?_⟩
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · intro g hg x
    have hgk := hH hg
    obtain ⟨w, rfl⟩ := e.surjective x
    have e1 : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) = j₀ (GaloisOnFixedVectors X K g w) :=
      hkey g hgk w
    have hm : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) ∈ W.map j₀ := by
      rw [e1]; exact ⟨_, hW g w w.2, rfl⟩
    refine ⟨hm, ?_⟩
    let w₂ : W := ⟨GaloisOnFixedVectors X K g w, hW g w w.2⟩
    have e2 : (⟨_, hm⟩ : W.map j₀) = e w₂ := Subtype.ext e1
    rw [e2]
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    have e3 : b.equivFun w₂ = (Rw g).val *ᵥ b.equivFun w := by
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, hRw g hgk]
      exact (LinearMap.toMatrix_mulVec_repr b b ((GaloisOnFixedVectors X K g).restrict (hW g)) w).symm
    have hconj : (gen r₀ g).val * Y.val = Y.val * (Rw g).val := by
      have h : gen r₀ g * Y = Y * Rw g := by rw [hY g hgk, inv_mul_cancel_right]
      exact congrArg Units.val h
    rw [e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

theorem isOpen_lt_one {E : Type} [Field E] [NumberField E] (w : Pl E) :
    IsOpen {x : Ew E w | Valued.v x < 1} := by
  have := Valued.isOpen_ball (Ew E w) 1
  simpa only [Valuation.restrict_lt_one_iff] using this

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}

theorem lineStabiliser_le_level (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) : LineStabiliser K ψ ≤ K :=
  (Subgroup.closure_le _).2 fun _ ha => ha.1

theorem isOpen_parahoricLevel_of_isOpen [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hcw : Continuous (cwG (C := C) ψ)) : IsOpen (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) := by
  let U₀ : Set (UnitarySimilitudeGroupType B C) := (K : Set (UnitarySimilitudeGroupType B C)) ∩ ⋂ i : Fin N, {a | i ≠ 0 → Valued.v (cw ψ a i 0) < 1}
  have hU : IsOpen U₀ := by
    refine ho.inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      have hc : Continuous fun a : UnitarySimilitudeGroupType B C => cw ψ a i 0 :=
        (continuous_id.matrix_elem i 0).comp (Units.continuous_val.comp hcw)
      exact (isOpen_lt_one w).preimage hc
  have h1 : (1 : UnitarySimilitudeGroupType B C) ∈ U₀ := by
    refine ⟨one_mem _, Set.mem_iInter.2 fun i hi => ?_⟩
    have : cw ψ (1 : UnitarySimilitudeGroupType B C) i 0 = 0 := by
      rw [← LocalHeckeLift.splitComponentGL_val, map_one, Units.val_one, Matrix.one_apply_ne hi]
    simp [this]
  have hsub : U₀ ⊆ LineStabiliser K ψ := fun a ha =>
    Subgroup.subset_closure ⟨ha.1, fun i hi => Set.mem_iInter.1 ha.2 i hi⟩
  exact Subgroup.isOpen_of_mem_nhds (LineStabiliser K ψ) (g := 1)
    (Filter.mem_of_superset (hU.mem_nhds h1) hsub)

theorem isCompact_parahoricLevel_of_isOpen [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) (ho : IsOpen (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C))) :
    IsCompact (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) :=
  hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (lineStabiliser_le_level K ψ)

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

theorem residueCard_ne_zero₆ {E : Type} [Field E] [NumberField E] (w : Pl E) : qw w ≠ 0 := by
  have h := (Ideal.absNorm_eq_zero_iff (I := w.asIdeal)).not.2 w.ne_bot
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

set_option maxHeartbeats 1600000 in
theorem place_trace (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos) (X : Pack T E₀ l)
    (ι : Ql l ≃+* ℂ) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hyp : Hyp k E₀ B N C S) (hsm : T.sm K)
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P)
    (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) (hgen : HasGenericSplitParameters N P) {y₁ : UnitarySimilitudeGroupType B C → ℂ} (hy₁ : y₁ ∈ P ⊓ subgroupFixedVectors K (rt _))
    (hy₁0 : y₁ ≠ 0) (f : LevelHeckeFunctions K →₀ Ql l) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K)
    (hsw : ∀ g, ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i), hk K (X.R i) (sw g).1 x = 0)
    (hEB1 : ∀ x ∈ DoubleCosetFunctions K (Del B C), ∃ c : ℂ, EBf ι f sw x = c • y₁) (hEB2 : EBf ι f sw y₁ = y₁)
    (hE2 : EVf (X.R (N - 1)) f sw * EVf (X.R (N - 1)) f sw = EVf (X.R (N - 1)) f sw)
    (hnil : ∀ (Dw : LevelHeckeFunctions K) (lamL : Ql l), (∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) Dw.1 x = ι lamL • x) →
      ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) Dw * EVf (X.R (N - 1)) f sw -
        lamL • EVf (X.R (N - 1)) f sw) ^ m = 0)
    (hcomm : ∀ g, EVf (X.R (N - 1)) f sw * GaloisOnFixedVectors X K g = GaloisOnFixedVectors X K g * EVf (X.R (N - 1)) f sw)
    {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ) (v : Over k w) (hsp : SplitE E₀ w)
    (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) {σ : G} (hσ : IsFrob k v.P σ) {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hI : IsInc ψ a) {y : UnitarySimilitudeGroupType B C → ℂ} {α : Fin N → ℂ} (hy : y ∈ P) (hy0 : y ≠ 0)
    (hE : EigV w N ((rt _).comp a) y α) {c : UnitarySimilitudeGroupType B C} {z : ℂ} (hcz : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c)
    (hz : rt _ c y = z • y) :
    ∃ r₀, ∀ r, r₀ ≤ r → ∀ h : (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
        (GaloisOnFixedVectors X K σ⁻¹ ^ r) x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw)),
      LinearMap.trace (Ql l) _ ((GaloisOnFixedVectors X K σ⁻¹ ^ r).restrict h) =
        ∑ i, (ι.symm (z * (qw w : ℂ) ^ (N - 1) / α i)) ^ r := by
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  have hq : (qw w : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  obtain ⟨a', hI', -, hccw, hcm'⟩ := hinc w ψ hw
  obtain rfl : a = a' := MonoidHom.ext fun g =>
    LocalHeckeLift.isLocalAtPlace_ext ψ (hI g).1 (hI' g).1 (by rw [(hI g).2, (hI' g).2])
  obtain ⟨D, hD⟩ := hC k w N
  have hKPo := isOpen_parahoricLevel_of_isOpen (K := K) (ψ := ψ) ho hccw
  have hKPc := isCompact_parahoricLevel_of_isOpen (ψ := ψ) hc hKPo
  obtain ⟨Xf, hXf⟩ := (hlev K ho hc).1
  have hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C)) := automorphicForm_fd Xf hXf
  obtain ⟨Xp, hXp⟩ := (hlev _ hKPo hKPc).1
  have hfdP : FiniteDimensional ℂ (DoubleCosetFunctions (LineStabiliser K ψ) (Del B C)) := automorphicForm_fd Xp hXp
  obtain ⟨n, Pj, hPj, hind0, hAF, hAK⟩ := (hlev K ho hc).2.2.2 (LineStabiliser K ψ) (lineStabiliser_le_level K ψ) hKPo
  haveI : ∀ j, FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _)) := fun j =>
    Submodule.finiteDimensional_of_le (inf_fixK_le_AF (hPj j) _)
  obtain ⟨lam, hlam0, hlam⟩ := D_scalar (E₀ := E₀) ho hc hG hI hcm' hP hne hfd hgen hw hD
  have hDw : HFn K (upW K ψ D) :=
    ((sphericalHeckeActionAtPlace_holds k E₀ B N C K w ψ a (UnitarySimilitudeGroupType B C → ℂ) (rt _) ho hc hG hI hcm').2.1 D hD.hf).1
  have hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := by
    obtain ⟨-, c₁, -, h2, hu⟩ := descentField1 w (qw w : ℚ)⁻¹ hsp (inv_ne_zero hq)
    rw [hu c hcz]; exact h2
  have hcr : ∀ r u c', IsUOperatorElement ψ E₀ r u c' → c' = c ^ r := fun r u c' hU => by
    obtain ⟨-, c₀, -, -, hu⟩ := descentField1 w (((qw w : ℚ) ^ r)⁻¹) hsp (inv_ne_zero (pow_ne_zero _ hq))
    have h2 := isOppositeCentral_pow hcz r
    rw [inv_pow] at h2
    rw [hu _ hU.1, hu _ h2]
  have core := core_trace hB1 hB2 hCN X ι hyp hsm hfd M v hsp hG hl hσ hD hI hcm' Pj hPj hind0 hAF hAK hP
    hDw lam hlam hy₁ hy₁0 f sw hsw hEB1 hEB2 hy hy0 hE hcc hcr hz
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 core
  obtain ⟨m, hm⟩ := hnil ⟨upW K ψ D, hDw⟩ (ι.symm lam) (fun x hx => by
    rw [RingEquiv.apply_symm_apply]; exact hlam x hx)
  have hFa : GaloisOnFixedVectors X K σ⁻¹ = galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) (inv_mem hσ.1)) := galoisOnFixedVectors_of_mem X K (inv_mem hσ.1)
  have hDF : genV (Ql l) (X.R (N - 1)) ⟨upW K ψ D, hDw⟩ * GaloisOnFixedVectors X K σ⁻¹ =
      GaloisOnFixedVectors X K σ⁻¹ * genV (Ql l) (X.R (N - 1)) ⟨upW K ψ D, hDw⟩ := by
    rw [hFa]; exact gen_gal_comm _ _
  refine ⟨r₀, fun r hr h => ?_⟩
  have t := SchurDensity.trace_mul_mul_pow_eq_mul_trace_restrict _ _ _ hE2 (hcomm σ⁻¹) hDF (ι.symm lam) m hm r h
  have e := hr₀ r hr
  rw [← hFa, t, map_mul, RingEquiv.apply_symm_apply] at e
  have e2 := mul_left_cancel₀ hlam0 (e.trans (mul_assoc _ _ _))
  apply ι.injective
  rw [e2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, RingEquiv.apply_symm_apply, mul_div_assoc, mul_pow]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

section gen
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {L : Type} [Field L]

theorem act_mul {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (a b : RR K L) :
    act gen (a * b) = act gen a * act gen b := map_mul _ _ _
theorem act_gen {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (g : LevelHeckeFunctions K) :
    act gen (FreeAlgebra.ι L g : RR K L) = gen g := FreeAlgebra.lift_ι_apply _ _

theorem act_iota_mul_mul_iota_eq_sum {M : Type} [AddCommGroup M] [Module L M] {gen : LevelHeckeFunctions K → Module.End L M} {S : Submodule L M}
    (hS : Good gen S) (D : LevelHeckeFunctions K) {z : RR K L} {f : LevelHeckeFunctions K →₀ L} (hz : ∀ x ∈ S, act gen z x = ev gen f x) :
    ∀ x ∈ S, act gen (FreeAlgebra.ι L D * z * FreeAlgebra.ι L D) x =
      ∑ g ∈ f.support, f g • gen (LevelHeckeFunctions.mul D (LevelHeckeFunctions.mul g D)) x := fun x hx => by
  rw [act_mul, act_mul, act_gen, Module.End.mul_apply, Module.End.mul_apply, hz _ (hS.st D x hx)]
  simp only [ev, Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hS.mul D _ x hx, hS.mul g D x hx]

variable {ι : L ≃+* ℂ}

def clHom : FunctionsModuleViaRingEquiv ι Γ →+ (Γ → ℂ) where
  toFun := FunctionsModuleViaRingEquiv.un
  map_zero' := rfl
  map_add' _ _ := rfl

theorem EBf_eq (f : LevelHeckeFunctions K →₀ L) (D : LevelHeckeFunctions K) {z : RR K L}
    (hz : ∀ x ∈ fixedFunctionSubmodule K ι, act (heckeOperatorOnFunctions K ι) z x = ev (heckeOperatorOnFunctions K ι) f x) {x : Γ → ℂ} (hx : x ∈ subgroupFixedVectors K (rt Γ)) :
    EBf ι f (fun g => LevelHeckeFunctions.mul D (LevelHeckeFunctions.mul g D)) x =
      un ((FreeAlgebra.ι L D * z * FreeAlgebra.ι L D : RR K L) • mkB K ι x) := by
  rw [big_act]
  have := act_iota_mul_mul_iota_eq_sum (good_heckeOperatorOnFunctions K ι) D hz (mkB K ι x) hx
  change _ = (act (heckeOperatorOnFunctions K ι) _ (mkB K ι x : FunctionsModuleViaRingEquiv ι Γ)).un
  rw [this]
  have e : ∀ (s : Finset (LevelHeckeFunctions K)) (F : LevelHeckeFunctions K → FunctionsModuleViaRingEquiv ι Γ), (∑ g ∈ s, F g).un = ∑ g ∈ s, (F g).un :=
    fun s F => map_sum (clHom (ι := ι)) F s
  rw [e]
  simp only [EBf, LinearMap.sum_apply, LinearMap.smul_apply, cl_smul, heckeOperatorOnFunctions_toFun]
  rfl

end gen
end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

set_option maxHeartbeats 1600000 in
theorem exists_E (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (X : Pack T E₀ l)
    (ι : Ql l ≃+* ℂ) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hyp : Hyp k E₀ B N C S) (hsm : T.sm K)
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P)
    (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) (hmult : HasMultiplicityOneRegular P) (hgen : HasGenericSplitParameters N P)
    {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ) (v : Over k w) (hsp : SplitE E₀ w)
    (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) (hA : M.Aff) :
    ∃ (f : LevelHeckeFunctions K →₀ Ql l) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K) (y₁ : UnitarySimilitudeGroupType B C → ℂ), y₁ ∈ P ⊓ subgroupFixedVectors K (rt _) ∧ y₁ ≠ 0 ∧
      (∀ g, ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i), hk K (X.R i) (sw g).1 x = 0) ∧
      (∀ x ∈ DoubleCosetFunctions K (Del B C), ∃ c : ℂ, EBf ι f sw x = c • y₁) ∧ EBf ι f sw y₁ = y₁ ∧
      (EVf (X.R (N - 1)) f sw * EVf (X.R (N - 1)) f sw = EVf (X.R (N - 1)) f sw) ∧
      (∀ (Dw : LevelHeckeFunctions K) (lamL : Ql l), (∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) Dw.1 x = ι lamL • x) →
        ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) Dw * EVf (X.R (N - 1)) f sw -
          lamL • EVf (X.R (N - 1)) f sw) ^ m = 0) ∧
      ∀ g, EVf (X.R (N - 1)) f sw * GaloisOnFixedVectors X K g = GaloisOnFixedVectors X K g * EVf (X.R (N - 1)) f sw := by
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  obtain ⟨a, hI, -, -, hcm⟩ := hinc w ψ hw
  obtain ⟨D, hD⟩ := hC k w N
  obtain ⟨Xf, hXf⟩ := (hlev K ho hc).1
  have hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C)) := automorphicForm_fd Xf hXf
  obtain ⟨n, Pj, hPj, -, hAK, -⟩ := (hlev K ho hc).2.2.2 K le_rfl ho
  have hsim := fun P' (h' : ConstU P') => (stSimple (UnitarySimilitudeGroupType B C) K P' P ho hc (const_irr h') (const_irr hP)).1
  obtain ⟨lam, hlam0, hlam⟩ := D_scalar (E₀ := E₀) ho hc hG hI hcm hP hne hfd hgen hw hD
  have hDw : HFn K (upW K ψ D) :=
    ((sphericalHeckeActionAtPlace_holds k E₀ B N C K w ψ a (UnitarySimilitudeGroupType B C → ℂ) (rt _) ho hc hG hI hcm).2.1 D hD.hf).1
  let D₁ : LevelHeckeFunctions K := ⟨upW K ψ D, hDw⟩
  let R₀ := X.R (N - 1)
  let L := Ql l
  have st : ∀ (P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), ConstU P' → ∀ g : LevelHeckeFunctions K, ∀ x ∈ P' ⊓ subgroupFixedVectors K (rt _),
      hk K (rt _) g.1 x ∈ P' ⊓ subgroupFixedVectors K (rt _) := fun P' h g => heckeOperator_mem_inf_fixedVectors h K _ g.2
  let A₀ := heckeStableSubmodule K ι (P ⊓ subgroupFixedVectors K (rt _)) (st P hP)
  haveI : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt _)) := Submodule.finiteDimensional_of_le (inf_fixK_le_AF hP K)
  haveI : IsSimpleModule (RR K L) A₀ := isSimpleModule_heckeStableSubmodule _ hne (hsim P hP)
  haveI : FiniteDimensional L A₀ := finiteDimensional_heckeStableSubmodule _
  let J := {j : Fin n // Pj j ≠ P ∧ Pj j ⊓ subgroupFixedVectors K (rt _) ≠ ⊥}
  let AjS : J → Submodule (RR K L) (Big K ι) := fun j =>
    heckeStableSubmodule K ι (Pj j.1 ⊓ subgroupFixedVectors K (rt _)) (st _ (hPj j.1))
  haveI : ∀ j : J, FiniteDimensional ℂ ↥(Pj j.1 ⊓ subgroupFixedVectors K (rt _)) := fun j =>
    Submodule.finiteDimensional_of_le (inf_fixK_le_AF (hPj j.1) K)
  haveI : ∀ j : J, IsSimpleModule (RR K L) (AjS j) := fun j => isSimpleModule_heckeStableSubmodule _ j.2.2 (hsim _ (hPj j.1))
  haveI : ∀ j : J, FiniteDimensional L (AjS j) := fun j => finiteDimensional_heckeStableSubmodule _
  have hJ : ∀ j : J, ¬ Nonempty (AjS j ≃ₗ[RR K L] A₀) := fun j ⟨e⟩ => by
    obtain ⟨Tm, hT⟩ := iso_of e.symm
    obtain ⟨Φ, hΦ⟩ := (stSimple (UnitarySimilitudeGroupType B C) K P (Pj j.1) ho hc (const_irr hP) (const_irr (hPj j.1))).2 hne Tm hT
    exact j.2.1 (hmult _ (hPj j.1) Φ hΦ)
  have hμ : ι.symm lam ≠ 0 := fun h => hlam0 (by simpa using congrArg ι h)
  let d : RR K L := FreeAlgebra.ι L D₁
  have hd : ∀ a : A₀, d • a = ι.symm lam • a := fun a => by
    apply Subtype.ext; apply underlyingFunction_injective K ι
    change un (d • (a : Big K ι)) = un (ι.symm lam • (a : Big K ι))
    rw [big_gen, un_smul_eq_map_smul, RingEquiv.apply_symm_apply]
    exact hlam _ a.2
  obtain ⟨y₁, hy₁, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let y' : A₀ := ⟨mkB K ι y₁, hy₁⟩
  have hy' : y' ≠ 0 := fun h => hy₁0 (congrArg (fun y : A₀ => un (y : Big K ι)) h)
  obtain ⟨z, i1, i2, i3, i4, i5⟩ := SchurDensity.idem (L := L) (R := RR K L) A₀ (HeckeModuleOf K L _ (genV L R₀))
    (fun j : J => AjS j) hJ d hμ hd hy'
  obtain ⟨f, hf1, hf2⟩ := repr (good_heckeOperator_baseChange (L := L) R₀) (good_heckeOperatorOnFunctions K ι) z
  let sw : LevelHeckeFunctions K → LevelHeckeFunctions K := fun g => LevelHeckeFunctions.mul D₁ (LevelHeckeFunctions.mul g D₁)
  let eR : RR K L := d * z * d
  have hEV : EVf R₀ f sw = act (genV L R₀) eR := LinearMap.ext fun x => by
    rw [act_iota_mul_mul_iota_eq_sum (good_heckeOperator_baseChange R₀) D₁ hf1 x trivial]
    simp [EVf, sw, LinearMap.sum_apply]
  have hEB : ∀ x ∈ subgroupFixedVectors K (rt _), EBf ι f sw x = un (eR • mkB K ι x) := fun x hx => EBf_eq f D₁ hf2 hx
  refine ⟨f, sw, y₁, hy₁, hy₁0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g i hi x hx => heckeOperator_conv_localLift_conv_eq_zero hB1 X hyp hsm M v hsp hG hl hA hI hcm hD g.2 i hi x hx
  · intro x hx
    rw [hAK] at hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ c : ℂ, EBf ι f sw x = c • y₁) hx ?_ ?_ ?_
    · intro j x hx
      by_cases hjP : Pj j = P
      · have hxY : x ∈ P ⊓ subgroupFixedVectors K (rt _) := hjP ▸ hx
        obtain ⟨c, hcc⟩ := i2 ⟨mkB K ι x, hxY⟩
        refine ⟨ι c, ?_⟩
        rw [hEB x hx.2]
        exact congrArg (fun y : A₀ => un (y : Big K ι)) hcc
      · by_cases hb : Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥
        · have : x = 0 := by rw [hb] at hx; exact (Submodule.mem_bot ℂ).1 hx
          exact ⟨0, by rw [this, map_zero, zero_smul]⟩
        · have h4 := i4 ⟨j, hjP, hb⟩ ⟨mkB K ι x, hx⟩
          refine ⟨0, ?_⟩
          rw [hEB x hx.2, zero_smul]
          exact congrArg (fun y : AjS ⟨j, hjP, hb⟩ => un (y : Big K ι)) h4
    · exact ⟨0, by rw [map_zero, zero_smul]⟩
    · rintro x y ⟨c, hc⟩ ⟨c', hc'⟩
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
  · rw [hEB y₁ hy₁.2]
    exact congrArg (fun y : A₀ => un (y : Big K ι)) i3
  · rw [hEV]
    exact LinearMap.ext fun x => i1 x
  · intro Dw lamL hDl
    obtain ⟨m, hm⟩ := i5 (FreeAlgebra.ι L Dw) lamL fun a => by
      apply Subtype.ext; apply underlyingFunction_injective K ι
      change un ((FreeAlgebra.ι L Dw : RR K L) • (a : Big K ι)) = un (lamL • (a : Big K ι))
      rw [big_gen, un_smul_eq_map_smul]
      exact hDl _ a.2
    refine ⟨m, ?_⟩
    rw [hEV]
    have e : act (genV L R₀) eR * genV L R₀ Dw * act (genV L R₀) eR - lamL • act (genV L R₀) eR =
        act (genV L R₀) (eR * FreeAlgebra.ι L Dw * eR - lamL • eR) := by
      simp only [act, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    rw [e]
    have e2 : act (genV L R₀) (eR * FreeAlgebra.ι L Dw * eR - lamL • eR) ^ m =
        act (genV L R₀) ((eR * FreeAlgebra.ι L Dw * eR - lamL • eR) ^ m) := by
      simp only [act, map_pow]
    rw [e2]
    exact LinearMap.ext fun x => hm x
  · intro g
    by_cases hg : g ∈ Gal k
    · rw [hEV, galoisOnFixedVectors_of_mem X K hg]
      exact act_comm (fun g' => gen_gal_comm (pack_cg X (N - 1) hg) g') eR
    · have : GaloisOnFixedVectors X K g = 1 := dif_neg hg
      rw [this, mul_one, one_mul]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

section lin
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V] {W : Submodule L V}

theorem exists_basis_of_finrank (W : Submodule L V) [FiniteDimensional L W] {N : ℕ}
    (h : Module.finrank L W = N) : Nonempty (Module.Basis (Fin N) L W) :=
  ⟨Module.finBasisOfFinrankEq L W h⟩

theorem pow_mem' (F : Module.End L V) (hF : ∀ x ∈ W, F x ∈ W) (r : ℕ) : ∀ x ∈ W, (F ^ r) x ∈ W := by
  induction r with
  | zero => intro x hx; simpa using hx
  | succ r ih =>
    intro x hx
    rw [pow_succ', Module.End.mul_apply]
    exact hF _ (ih x hx)

theorem restrict_coe_pow (F : Module.End L V) (hF : ∀ x ∈ W, F x ∈ W) (r : ℕ) (x : W) :
    (((F.restrict hF) ^ r) x : V) = (F ^ r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl

theorem restrict_pow' (F : Module.End L V) (hF : ∀ x ∈ W, F x ∈ W) (r : ℕ) (h : ∀ x ∈ W, (F ^ r) x ∈ W) :
    (F ^ r).restrict h = F.restrict hF ^ r :=
  LinearMap.ext fun x => Subtype.ext (restrict_coe_pow F hF r x).symm

theorem toMatrix_pow' {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n L W) (G : Module.End L W)
    (r : ℕ) : LinearMap.toMatrix b b G ^ r = LinearMap.toMatrix b b (G ^ r) := by
  induction r with
  | zero => simp [LinearMap.toMatrix_one]
  | succ r ih => rw [pow_succ, ih, pow_succ, LinearMap.toMatrix_mul]

theorem trace_pow_restrict {n : Type} [Fintype n] [DecidableEq n] [FiniteDimensional L W]
    (b : Module.Basis n L W) (F : Module.End L V) (hF : ∀ x ∈ W, F x ∈ W) (r : ℕ)
    (h : ∀ x ∈ W, (F ^ r) x ∈ W) :
    (LinearMap.toMatrix b b (F.restrict hF) ^ r).trace = LinearMap.trace L W ((F ^ r).restrict h) := by
  rw [toMatrix_pow', restrict_pow' F hF r h, LinearMap.trace_eq_matrix_trace L b]

theorem dim_W [IsAlgClosed L] [CharZero L] [FiniteDimensional L W] (F F' : Module.End L V)
    (hF : ∀ x ∈ W, F x ∈ W) (hF' : ∀ x ∈ W, F' x ∈ W) (hinv : F * F' = 1) {N : ℕ} (β : Fin N → L)
    (hβ : ∀ i, β i ≠ 0) (r₀ : ℕ)
    (h : ∀ r, r₀ ≤ r → ∀ hr : (∀ x ∈ W, (F ^ r) x ∈ W),
      LinearMap.trace L W ((F ^ r).restrict hr) = ∑ i, β i ^ r) : Module.finrank L W = N := by
  let b := Module.finBasis L W
  have hAA : LinearMap.toMatrix b b (F.restrict hF) * LinearMap.toMatrix b b (F'.restrict hF') = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have : F.restrict hF * F'.restrict hF' = 1 := LinearMap.ext fun x => Subtype.ext (by
      have := LinearMap.congr_fun hinv (x : V)
      simpa using this)
    rw [this, LinearMap.toMatrix_one]
  have hdet := (Matrix.isUnit_det_of_right_inverse hAA).ne_zero
  refine (SchurDensity.charpoly_eq_prod_of_trace_pow _ hdet β hβ r₀ fun r hr => ?_).1
  rw [trace_pow_restrict b F hF r (pow_mem' F hF r), h r hr]

end lin

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem Fa_map_pow (X : Pack T E₀ l) (K : Subgroup (UnitarySimilitudeGroupType B C)) {g : G} (hg : g ∈ Gal k) (r : ℕ) :
    GaloisOnFixedVectors X K (g ^ r) = GaloisOnFixedVectors X K g ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, galoisOnFixedVectors_one]
  | succ r ih => rw [pow_succ, pow_succ, galoisOnFixedVectors_mul X K (pow_mem hg r) hg, ih]

theorem Fa_eq_one_of_fixes (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)} {g : G} (hg : g ∈ Gal k)
    (h : ∀ x ∈ subgroupFixedVectors K (X.R (N - 1)), X.ρ (N - 1) g x = x) : GaloisOnFixedVectors X K g = 1 := by
  rw [galoisOnFixedVectors_of_mem X K hg]
  have : galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (h x x.2)
  rw [galoisRestrictFixedVectorsBaseChange, this, LinearMap.baseChange_id]; rfl

theorem aff_data (hS : StSoft) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hyp : Hyp k E₀ B N C S) (hsm : T.sm K)
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥)
    {w : Pl k} {ψ : Spl B N w} (hsp : SplitE E₀ w) (hG : GoodAt E₀ K ψ) :
    ∃ (a : GLw w N →* UnitarySimilitudeGroupType B C) (y : UnitarySimilitudeGroupType B C → ℂ) (α : Fin N → ℂ) (c : UnitarySimilitudeGroupType B C) (z : ℂ), IsInc ψ a ∧ y ∈ P ∧
      y ≠ 0 ∧ EigV w N ((rt _).comp a) y α ∧ IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c ∧ rt _ c y = z • y := by
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  obtain ⟨a, hI, -, -, hcm⟩ := hinc w ψ hw
  obtain ⟨Xf, hXf⟩ := (hlev K ho hc).1
  have hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C)) := automorphicForm_fd Xf hXf
  obtain ⟨α, hα⟩ := eig_const (E₀ := E₀) ho hc hG hI hcm hP hne hfd
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hq : (qw w : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  obtain ⟨-, c, hcz, hcc, -⟩ := descentField1 w (qw w : ℚ)⁻¹ hsp (inv_ne_zero hq)
  haveI : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt _)) := Submodule.finiteDimensional_of_le (inf_fixK_le_AF hP K)
  have hcg : CommutesWithGroup (rt (UnitarySimilitudeGroupType B C)) (rt _ c) := fun a => by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hcc a]
  obtain ⟨z, hz⟩ := scalar_of_comm hne (heckeOperator_mem_inf_fixedVectors hP K)
    (stSimple (UnitarySimilitudeGroupType B C) K P P ho hc (const_irr hP) (const_irr hP)).1 (rt _ c)
    (fun x hx => ⟨hP.2.2.1 c x hx.1, rt_center_mem_fixK hcc hx.2⟩)
    (fun φ hφ x _ => LinearMap.congr_fun (hcg.hk hφ) x)
  exact ⟨a, y, α, c, z, hI, hy.1, hy0, hα y hy, hcz, hz y hy⟩

theorem beta_ne (hS : StSoft) (hyp : Hyp k E₀ B N C S) {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hgen : HasGenericSplitParameters N P)
    (ι : Ql l ≃+* ℂ) {w : Pl k} {ψ : Spl B N w} (hsp : SplitE E₀ w) {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hI : IsInc ψ a) {y : UnitarySimilitudeGroupType B C → ℂ} {α : Fin N → ℂ} (hy : y ∈ P) (hy0 : y ≠ 0)
    (hE : EigV w N ((rt _).comp a) y α) {c : UnitarySimilitudeGroupType B C} {z : ℂ} (hz : rt _ c y = z • y) (i : Fin N) :
    ι.symm (z * (qw w : ℂ) ^ (N - 1) / α i) ≠ 0 := by
  obtain ⟨-, -, -, descentField1, -⟩ := hS k E₀ B N C S hyp
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  have hz0 : z ≠ 0 := fun h => hy0 (by
    have e : rt _ c⁻¹ (rt _ c y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hz, h, zero_smul, map_zero] at e
    exact e.symm)
  have hα : α i ≠ 0 := fun h => by
    have := hgen w ψ a y α hw hI hy hy0 hE i i
    rw [h, mul_zero] at this
    exact this rfl
  have hq : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  intro h
  have h2 := congrArg ι h
  rw [RingEquiv.apply_symm_apply, map_zero] at h2
  exact div_ne_zero (mul_ne_zero hz0 (pow_ne_zero _ hq)) hα h2

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura
open UnitarySimilitudeShimura.D

theorem tr_iso {N l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep N (Ql l)} {r : Rep N (Ol l)}
    (h : AutomorphyLiftingStatement.Iso H R (gen r)) {g : G} (hg : g ∈ H) : (gen r g).val.trace = (R g).val.trace := by
  obtain ⟨X, hX⟩ := h
  rw [hX g hg]
  simp only [Units.val_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem gen_pow {N l : ℕ} [Fact l.Prime] {k : Fld} {r : Rep N (Ol l)} (hr : IsRep (Gal k) r) {g : G}
    (hg : g ∈ Gal k) (m : ℕ) : (gen r g).val ^ m = (gen r (g ^ m)).val := by
  induction m with
  | zero =>
    have : gen r 1 = 1 := by simp [gen, IsHom.one hr.1]
    simp [this]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    have : gen r (g ^ m * g) = gen r (g ^ m) * gen r g := by
      simp only [gen, hr.1 _ (pow_mem hg m) _ hg, map_mul]
    rw [this]; rfl

set_option maxHeartbeats 1600000 in
theorem stD (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos) (hCr : CrystallineSemisimplificationTwist) : StD := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S I T l _ ι K P hyp hFull ⟨X⟩ hsm hP hne hmult hgen
  haveI : FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1))) := X.fd (N - 1) K hsm
  have hfin : {w : Pl k | ((l : ℕ) : 𝓞 k) ∈ w.asIdeal}.Finite := by
    have hl0 : ((l : ℕ) : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hI : Ideal.span {((l : ℕ) : 𝓞 k)} ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hl0
    exact (Ideal.finite_factors hI).subset fun w hw => Ideal.dvd_span_singleton.2 hw
  obtain ⟨w, hw, ψ, hsp, hG, M, hA⟩ := (hFull K hsm).2 hfin.toFinset
  have hwl : ((l : ℕ) : 𝓞 k) ∉ w.asIdeal := fun h => hw (hfin.mem_toFinset.2 h)
  obtain ⟨Pm, hPm, hund⟩ := WeilDeligneTheory.exists_over k w
  let v : Over k w := ⟨Pm, hPm, hund.symm⟩
  have hl : (l : Zb) ∉ v.P := fun h => hwl (by
    rw [← hund, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨σ, hσ⟩ := exists_frob k v.P
  obtain ⟨f, sw, y₁, hy₁, hy₁0, hsw, hEB1, hEB2, hE2, hnil, hcomm⟩ :=
    exists_E hS hC hB1 X ι hyp hsm hP hne hmult hgen M v hsp hG hl hA
  have hW : ∀ g, ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
      GaloisOnFixedVectors X K g x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨GaloisOnFixedVectors X K g t, LinearMap.congr_fun (hcomm g) t⟩
  obtain ⟨a, y, α, c, z, hI, hy, hy0, hE, hcz, hz⟩ := aff_data (T := T) hS hyp hsm hP hne hsp hG
  obtain ⟨r₀, hr₀⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm hP hne hgen hy₁ hy₁0 f sw hsw hEB1 hEB2
    hE2 hnil hcomm M v hsp hG hl hσ hI hy hy0 hE hcz hz
  have hinv : GaloisOnFixedVectors X K σ⁻¹ * GaloisOnFixedVectors X K σ = 1 := by
    rw [← galoisOnFixedVectors_mul X K (inv_mem hσ.1) hσ.1, inv_mul_cancel, galoisOnFixedVectors_one]
  have hfr : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f sw)) = N :=
    dim_W (GaloisOnFixedVectors X K σ⁻¹) (GaloisOnFixedVectors X K σ) (hW _) (hW _) hinv _ (beta_ne hS hyp hgen ι hsp hI hy hy0 hE hz) r₀ hr₀
  obtain ⟨b⟩ := exists_basis_of_finrank _ hfr
  have hEid : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw), EVf (X.R (N - 1)) f sw x = x := by
    rintro _ ⟨t, rfl⟩; exact LinearMap.congr_fun hE2 t
  have hcont : ∀ i j, ContinuousOn (fun g => b.repr ⟨GaloisOnFixedVectors X K g (b j), hW g _ (b j).2⟩ i) (Gal k) := fun i j => by
    have h := continuousOn_galoisOnFixedVectors X hsm ((b.coord i) ∘ₗ (EVf (X.R (N - 1)) f sw).rangeRestrict) (b j : _)
    refine h.congr fun g _ => ?_
    have e : (EVf (X.R (N - 1)) f sw).rangeRestrict (GaloisOnFixedVectors X K g (b j)) = ⟨GaloisOnFixedVectors X K g (b j), hW g _ (b j).2⟩ :=
      Subtype.ext (hEid _ (hW g _ (b j).2))
    simp only [LinearMap.comp_apply, e, Module.Basis.coord_apply]
  obtain ⟨Rw, hRw1, hRw2⟩ := rw_build b (GaloisOnFixedVectors X K) hW (galoisOnFixedVectors_one X K) (fun a ha c hc => galoisOnFixedVectors_mul X K ha hc) hcont
  obtain ⟨r₁, hr₁, hiso⟩ := IdempotentLifting₂.lat hRw1
  obtain ⟨r, hr, hss, htr, htriv⟩ := gal_build hRw1
  refine ⟨r, hr, hss, fun w' ψ' M' v' hsp' hG' => ⟨fun hl' => ?_, fun hl' a' y' α' c' z' hI' hy' hy0' hE' hcz' hz' => ?_⟩⟩
  · have hloc : loc k v'.P ≤ Gal k := inf_le_right
    have hsub := isSubquotientOfBaseChange_of_iso X b hW hloc hRw2 hiso
    have hrep : IsRep (loc k v'.P) r₁ := ⟨fun a ha c hc => hr₁.1 a (hloc ha) c (hloc hc), hr₁.2.mono hloc⟩
    have hcb := X.cris K w' ψ' M' v' (N - 1) N r₁ hsm hl' hrep hsub
    refine (hCr l k v'.P N (N - 1) r₁ r hr₁ hr hcb).1 hss fun g hg => ?_
    apply Subtype.ext
    rw [← IdempotentLifting₂.tr_gen, ← IdempotentLifting₂.tr_gen, htr g hg, tr_iso hiso hg]
  · refine ⟨fun g hg => htriv g hg.2 (Units.ext ?_), fun φ hφ => ?_⟩
    · have hF := Fa_eq_one_of_fixes X hg.2 (X.unr K w' ψ' M' v' hsm hl' (N - 1) g hg)
      have e : (GaloisOnFixedVectors X K g).restrict (hW g) = LinearMap.id :=
        LinearMap.ext fun x => Subtype.ext (by simp [hF])
      rw [hRw2 g hg.2, e, LinearMap.toMatrix_id]; rfl
    · obtain ⟨r₂, hr₂⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm hP hne hgen hy₁ hy₁0 f sw hsw hEB1 hEB2
        hE2 hnil hcomm M' v' hsp' hG' hl' hφ hI' hy' hy0' hE' hcz' hz'
      have htrace : ∀ m, r₂ ≤ m → ((gen r φ⁻¹).val ^ m).trace =
          ∑ i, (ι.symm (z' * (qw w' : ℂ) ^ (N - 1) / α' i)) ^ m := fun m hm => by
        have hg := pow_mem (inv_mem hφ.1) m
        have e := Fa_map_pow X K (inv_mem hφ.1) m
        have h' : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
            (GaloisOnFixedVectors X K φ⁻¹ ^ m) x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := fun x hx => by
          rw [← e]; exact hW _ x hx
        have e2 : (GaloisOnFixedVectors X K (φ⁻¹ ^ m)).restrict (hW _) = (GaloisOnFixedVectors X K φ⁻¹ ^ m).restrict h' :=
          LinearMap.ext fun x => Subtype.ext (by simp only [LinearMap.coe_restrict_apply, e])
        rw [gen_pow hr (inv_mem hφ.1), htr _ hg, hRw2 _ hg, ← LinearMap.trace_eq_matrix_trace, e2]
        exact hr₂ m hm h'
      have hdet : (gen r φ⁻¹).val.det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (gen r φ⁻¹))).ne_zero
      obtain ⟨-, hcp⟩ := SchurDensity.charpoly_eq_prod_of_trace_pow _ hdet _ (beta_ne hS hyp hgen ι hsp' hI' hy' hy0' hE' hz') r₂ htrace
      rw [hcp, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp

end UnitarySimilitudeShimura
end
end
