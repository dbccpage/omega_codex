import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PoleDivisor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : CoordinatisedFunctionField k)
theorem neg_two_mul_pv_le_ordw_dx (a : M.F) (P : M.FunctionFieldPlace) : -(2 * M.pv a P) ≤ formOrder₂ P (dx k M.F a) := by
  rw [M.pv_apply_eq_max_neg_ord]
  by_cases h : a ∈ P.1
  · have := ordw_dx_nonneg_of_mem P h; omega
  · have h1 := (mem_iff_ord P a).not.1 h
    rw [(ordw_dx_eq_ord_sub_one P (by omega : ord P a ≠ 0)).2]; omega
theorem pd_dx_le (hN : FunctionAndNormValues₂) (a : M.F) : M.pd (dx k M.F a) ≤ 2 * M.pd a + (2 * gen k M.F - 2 + 2 * M.deg) := by
  have h1 : ∀ P : M.FunctionFieldPlace, -(2 * M.pv M.x P) ≤ formOrder₂ P (1 : M.F) := fun P => by
    have := neg_two_mul_pv_le_ordw_dx M M.x P; rwa [dx_coordinate_eq_one] at this
  rw [← M.poleDegree_x hN, M.poleDegree_eq_deg_poleDivisor a, M.poleDegree_eq_deg_poleDivisor M.x, ← deg_smul, ← deg_smul, ← deg_form_divisor_eq_two_genus_sub_two (k := k) (one_ne_zero : (1 : M.F) ≠ 0), ← deg_add, ← deg_add]
  refine M.pd_le_deg_of_mem_ll (fun P => ?_) ?_
  · have := h1 P
    have h2 : 0 ≤ M.pv a P := M.poleDivisor_pv_nonneg a P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, form_divisor_apply_eq_formOrder]; omega
  by_cases h : dx k M.F a = 0
  · exact Or.inl h
  refine Or.inr fun P => ?_
  have h2 := neg_two_mul_pv_le_ordw_dx M a P
  have h3 : 0 ≤ M.pv M.x P := M.poleDivisor_pv_nonneg _ P
  rw [ordw_eq_ord_add_ordw_one P h] at h2
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, form_divisor_apply_eq_formOrder]; omega
theorem derivation_eq_dx (D : Derivation k M.F M.F) (h : D M.x = 1) : D = dx k M.F := by
  obtain ⟨D0, h0, hu⟩ := existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := M.F)
  have hd : ExtendsRatFuncDeriv (dx k M.F) := by
    have : ∃ D : Derivation k M.F M.F, ExtendsRatFuncDeriv D := ⟨D0, h0⟩
    rw [dx, dif_pos this]; exact this.choose_spec
  have hE : (D - dx k M.F) M.x = 0 := by rw [Derivation.sub_apply, h, dx_coordinate_eq_one, sub_self]
  have hp : ∀ p : Polynomial k, (D - dx k M.F) (algebraMap (RatFunc k) M.F (algebraMap _ _ p)) = 0 := fun p => by
    have : algebraMap (RatFunc k) M.F (algebraMap _ _ p) = Polynomial.aeval M.x p := by
      rw [CoordinatisedFunctionField.x, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
    rw [this, Derivation.map_aeval, hE, smul_zero]
  refine (hu D fun g => ?_).trans (hu _ hd).symm
  rw [← hd g, ← sub_eq_zero, ← Derivation.sub_apply, ← RatFunc.num_div_denom g, map_div₀, Derivation.leibniz_div, hp, hp]
  simp
end
theorem IsBoundedDegreeUltraproduct.inj {I C K : Type} [Field C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} {M : I → CoordinatisedFunctionField C} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F} (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) {a b : L.F}
    (e : ∀ᶠ i in 𝒰, f a i = f b i) : a = b := by
  obtain ⟨i, h1, h2⟩ := ((h.hom (a - b) b).and e).exists
  rw [sub_add_cancel, h2, right_eq_add] at h1
  exact sub_eq_zero.1 (h1.2.2.1 h1.1)
theorem ulc_of_nrm : FunctionAndNormValues₂ → ULc := by
  intro hN C _ _ _ K _ _ _ I 𝒰 κ hk M n L f hM h
  have ex : ∀ a, ∃ b, ∀ᶠ i in 𝒰, f b i = dx C _ (f a i) := fun a => by
    obtain ⟨m, hm⟩ := h.bd a
    refine h.sf _ (2 * m + 4 * n) (hm.mono fun i hi => (pd_dx_le _ hN _).trans ?_)
    have := hM i; omega
  choose D hD using ex
  have add : ∀ a b, D (a + b) = D a + D b := fun a b => h.inj <| by
    filter_upwards [hD (a + b), hD a, hD b, h.hom a b, h.hom (D a) (D b)] with i h1 h2 h3 h4 h5
    rw [h1, h5.1, h2, h3, h4.1, map_add]
  have mul : ∀ a b, D (a * b) = a * D b + b * D a := fun a b => h.inj <| by
    filter_upwards [hD (a * b), hD a, hD b, h.hom a b, h.hom a (D b), h.hom b (D a), h.hom (a * D b) (b * D a)] with i h1 h2 h3 h4 h5 h6 h7
    rw [h1, h7.1, h5.2.1, h6.2.1, h2, h3, h4.2.1, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have cst : ∀ c, D (L.κ c) = 0 := fun c => by
    obtain ⟨a, rfl⟩ := hk.1 c
    obtain ⟨i, h1, h2, h3⟩ := ((hD (L.κ (κ a))).and ((h.cs a).and (h.hom (D (L.κ (κ a))) 0))).exists
    rw [h2.1, Derivation.map_algebraMap] at h1
    exact h3.2.2.1 h1
  let E : Derivation K L.F L.F := Derivation.mk' ⟨⟨D, add⟩, fun c a => by simp only [Algebra.smul_def, mul, cst, mul_zero, add_zero, RingHom.id_apply]⟩ mul
  have hx : E L.x = 1 := h.inj <| by
    filter_upwards [hD L.x, h.cs 1] with i h1 h2
    have h3 := h2.1
    rw [map_one, map_one, Pi.one_apply, map_one] at h3
    rw [h3]
    exact h1.trans (by rw [h2.2.1, dx_coordinate_eq_one])
  intro a
  rw [← derivation_eq_dx L E hx]
  exact hD a
end ProPGrothendieck.NodalCurveReduction
