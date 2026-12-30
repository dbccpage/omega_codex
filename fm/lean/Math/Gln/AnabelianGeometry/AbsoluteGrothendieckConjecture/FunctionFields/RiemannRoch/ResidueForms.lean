import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finite_places_not_mem (f : F) : {V : Place k F | f ∉ V.1}.Finite :=
  (ord_finite f).subset fun V hV => by
    simp only [Set.mem_setOf_eq, mem_iff_ord] at hV
    simp only [Function.mem_support]
    omega

def adeleMulFunction (f : F) : AA k F →ₗ[k] AA k F where
  toFun α := ⟨fun V => f * α.1 V, by
    have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
    exact ((finite_places_not_mem f).union h2).subset fun V hV => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      exact hV (mul_mem h.1 h.2)⟩
  map_add' α β := Subtype.ext (funext fun V => mul_add f (α.1 V) (β.1 V))
  map_smul' c α := Subtype.ext (funext fun V => mul_smul_comm c f (α.1 V))

theorem adeleMulFunction_apply (f : F) (α : AA k F) (V : Place k F) : (adeleMulFunction f α).1 V = f * α.1 V := rfl

theorem resF_zero (V : Place k F) : placeResidue V (0 : F) = 0 := by
  simpa using resF_smul_eq V (0 : k) (0 : F)

theorem resF_eq_zero_of_ordw_nonneg (V : Place k F) {f : F} (h : 0 ≤ formOrder₂ V f) : placeResidue V f = 0 :=
  dlog_resF_eq_zero_of_isRegularAt V ((regular_iff V f).mpr h)

theorem sub_le_ordw_mul_or_mul_eq_zero (V : Place k F) {a f : F} {n m : ℤ} (ha : a = 0 ∨ -n ≤ ord V a)
    (hf : f = 0 ∨ m ≤ formOrder₂ V f) : m - n ≤ formOrder₂ V (a * f) ∨ a * f = 0 := by
  rcases ha with ha | ha
  · right; rw [ha, zero_mul]
  rcases hf with hf | hf
  · right; rw [hf, mul_zero]
  by_cases h0 : a = 0
  · right; rw [h0, zero_mul]
  by_cases h1 : f = 0
  · right; rw [h1, mul_zero]
  left
  rw [ordw_mul_eq_ord_add_ordw V h0 h1]
  omega

theorem finite_support_resF_adele_mul (f : F) (α : AA k F) :
    (Function.support fun V : Place k F => placeResidue V (α.1 V * f)).Finite := by
  have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
  refine (h2.union (finite_support_ordw f)).subset fun V hV => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Function.mem_support] at h
  apply hV
  show placeResidue V (α.1 V * f) = 0
  rcases sub_le_ordw_mul_or_mul_eq_zero V (n := 0) (m := 0) (a := α.1 V) (f := f)
      (by right; have := (mem_iff_ord V _).mp h.1; omega) (by right; omega) with h3 | h3
  · exact resF_eq_zero_of_ordw_nonneg V (by simpa using h3)
  · rw [h3]; exact resF_zero V

def rrW (f : F) : AA k F →ₗ[k] k where
  toFun α := ∑ᶠ V : Place k F, placeResidue V (α.1 V * f)
  map_add' α β := by
    show ∑ᶠ V : Place k F, placeResidue V ((α.1 V + β.1 V) * f) =
      ∑ᶠ V : Place k F, placeResidue V (α.1 V * f) + ∑ᶠ V : Place k F, placeResidue V (β.1 V * f)
    rw [← finsum_add_distrib (finite_support_resF_adele_mul f α) (finite_support_resF_adele_mul f β)]
    exact finsum_congr fun V => by rw [add_mul, resF_add_eq]
  map_smul' c α := by
    show ∑ᶠ V : Place k F, placeResidue V ((c • α.1 V) * f) = c * ∑ᶠ V : Place k F, placeResidue V (α.1 V * f)
    rw [mul_finsum]
    exact finsum_congr fun V => by rw [smul_mul_assoc, resF_smul_eq]

theorem residueForm_apply (f : F) (α : AA k F) : rrW f α = ∑ᶠ V : Place k F, placeResidue V (α.1 V * f) := rfl

theorem residueForm_adeleMulFunction (f g : F) (α : AA k F) : rrW f (adeleMulFunction g α) = rrW (g * f) α := by
  rw [residueForm_apply, residueForm_apply]
  exact finsum_congr fun V => by rw [adeleMulFunction_apply, mul_assoc, mul_left_comm]

theorem residueForm_add (f g : F) (α : AA k F) : rrW (f + g) α = rrW f α + rrW g α := by
  rw [residueForm_apply, residueForm_apply, residueForm_apply, ← finsum_add_distrib (finite_support_resF_adele_mul f α) (finite_support_resF_adele_mul g α)]
  exact finsum_congr fun V => by rw [mul_add, resF_add_eq]

theorem residueForm_smul (c : k) (f : F) (α : AA k F) : rrW (c • f) α = c * rrW f α := by
  rw [residueForm_apply, residueForm_apply, mul_finsum]
  exact finsum_congr fun V => by rw [mul_smul_comm, resF_smul_eq]

def residueFormLinearMap : F →ₗ[k] (AA k F →ₗ[k] k) where
  toFun := rrW
  map_add' f g := LinearMap.ext fun α => residueForm_add f g α
  map_smul' c f := LinearMap.ext fun α => residueForm_smul c f α

theorem residueForm_principal_adele (f : F) (α : AA k F) (g : F) (h : ∀ V : Place k F, α.1 V = g) : rrW f α = 0 := by
  rw [residueForm_apply]
  simp_rw [h]
  exact finsum_placeResidue_eq_zero _

theorem residueForm_mem_weilFormsOfDivisor (D : Dv k F) {f : F} (hf : f ∈ WW D) : rrW f ∈ WeilFormsOfDivisor D := by
  refine ⟨fun α hα => ?_, fun α g h => residueForm_principal_adele f α g h⟩
  rw [residueForm_apply]
  calc _ = ∑ᶠ _ : Place k F, (0 : k) := finsum_congr fun V => by
          rcases sub_le_ordw_mul_or_mul_eq_zero V (n := D V) (m := D V) (a := α.1 V) (f := f)
              ((hα V).imp id id) (hf.imp id fun h => h V) with h3 | h3
          · exact resF_eq_zero_of_ordw_nonneg V (by omega)
          · rw [h3]; exact resF_zero V
    _ = 0 := finsum_zero

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
