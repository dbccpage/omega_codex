import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.Constants
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerValues

noncomputable section
namespace PadicSections
namespace G
namespace KummerTransferRootRatio
open HE

variable {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {D : Datum K}

theorem fix_eval (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) (y : RatFuncZModGaloisGroup p) (hy : y ∈ LevelConstantsFixingSubgroup p l D e1 m b)
    (P₀ : Polynomial (Polynomial D.Om)) (hP : ∀ n i, (P₀.coeff n).coeff i ∈ LevelConstants p l D m b)
    (α : RatFuncZModClosure p) : (bivariateTransport e1 P₀).eval (y α) = y ((bivariateTransport e1 P₀).eval α) := by
  have hmap : (bivariateTransport e1 P₀).map (y : RatFuncZModClosure p →+* RatFuncZModClosure p) = bivariateTransport e1 P₀ := by
    ext n
    rw [Polynomial.coeff_map, coeff_bivariateTransport]
    exact level_group_fixes_polynomial_eval e1 m b y hy _ (hP n)
  have h := Polynomial.eval₂_at_apply (y : RatFuncZModClosure p →+* RatFuncZModClosure p) α (p := bivariateTransport e1 P₀)
  rw [← Polynomial.eval_map, hmap] at h
  exact h

theorem fix_e1 (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) (y : RatFuncZModGaloisGroup p) (hy : y ∈ LevelConstantsFixingSubgroup p l D e1 m b)
    (c : D.Om) (hc : c ∈ LevelConstants p l D m b) : y (e1 c) = e1 c :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp hy _
    (IntermediateField.subset_adjoin _ _ ⟨c, hc, rfl⟩)

theorem ratio_root (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (m b : ℕ) (hp0 : (p : D.Om) = 0)
    (hQ : 2 ≤ Qb l D b) (y : RatFuncZModGaloisGroup p) (hy : y ∈ LevelConstantsFixingSubgroup p l D e1 m b)
    (Bp : Polynomial (Polynomial D.Om)) (hB : ∀ n i, (Bp.coeff n).coeff i ∈ LevelConstants p l D m b)
    (α : RatFuncZModClosure p) (hα : y α = α) (hBα : (bivariateTransport e1 Bp).eval α ≠ 0) (w : RatFuncZModClosure p)
    (hw : w ^ (Qb l D b - 1) = (bivariateTransport e1 Bp).eval α) :
    w ≠ 0 ∧ ∃ z : RatFuncZModClosure p, z ^ (Qb l D b - 1) = 1 ∧ y z = z ∧ y w = z * w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    exact hBα hw.symm
  refine ⟨hw0, y w / w, ?_, ?_, ?_⟩
  · rw [div_pow, ← map_pow, hw, ← fix_eval e1 m b y hy Bp hB, hα, div_self hBα]
  · have h1 : (y w / w) ^ (Qb l D b - 1) = 1 := by
      rw [div_pow, ← map_pow, hw, ← fix_eval e1 m b y hy Bp hB, hα, div_self hBα]
    obtain ⟨u, hu⟩ := exists_unit_constantsEmbedding_eq_rootOfUnity e1 he1 b hp0 hQ _ h1
    rw [← hu]
    refine fix_e1 e1 m b y hy _ ⟨?_, rootsField_mem_algebraicConstants D b hp0 hQ _⟩
    exact (le_sup_right : rootsField D.Om l b ≤ LevelCompositumField l D m b) (u : rootsField D.Om l b).2
  · rw [div_mul_cancel₀ _ hw0]

end KummerTransferRootRatio
end G
end PadicSections
