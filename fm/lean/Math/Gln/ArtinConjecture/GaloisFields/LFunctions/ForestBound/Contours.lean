import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.GroupVariableIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.LegLinearity
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem rng_meas (k : Kind B) : MeasurableSet (rng W c i k) := by
  cases k with
  | inl π => exact measurableSet_Icc
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    show MeasurableSet {t : ℝ | |t| ≤ 3 * W.H c i ∧ |t - z.im| ≤ 3 * W.H c i}
    have h1 : IsClosed {t : ℝ | |t| ≤ 3 * W.H c i} := isClosed_le continuous_abs continuous_const
    have h2 : IsClosed {t : ℝ | |t - z.im| ≤ 3 * W.H c i} :=
      isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    exact (h1.inter h2).measurableSet

theorem exists_mem_mems_pt_fst_eq_re_eq (k : Kind B) (t t' : ℝ) :
    ∀ a ∈ kindPointMembers (pt W i M k t), ∃ a' ∈ kindPointMembers (pt W i M k t'), a'.1 = a.1 ∧ a'.2.re = a.2.re := by
  intro a ha
  cases k with
  | inl π =>
    simp only [pt, kindPointMembers, List.mem_singleton] at ha ⊢
    subst ha; simp
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    simp only [pt, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, rfl, by simp⟩

theorem In_pt (x : ℝ) (k : Kind B) (t t' : ℝ) (h : ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (pt W i M k t)) :
    ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (pt W i M k t') := by
  intro a ha
  obtain ⟨a', ha', e1, e2⟩ := exists_mem_mems_pt_fst_eq_re_eq W i M k t' t a ha
  rw [← e1, ← e2]; exact h a' ha'

variable {m r n : ℕ} (d : Dg m r n)

theorem alph_eq_zero_or_re_eq (hv : d.Valid) (θ : d.s → ℝ) (a : Fin m) :
    (d.g a = none ∧ groupVariables W i d θ a = 0) ∨ (∃ l, d.g a = some l ∧ (groupVariables W i d θ a).re = 4 * W.ι i) := by
  unfold groupVariables
  rcases h : d.g a with _ | l
  · simp
  · right
    have hl : l ∈ d.s := hv.1 a l h
    refine ⟨l, rfl, ?_⟩
    simp [dif_pos hl]

theorem norm_groupVariables_le (θ : d.s → ℝ) (a : Fin m) (hι : 0 ≤ W.ι i) : ‖groupVariables W i d θ a‖ ≤ 4 * W.ι i + ∑ l, |θ l| := by
  unfold groupVariables
  rcases d.g a with _ | l
  · simp only [norm_zero]; positivity
  · simp only
    split_ifs with hl
    · refine (norm_add_le _ _).trans ?_
      have h1 : ‖(((4 * W.ι i : ℝ)) : ℂ)‖ = 4 * W.ι i := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h2 : ‖(θ ⟨l, hl⟩ : ℂ) * I‖ = |θ ⟨l, hl⟩| := by simp
      rw [h1, h2]
      have := Finset.single_le_sum (f := fun l => |θ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ ⟨l, hl⟩)
      linarith
    · simp only [norm_zero]; positivity

theorem shift_alph_and_re_nonneg (hv : d.Valid) (θ : d.s → ℝ) (hι : 0 < W.ι i) (a : Fin m) : Shift W i (groupVariables W i d θ a) ∧
    0 ≤ (groupVariables W i d θ a).re := by
  rcases alph_eq_zero_or_re_eq W i d hv θ a with ⟨-, h⟩ | ⟨l, -, h⟩
  · rw [h]; exact ⟨Or.inl rfl, le_rfl⟩
  · exact ⟨Or.inr ⟨by rw [h]; linarith, by rw [h]; linarith⟩, by rw [h]; linarith⟩

theorem gam_shift (hv : d.Valid) (θ : d.s → ℝ) (hι : 0 < W.ι i) (x y : Fin m) :
    Shift W i (if d.g x = d.g y then 0 else groupVariables W i d θ x + groupVariables W i d θ y) := by
  split_ifs with hxy
  · exact Or.inl rfl
  right
  rcases alph_eq_zero_or_re_eq W i d hv θ x with ⟨hx, ex⟩ | ⟨l, hx, ex⟩ <;>
    rcases alph_eq_zero_or_re_eq W i d hv θ y with ⟨hy, ey⟩ | ⟨l', hy, ey⟩
  · exact absurd (hx.trans hy.symm) hxy
  · rw [ex, zero_add, ey]; constructor <;> linarith
  · rw [ey, add_zero, ex]; constructor <;> linarith
  · rw [add_re, ex, ey]; constructor <;> linarith

end ArtinGaloisProofs.A6Rest
