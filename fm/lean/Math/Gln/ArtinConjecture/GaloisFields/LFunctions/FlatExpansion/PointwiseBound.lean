import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.PointwiseMeasurable
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {n r : ℕ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) {s : Finset (Fin r)}

theorem mle {x y X' Y : ℝ} (h1 : x ≤ X') (h2 : y ≤ Y) (hy : 0 ≤ y) (hX : 0 ≤ X') : x * y ≤ X' * Y :=
  mul_le_mul h1 h2 hy hX

theorem norm_pr_sh_chG_le₂ {Kc : ℝ} (hKc : ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ), -(2 * c.y) ≤ α.re → ∀ p,
      ‖sh (chG W (pt W i M κ t)) α p‖ ≤ Kc * (nm p : ℝ) ^ (-c.ϑ / 2)) (F : Finset B.P) {v : B.P → ℂ}
    (hv : ∀ p ∉ F, v p = 0) {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) {α : ℂ} (hα : -(2 * c.y) ≤ α.re) :
    ‖pr v (sh (chG W (pt W i M κ t)) α)‖ ≤ ∑ p ∈ F, ‖v p‖ * (Kc * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)) := by
  rw [pr, tsum_fin F fun p hp => by simp [hv p hp]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hKc κ hκ t α hα (bar p)) (norm_nonneg _)

include X in
theorem exists_norm_PR_le : ∃ K, ∀ (m : ℕ), m ≤ c.R → ∀ (g : Fin m → Option (Fin r)), IsAdmissibleGroupMap s g → ∀ (κ : Fin m → Kind B)
    (θ : s → ℝ) (t : Fin m → ℝ), (∀ a, IsAdmissibleKind W c i M (κ a) ∧ t a ∈ rng W c i (κ a)) →
    ‖PointwiseExpansionRightSide W c i a₀ med lg s g θ (fun a => pt W i M (κ a) (t a))‖ ≤ K := by
  obtain ⟨Kp, hKp⟩ := X.pfB
  obtain ⟨Ks, hKs⟩ := X.srcB
  obtain ⟨F, hF⟩ := X.fin
  obtain ⟨Kc0, hKc0⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  obtain ⟨K₀, hK0, ha0⟩ := X.a0B
  have hι := X.sm.ι0
  have hy := X.sm.ιy
  set Kc := max Kc0 0 with hKcdef
  have hKcn : 0 ≤ Kc := le_max_right _ _
  have hKc : ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ), -(2 * c.y) ≤ α.re → ∀ p,
      ‖sh (chG W (pt W i M κ t)) α p‖ ≤ Kc * (nm p : ℝ) ^ (-c.ϑ / 2) := fun κ h t α hα p =>
    (hKc0 M κ h t α hα p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by
      exact_mod_cast (placeNorm_pos₆ X.ax.pl p).le) _))
  obtain ⟨C0, hC0⟩ := X.ax.a3.l32 (K₀ + c.R * Kc)
  set C := max C0 0
  let Lv : (B.P → ℂ) → ℝ := fun v => ∑ p ∈ F, ‖v p‖ * (Kc * (nm (bar p) : ℝ) ^ (-c.ϑ / 2))
  have hLv : ∀ v, 0 ≤ Lv v := fun v => Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _)
    (mul_nonneg hKcn (Real.rpow_nonneg (by exact_mod_cast (placeNorm_pos₆ X.ax.pl _).le) _))
  set Kp' := max Kp 1
  set Ks' := max Ks 1
  have hKp1 : 1 ≤ Kp' := le_max_right _ _
  have hKs1 : 1 ≤ Ks' := le_max_right _ _
  refine ⟨(Kp' ^ c.R) ^ c.R * Ks' ^ c.R * (∏ l, (c.R * Lv (lg l))) * (∏ k, (c.R * Lv (med k))) * C,
    fun m hm g hg κ θ t hκt => ?_⟩
  have hκ : ∀ a, IsAdmissibleKind W c i M (κ a) := fun a => (hκt a).1
  have hon : ∀ a, OnC W c i M (pt W i M (κ a) (t a)) := fun a => ⟨hκ a, t a, (hκt a).2, rfl⟩
  have hre : ∀ a, -(2 * c.y) ≤ (alv W i s g θ a).re := fun a => by
    linarith [(re_nn (W := W) (i := i) (s := s) hι g θ a).1]
  have hR : (m : ℝ) ≤ c.R := by exact_mod_cast hm
  have hleg : ∀ (v : B.P → ℂ), (∀ p ∉ F, v p = 0) → ∀ (f : Fin m → ℂ), (∀ a, ‖f a‖ ≤ Lv v) →
      ‖∑ a, f a‖ ≤ c.R * Lv v := fun v _ f hf => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hf a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hR (hLv v)
  unfold PointwiseExpansionRightSide
  rw [integral_prod_members_eq_one X, mul_one]
  simp only [norm_mul]
  have hA : ‖∏ a, ∏ b, if a < b ∧ g a ≠ g b then pfG W (alv W i s g θ a + alv W i s g θ b)
      (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1‖ ≤ (Kp' ^ c.R) ^ c.R := by
    refine (nprod_le _ _ (b := Kp' ^ m) fun a _ => (nprod_le _ _ (b := Kp') fun b _ => ?_).trans ?_).trans ?_
    · split_ifs with h
      · exact (hKp _ (shift_alv_add_alv hι hg θ h.2) _ (hon a) _ (hon b)).trans (le_max_left Kp 1)
      · simpa using hKp1
    · simp
    · rw [Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (by positivity) (pow_le_R hKp1 hm) m).trans (pow_le_R (one_le_pow₀ hKp1) hm)
  have hB : ‖∏ a, src W a₀ (alv W i s g θ a) (pt W i M (κ a) (t a))‖ ≤ Ks' ^ c.R := by
    refine (nprod_le _ _ (b := Ks') fun a _ => (hKs _ (shift_alv hι g θ a) _ (hon a)).trans (le_max_left Ks 1)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact pow_le_R hKs1 hm
  have hL : ‖∏ l, ∑ a, if l ∈ s then (if g a = some l then pr (lg l) (chG W (pt W i M (κ a) (t a))) else 0)
      else pr (lg l) (sh (chG W (pt W i M (κ a) (t a))) (alv W i s g θ a))‖ ≤ ∏ l, (c.R * Lv (lg l)) := by
    refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_)
    refine hleg _ (fun p hp => (hF p hp).2.2 l) _ fun a => ?_
    split_ifs
    · rw [← sh_zero (chG W _)]
      exact norm_pr_sh_chG_le₂ hKc F (fun p hp => (hF p hp).2.2 l) (hκ a) (t a) (by simp; linarith)
    · simpa using hLv (lg l)
    · exact norm_pr_sh_chG_le₂ hKc F (fun p hp => (hF p hp).2.2 l) (hκ a) (t a) (hre a)
  have hMd : ‖∏ k, ∑ a, pr (med k) (sh (chG W (pt W i M (κ a) (t a))) (alv W i s g θ a))‖ ≤
      ∏ k, (c.R * Lv (med k)) := by
    refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_)
    exact hleg _ (fun p hp => (hF p hp).2.1 k) _ fun a =>
      norm_pr_sh_chG_le₂ hKc F (fun p hp => (hF p hp).2.1 k) (hκ a) (t a) (hre a)
  have hMk : ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (pt W i M (κ a) (t a))) (alv W i s g θ a))‖ ≤ C := by
    refine ((hC0 i).1 _ fun p => (arg_bd X hKc ha0 g κ hκ θ t p).trans ?_).trans (le_max_left _ _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by exact_mod_cast (placeNorm_pos₆ X.ax.pl p).le) _)
    nlinarith
  have n1 : 0 ≤ (Kp' ^ c.R) ^ c.R := by positivity
  have n2 : 0 ≤ Ks' ^ c.R := by positivity
  have n3 : 0 ≤ ∏ l, (c.R * Lv (lg l)) := Finset.prod_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (hLv _)
  have n4 : 0 ≤ ∏ k, (c.R * Lv (med k)) := Finset.prod_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (hLv _)
  exact mle (mle (mle (mle hA hB (norm_nonneg _) n1) hL (norm_nonneg _) (mul_nonneg n1 n2)) hMd (norm_nonneg _)
    (mul_nonneg (mul_nonneg n1 n2) n3)) hMk (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg n1 n2) n3) n4)

end ArtinGaloisProofs.UnnestingProof
