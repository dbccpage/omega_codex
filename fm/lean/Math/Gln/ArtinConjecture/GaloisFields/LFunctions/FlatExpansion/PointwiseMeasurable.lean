import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.CanonicalLabelling
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def PointwiseExpansionRightSide (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {n r m : ℕ} (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ)
    (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (θ : s → ℝ) (ξ : Fin m → KindPoint B) : ℂ :=
  (∏ a, ∏ b, if a < b ∧ g a ≠ g b then pfG W (alv W i s g θ a + alv W i s g θ b) (ξ a) (ξ b) else 1) *
    (∏ a, src W a₀ (alv W i s g θ a) (ξ a)) *
    (∏ l, ∑ a, if l ∈ s then (if g a = some l then pr (lg l) (chG W (ξ a)) else 0)
      else pr (lg l) (sh (chG W (ξ a)) (alv W i s g θ a))) *
    (∏ k, ∑ a, pr (med k) (sh (chG W (ξ a)) (alv W i s g θ a))) *
    W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (alv W i s g θ a)) * ∫ o, ∏ a, W.Γs i (alv W i s g θ a) (kindPointMembers (ξ a)) o ∂W.μΩ i

theorem sh_zero (a : B.P → ℂ) : sh a 0 = a := by funext p; simp [sh]

section cont
variable {Q : Type} [TopologicalSpace Q] {M : Set B.Form}

theorem src_cont (hAx : W.Ax c) {a₀ : B.P → ℂ} (F : Finset B.P) (hF : ∀ p ∉ F, a₀ p = 0) (κ : Kind B)
    {α : Q → ℂ} {t : Q → ℝ} (hα : Continuous α) (ht : Continuous t) :
    Continuous fun q => src W a₀ (α q) (pt W i M κ (t q)) := by
  simp only [src, D, pr]
  have : ∀ q, (∑' p, sh a₀ (α q) p * chG W (pt W i M κ (t q)) (bar p)) =
      ∑ p ∈ F, sh a₀ (α q) p * chG W (pt W i M κ (t q)) (bar p) :=
    fun q => tsum_fin F fun p hp => by simp [sh, hF p hp]
  simp only [this]
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ =>
    (cont_sh hAx.pl (a := fun _ : Q => a₀) (fun _ => continuous_const) hα p).mul (continuous_members_half_pointDatum hAx M κ ht (bar p)).2.2)

theorem continuous_pr_sh_chG (hAx : W.Ax c) {v : B.P → ℂ} (F : Finset B.P) (hF : ∀ p ∉ F, v p = 0) (κ : Kind B)
    {α : Q → ℂ} {t : Q → ℝ} (hα : Continuous α) (ht : Continuous t) :
    Continuous fun q => pr v (sh (chG W (pt W i M κ (t q))) (α q)) := by
  simp only [pr]
  have : ∀ q, (∑' p, v p * sh (chG W (pt W i M κ (t q))) (α q) (bar p)) =
      ∑ p ∈ F, v p * sh (chG W (pt W i M κ (t q))) (α q) (bar p) :=
    fun q => tsum_fin F fun p hp => by simp [hF p hp]
  simp only [this]
  exact continuous_finsetSum _ fun p _ => continuous_const.mul
    (cont_sh hAx.pl (fun p => (continuous_members_half_pointDatum hAx M κ ht p).2.2) hα (bar p))

theorem continuous_pr_chG_pt (hAx : W.Ax c) {v : B.P → ℂ} (F : Finset B.P) (hF : ∀ p ∉ F, v p = 0) (κ : Kind B)
    {t : Q → ℝ} (ht : Continuous t) : Continuous fun q => pr v (chG W (pt W i M κ (t q))) := by
  simpa [sh_zero] using continuous_pr_sh_chG (W := W) (i := i) (M := M) hAx F hF κ (α := fun _ => (0 : ℂ)) continuous_const ht

end cont

section meas
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {n r : ℕ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) {s : Finset (Fin r)} {m : ℕ}

theorem one_len : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

include X in
theorem arg_bd {Kc : ℝ} (hKc : ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ), -(2 * c.y) ≤ α.re → ∀ p,
      ‖sh (chG W (pt W i M κ t)) α p‖ ≤ Kc * (nm p : ℝ) ^ (-c.ϑ / 2)) {K₀ : ℝ}
    (ha0 : ∀ p, ‖a₀ p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) (g : Fin m → Option (Fin r)) (κ : Fin m → Kind B)
    (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) (θ : s → ℝ) (t : Fin m → ℝ) (p : B.P) :
    ‖(a₀ + ∑ a, sh (chG W (pt W i M (κ a) (t a))) (alv W i s g θ a)) p‖ ≤ (K₀ + m * Kc) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have := X.sm.ι0; have := X.sm.ιy
  rw [Pi.add_apply, Finset.sum_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (ha0 p) ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum fun a _ => hKc _ (hκ a) (t a) _ ?_ p).trans ?_
  · linarith [(re_nn (W := W) (i := i) (s := s) X.sm.ι0 g θ a).1]
  · simp [mul_assoc]

include X in
theorem continuous_placewiseMean {Kc : ℝ} (hKc : ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ), -(2 * c.y) ≤ α.re → ∀ p,
      ‖sh (chG W (pt W i M κ t)) α p‖ ≤ Kc * (nm p : ℝ) ^ (-c.ϑ / 2)) {K₀ : ℝ}
    (ha0 : ∀ p, ‖a₀ p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) (g : Fin m → Option (Fin r)) (κ : Fin m → Kind B)
    (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) :
    Continuous fun q : (s → ℝ) × (Fin m → ℝ) =>
      W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (pt W i M (κ a) (q.2 a))) (alv W i s g q.1 a)) := by
  have hmean := (X.api.2.2.2.2.1 B c W X.ax.pl X.ax.a3).2 i 1 le_rfl 1 one_len
  rw [← continuousOn_univ]
  refine hmean.2.2.2.1 ((s → ℝ) × (Fin m → ℝ)) Set.univ _ (K₀ + m * Kc) (fun p => ?_)
    (fun q _ p => arg_bd X hKc ha0 g κ hκ q.1 q.2 p)
  simp only [Pi.add_apply, Finset.sum_apply, continuousOn_univ]
  exact continuous_const.add (continuous_finsetSum _ fun a _ =>
    cont_sh X.ax.pl (fun p => (continuous_members_half_pointDatum X.ax M (κ a) ((continuous_apply a).comp continuous_snd) p).2.2)
      ((continuous_alv g a).comp continuous_fst) p)

include X in
theorem measurable_PR (g : Fin m → Option (Fin r)) (κ : Fin m → Kind B) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) :
    Measurable fun q : (s → ℝ) × (Fin m → ℝ) => PointwiseExpansionRightSide W c i a₀ med lg s g q.1 fun a => pt W i M (κ a) (q.2 a) := by
  obtain ⟨F, hF⟩ := X.fin
  obtain ⟨Kc, hKc⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  obtain ⟨K₀, -, ha0⟩ := X.a0B
  have ht : ∀ a, Continuous fun q : (s → ℝ) × (Fin m → ℝ) => q.2 a := fun a => (continuous_apply a).comp continuous_snd
  have hα : ∀ a, Continuous fun q : (s → ℝ) × (Fin m → ℝ) => alv W i s g q.1 a := fun a => (continuous_alv g a).comp continuous_fst
  unfold PointwiseExpansionRightSide
  simp only [integral_prod_members_eq_one X, mul_one]
  refine ((((Finset.measurable_fun_prod _ fun a _ => Finset.measurable_fun_prod _ fun b _ => ?_).mul
    (Continuous.measurable (continuous_finsetProd _ fun a _ => src_cont X.ax F (fun p hp => (hF p hp).1) (κ a) (hα a) (ht a)))).mul
    (Continuous.measurable (continuous_finsetProd _ fun l _ => continuous_finsetSum _ fun a _ => ?_))).mul
    (Continuous.measurable (continuous_finsetProd _ fun k _ => continuous_finsetSum _ fun a _ =>
      continuous_pr_sh_chG X.ax F (fun p hp => (hF p hp).2.1 k) (κ a) (hα a) (ht a)))).mul
    (continuous_placewiseMean X (hKc M) ha0 g κ hκ).measurable
  · split_ifs
    · exact measurable_generalPairFactor X.ax X.sm (hκ a) (hκ b) ((hα a).add (hα b)) (ht a) (ht b) fun q => by
        rw [Complex.add_re]
        linarith [(re_nn (W := W) (i := i) (s := s) X.sm.ι0 g q.1 a).1, (re_nn (W := W) (i := i) (s := s) X.sm.ι0 g q.1 b).1]
    · exact measurable_const
  · split_ifs
    · exact continuous_pr_chG_pt X.ax F (fun p hp => (hF p hp).2.2 l) (κ a) (ht a)
    · exact continuous_const
    · exact continuous_pr_sh_chG X.ax F (fun p hp => (hF p hp).2.2 l) (κ a) (hα a) (ht a)

end meas
end ArtinGaloisProofs.UnnestingProof
