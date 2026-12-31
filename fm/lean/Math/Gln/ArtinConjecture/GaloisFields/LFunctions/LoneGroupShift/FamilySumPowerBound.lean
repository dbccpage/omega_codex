import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.SumOverKinds
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.IntegrandBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.LoneShiftedBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.LoneResidue

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem norm_shift_pointDatum_le_uniform (hAx : W.Ax c) : ∃ K₀, 0 ≤ K₀ ∧ ∀ i, Sm W c i → ∀ M : Set B.Form, ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ),
    -(2 * c.y) ≤ α.re → ∀ p, ‖sh (chG W (pt W i M κ t)) α p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  obtain ⟨K, hK, -⟩ := hAx.a4.b41
  refine ⟨4 * |K|, by positivity, fun i hs M κ hκ t α hα p => ?_⟩
  have hn : (1 : ℝ) ≤ nm p := by exact_mod_cast placeNorm_pos₆ hAx.pl p
  have hy := hs.ιy
  have ht' : c.y = c.ϑ / 20 := rfl
  have := th_pos c
  have := hs.ι0
  have key : ∀ π : B.Form, B.rank π ≤ c.R → ∀ u : ℂ, -(2 * c.y) - 3 * W.ι i ≤ u.re →
      ‖W.dat π p * (nm p : ℂ) ^ (-u)‖ ≤ |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro π hπ u hu
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (placeNorm_pos₆ hAx.pl p), Complex.neg_re]
    calc ‖W.dat π p‖ * (nm p : ℝ) ^ (-u.re) ≤ |K| * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (-u.re) :=
          mul_le_mul_of_nonneg_right (((off_le _ _ p).trans (hK π hπ p)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith) _)))
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
            (abs_nonneg K)
  have one : ∀ a : Ptc B, W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 * W.ι i →
      ‖W.chg a p * (nm p : ℂ) ^ (-α)‖ ≤ 2 * |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    rintro a ⟨h1, h2, h3⟩
    simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh, Pi.sub_apply, sub_mul, mul_assoc]
    have hne : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (placeNorm_pos₆ hAx.pl p).ne'
    rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne, ← neg_add, ← neg_add]
    refine (norm_sub_le _ _).trans ?_
    have e1 := key (B.star a.1) (rank_star hAx h1.1) (-a.2 + α)
      (by simp only [Complex.add_re, Complex.neg_re]; linarith)
    have e2 := key a.1 h1.1 (a.2 + α) (by simp only [Complex.add_re]; linarith)
    linarith
  have hm := mem_re hAx hs hκ t
  have h0 : (0 : ℝ) ≤ |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by positivity
  rw [pt_eta] at hm ⊢
  generalize (pt W i M κ t).2 = s at hm ⊢
  rcases κ with π | ⟨π, π', z⟩ <;>
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm <;>
    simp only [chG, TowerWithFamilies.J, kindPointMembers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sh, Pi.add_apply, Pi.zero_apply, zero_mul, add_mul]
  · have := one (π, s) hm
    linarith
  · refine (norm_add_le _ _).trans ?_
    linarith [one (π, s) hm.1, one (π', s - z) hm.2]

theorem leg_pt (hAx : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : IdlePieceBound.Env W c i) (hs : Sm W c i) {a : B.P → ℂ}
    (hsup : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ W.X i ^ (c.A : ℝ)) (hn : nsq (part 0 (W.X i ^ (c.A : ℝ)) a) ≤ W.𝓛 i)
    {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) {β : ℂ} (hβ : 0 ≤ β.re) :
    ‖pr a (sh (chG W (pt W i M κ t)) β)‖ ≤ 4 * Real.exp ((W.N : ℝ) * (c.A * 4)) * W.𝓛 i := by
  rw [IdlePieceBound.part_eq hAx hsup] at hn
  have hX := IdlePieceBound.X_one (i := i) hAx
  have := hs.ι0
  refine (IdlePieceBound.norm_pr_sh_chG_le hAx hm he (Real.one_le_rpow hX (Nat.cast_nonneg _)) hsup hn (v := 4 * W.ι i) (by linarith)
    fun b hb => ?_).trans ?_
  · obtain ⟨h1, h2, h3⟩ := mem_re hAx hs hκ t b hb
    refine ⟨h1, ?_⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [← Real.rpow_mul (by linarith), ← mul_assoc (c.A : ℝ), IdlePieceBound.X_iota hAx _ he, mul_assoc]

theorem norm_factor_le_rpow_mul_div_abs_re (hk : MeanValueIntermediateSteps.KernelTransformProperties) : ∃ K, 0 ≤ K ∧ ∀ (B : Base) (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ), 0 < W.T i → ∀ w : ℂ,
    |w.re| ≤ 1 → w.re ≠ 0 → ‖wP W i e₂ w‖ ≤ W.T i ^ (e₂ * w.re) * (K / |w.re|) * wg w.im := by
  obtain ⟨K, hK0, hK⟩ := num_bound hk
  refine ⟨K, hK0, fun B W i e₂ hT w hw hw0 => ?_⟩
  have hr : 0 < |w.re| := abs_pos.2 hw0
  have hg : 0 ≤ wg w.im := by unfold wg; positivity
  rw [wP, kernel_eq_numerator_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hT _), ← Real.rpow_mul hT.le,
    norm_div, mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg hK0 hg) (hK w hw) hr (Complex.abs_re_le_norm w))
    (Real.rpow_nonneg hT.le _)

theorem sum_pow {m : ℕ} (U : Finset (Fin m → Kind B)) (q : Kind B → Prop) (g : Kind B → ℝ) {S : ℝ}
    (hq : ∀ κ ∈ U, ∀ a, q (κ a)) (hg : ∀ k, q k → 0 ≤ g k)
    (hsum : ∀ V : Finset (Kind B), (∀ k ∈ V, q k) → ∑ k ∈ V, g k ≤ S) : ∑ κ ∈ U, ∏ a, g (κ a) ≤ S ^ m := by
  set V := U.biUnion fun κ => Finset.univ.image κ
  have hV : ∀ k ∈ V, q k := by
    intro k hk
    simp only [V, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hk
    obtain ⟨κ, hκ, a, rfl⟩ := hk
    exact hq κ hκ a
  calc ∑ κ ∈ U, ∏ a, g (κ a) ≤ ∑ κ ∈ Fintype.piFinset (fun _ : Fin m => V), ∏ a, g (κ a) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => Fintype.mem_piFinset.2 fun a =>
          Finset.mem_biUnion.2 ⟨κ, hκ, Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩⟩) fun κ hκ _ => ?_
        exact Finset.prod_nonneg fun a _ => hg _ (hV _ (Fintype.mem_piFinset.1 hκ a))
    _ = (∑ k ∈ V, g k) ^ m := by rw [← Finset.prod_univ_sum (fun _ : Fin m => V) (fun _ k => g k)]; simp
    _ ≤ S ^ m := pow_le_pow_left₀ (Finset.sum_nonneg fun k hk => hg k (hV k hk)) (hsum V hV) m

end ArtinGaloisProofs.LoneShiftedBound
