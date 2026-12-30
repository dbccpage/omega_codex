import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.PowerSeriesAction.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.PowerSeriesAction.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

theorem seriesAct_sub (σ : G) (f g : S.PS) : Y.act σ (f - g) = Y.act σ f - Y.act σ g := by
  rw [eq_sub_iff_add_eq, ← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_add, sub_add_cancel]

theorem gauss_sub_le {r : ℝ} (hr0 : 0 < r) {f g : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r)
    (hg : g ∈ tateAlgebraEqualRadius Cp S.g r) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) (f - g) ≤
      max (polyradiusGaussNorm (fun _ : Fin S.g => r) f) (polyradiusGaussNorm (fun _ : Fin S.g => r) g) := by
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun _ => hr0) hf (Subring.neg_mem _ hg)
  have hn : polyradiusGaussNorm (fun _ : Fin S.g => r) (-g) = polyradiusGaussNorm (fun _ : Fin S.g => r) g :=
    MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) g
  rwa [← sub_eq_add_neg, hn] at h

def actionContinuousAtOne (r : ℝ) (f : S.PS) : Prop :=
  ∀ ε > 0, ∀ᶠ σ in 𝓝 (1 : G), polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f - f) ≤ ε

theorem seriesAct_sub_self_mem_tateAlgebra (σ : G) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : Y.act σ f - f ∈ tateAlgebraEqualRadius Cp S.g r :=
  Subring.sub_mem _ (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 hf).1 hf

theorem actionContinuousAtOne_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f g : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) (hg : g ∈ tateAlgebraEqualRadius Cp S.g r)
    (cf : actionContinuousAtOne Y r f) (cg : actionContinuousAtOne Y r g) : actionContinuousAtOne Y r (f + g) := by
  intro ε hε
  filter_upwards [cf ε hε, cg ε hε] with σ h1 h2
  have e : Y.act σ (f + g) - (f + g) = (Y.act σ f - f) + (Y.act σ g - g) := by
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_add]; ring
  rw [e]
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun _ => hr0) (seriesAct_sub_self_mem_tateAlgebra Y σ hr0 hr1 hf)
    (seriesAct_sub_self_mem_tateAlgebra Y σ hr0 hr1 hg)).trans (max_le h1 h2)

theorem actionContinuousAtOne_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f g : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) (hg : g ∈ tateAlgebraEqualRadius Cp S.g r)
    (cf : actionContinuousAtOne Y r f) (cg : actionContinuousAtOne Y r g) : actionContinuousAtOne Y r (f * g) := by
  intro ε hε
  have hKf := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin S.g => r) f
  have hKg := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin S.g => r) g
  have hD : 0 < polyradiusGaussNorm (fun _ : Fin S.g => r) f + polyradiusGaussNorm (fun _ : Fin S.g => r) g + 1 := by
    linarith
  have hd := div_pos hε hD
  filter_upwards [cf _ hd, cg _ hd] with σ h1 h2
  have e : Y.act σ (f * g) - f * g = Y.act σ f * (Y.act σ g - g) + (Y.act σ f - f) * g := by
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul]; ring
  rw [e]
  have hAf := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 hf
  have hgm := seriesAct_sub_self_mem_tateAlgebra Y σ hr0 hr1 hg
  have hfm := seriesAct_sub_self_mem_tateAlgebra Y σ hr0 hr1 hf
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f +
      polyradiusGaussNorm (fun _ : Fin S.g => r) g + 1 → 0 ≤ b →
      b ≤ ε / (polyradiusGaussNorm (fun _ : Fin S.g => r) f + polyradiusGaussNorm (fun _ : Fin S.g => r) g + 1) →
      a * b ≤ ε := by
    intro a b ha haD hb hbe
    calc a * b ≤ (polyradiusGaussNorm (fun _ : Fin S.g => r) f + polyradiusGaussNorm (fun _ : Fin S.g => r) g + 1) *
          (ε / (polyradiusGaussNorm (fun _ : Fin S.g => r) f + polyradiusGaussNorm (fun _ : Fin S.g => r) g + 1)) :=
          mul_le_mul haD hbe hb hD.le
      _ = ε := by field_simp
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun _ => hr0) (Subring.mul_mem _ hAf.1 hgm)
    (Subring.mul_mem _ hfm hg)).trans (max_le ?_ ?_)
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (fun _ => hr0) hAf.1 hgm]
    exact key _ _ (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (by linarith [hAf.2])
      (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) h2
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (fun _ => hr0) hfm hg, mul_comm]
    exact key _ _ hKg (by linarith) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) h1

theorem actionContinuousAtOne_C (r : ℝ) (a : Cp) : actionContinuousAtOne Y r (C a) := by
  intro ε hε
  have ht : Tendsto (fun σ : G => σ • a) (𝓝 1) (𝓝 a) := by
    simpa using (S.orbit_cont a).tendsto 1
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.1 ht
  filter_upwards [ht2.eventually (Iic_mem_nhds hε)] with σ hσ
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_C, ← map_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C]
  exact hσ

theorem monomial_mem_tateAlgebraEqualRadius₃ (r : ℝ) (I : Fin S.g →₀ ℕ) (a : Cp) :
    (monomial I a : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r :=
  isRestricted_monomial _ I a

theorem cont_monomial {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (I : Fin S.g →₀ ℕ) (a : Cp) :
    actionContinuousAtOne Y r (monomial I a) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  have hX : ∀ i : Fin S.g, ∀ k : ℕ, actionContinuousAtOne Y r ((X i : S.PS) ^ k) := by
    intro i k
    induction k with
    | zero => rw [pow_zero, ← map_one (C (σ := Fin S.g) (R := Cp))]; exact actionContinuousAtOne_C Y r 1
    | succ k ih =>
      rw [pow_succ]
      exact actionContinuousAtOne_mul Y hr0 hr1 (Subring.pow_mem _ (X_mem_tate S r i) k)
        (X_mem_tate S r i) ih (fun ε hε => eventually_gaussNorm_act_X_sub_le S L Y hr i hε)
  have h1 : ∀ J : Fin S.g →₀ ℕ, actionContinuousAtOne Y r (monomial J (1 : Cp)) := by
    intro J
    induction J using Finsupp.induction with
    | zero => rw [monomial_zero_eq_C]; exact actionContinuousAtOne_C Y r 1
    | single_add i k J _ _ ih =>
      rw [← mul_one (1 : Cp), ← monomial_mul_monomial, ← X_pow_eq]
      exact actionContinuousAtOne_mul Y hr0 hr1 (Subring.pow_mem _ (X_mem_tate S r i) k)
        (monomial_mem_tateAlgebraEqualRadius₃ r J 1) (hX i k) ih
  have e : (monomial I a : S.PS) = C a * monomial I 1 := by
    rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [e]
  exact actionContinuousAtOne_mul Y hr0 hr1 (isRestricted_C _ a) (monomial_mem_tateAlgebraEqualRadius₃ r I 1) (actionContinuousAtOne_C Y r a) (h1 I)

theorem actionContinuousAtOne_sum_monomial {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (F : Finset (Fin S.g →₀ ℕ))
    (f : S.PS) : actionContinuousAtOne Y r (∑ I ∈ F, monomial I (coeff I f)) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  refine (Finset.sum_induction _ (fun h => h ∈ tateAlgebraEqualRadius Cp S.g r ∧ actionContinuousAtOne Y r h)
    (fun a b ha hb => ⟨Subring.add_mem _ ha.1 hb.1,
      actionContinuousAtOne_add Y hr0 hr1 ha.1 hb.1 ha.2 hb.2⟩)
    ⟨Subring.zero_mem _, ?_⟩ fun I _ => ⟨monomial_mem_tateAlgebraEqualRadius₃ r I _,
      cont_monomial Y hr I _⟩).2
  rw [← map_zero (C (σ := Fin S.g) (R := Cp))]
  exact actionContinuousAtOne_C Y r 0

theorem exists_truncation_gaussNorm_le {r : ℝ} {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) {ε : ℝ}
    (hε : 0 < ε) : ∃ F : Finset (Fin S.g →₀ ℕ),
      polyradiusGaussNorm (fun _ : Fin S.g => r) (f - ∑ I ∈ F, monomial I (coeff I f)) ≤ ε := by
  classical
  have hfin : {I | ¬ ‖coeff I f‖ * I.prod ((fun _ : Fin S.g => r) · ^ ·) < ε}.Finite :=
    Filter.eventually_cofinite.mp
      ((show MvPowerSeries.IsRestricted (fun _ : Fin S.g => r) f from hf).eventually
        (gt_mem_nhds hε))
  refine ⟨hfin.toFinset, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hε.le fun J => ?_⟩
  rw [map_sub, map_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hJ
  · rw [sub_self, norm_zero, zero_mul]; exact hε.le
  · rw [sub_zero]
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
    exact hJ.le

theorem actionContinuousAtOne_of_mem {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : actionContinuousAtOne Y r f := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  intro ε hε
  obtain ⟨F, hF⟩ := exists_truncation_gaussNorm_le hf hε
  have hP : (∑ I ∈ F, monomial I (coeff I f) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r :=
    Subring.sum_mem _ fun I _ => monomial_mem_tateAlgebraEqualRadius₃ r I _
  filter_upwards [actionContinuousAtOne_sum_monomial Y hr F f ε hε] with σ hσ
  have hd : f - ∑ I ∈ F, monomial I (coeff I f) ∈ tateAlgebraEqualRadius Cp S.g r := Subring.sub_mem _ hf hP
  have e : Y.act σ f - f = (Y.act σ (f - ∑ I ∈ F, monomial I (coeff I f)) -
      (f - ∑ I ∈ F, monomial I (coeff I f))) +
      (Y.act σ (∑ I ∈ F, monomial I (coeff I f)) - ∑ I ∈ F, monomial I (coeff I f)) := by
    rw [seriesAct_sub]; ring
  rw [e]
  have hA := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 hd
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun _ => hr0) (Subring.sub_mem _ hA.1 hd)
    (seriesAct_sub_self_mem_tateAlgebra Y σ hr0 hr1 hP)).trans (max_le ?_ hσ)
  exact (gauss_sub_le hr0 hA.1 hd).trans (max_le (hA.2.trans hF) hF)

theorem isGaussBoundedSeriesAction_holds : AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.isGaussBoundedSeriesAction Y :=
  ⟨fun σ f g => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_add Y σ f g,
   fun σ f g => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul Y σ f g,
   fun f => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_one Y f,
   fun σ τ f => (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_act Y σ τ f).symm,
   fun _ hr σ _ hf => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1
     (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).2 hf,
   fun _ hr _ hf ε hε => actionContinuousAtOne_of_mem Y hr hf ε hε⟩

theorem seriesActionProperties_holds : seriesActionProperties Y := isGaussBoundedSeriesAction_holds Y

end

end AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction
