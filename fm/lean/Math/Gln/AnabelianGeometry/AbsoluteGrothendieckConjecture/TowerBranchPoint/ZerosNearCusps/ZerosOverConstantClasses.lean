import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.IteratedUltrafilter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms

namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} {M M' M'' : Mod X} {z : Pt M} {z' : Pt M'} {z'' : Pt M''}

theorem exists_fine_scaledSecondStep (h : In p) (s : Step z z') (s' : Step z' z'') : ∃ μ C : ℕ → ℝ, Tendsto μ atTop (𝓝 0) ∧ ∀ N,
    0 < μ N ∧ ∀ m, 0 < m → m ≤ μ N → ∀ᶠ N' in (hyperfilter ℕ : Filter ℕ), ((scaledSecondStep s s' N).scale N').Fine m (C N) := by
  choose μ C h1 h2 using fun N => Cm.cm_fine h.h.step (scaledSecondStep s s' N)
  refine ⟨fun N => min (μ N) (1 / ((N : ℝ) + 1)), C, ?_, fun N => ⟨lt_min (h1 N) Nat.one_div_pos_of_nat,
    fun m a b => (h2 N m a (b.trans (min_le_left _ _))).filter_mono Nat.hyperfilter_le_atTop⟩⟩
  exact squeeze_zero (fun N => (lt_min (h1 N) Nat.one_div_pos_of_nat).le) (fun N => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_limit_class_two_steps (h : In p) (s : Step z z') (s' : Step z' z'') (x : ℕ → z''.G.CC)
    (hx : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ((scaledSecondStep s s' (unpairFst n)).pt (unpairSnd n)).Cl (x n)) :
    ∃ κ : z.G.CC, Tendsto x iteratedHyperfilter (𝓝 (s'.φ (s.φ κ))) ∧ ∀ᶠ n in (iteratedHyperfilter : Filter ℕ),
      isClassOverSet ((scaledSecondStep s s' (unpairFst n)).scale (unpairSnd n))
        (isClassOverSet (z' := s.pt (unpairFst n)) (s.scale (unpairFst n)) fun a : z.G.CC => a = κ) (x n) := by
  obtain ⟨μ, C, h1, h2⟩ := exists_fine_scaledSecondStep h s s'
  obtain ⟨μ0, C0, h0, hF⟩ := Cm.cm_fine h.h.step s
  have hW := tendsto_unpairFst_hyperfilter.mono_right Nat.hyperfilter_le_atTop
  have h3 : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ((scaledSecondStep s s' (unpairFst n)).scale (unpairSnd n)).Fine (μ (unpairFst n)) (C (unpairFst n)) :=
    (eventually_iteratedHyperfilter_unpair_iff fun N N' _ => ((scaledSecondStep s s' N).scale N').Fine (μ N) (C N)).mpr
      (Eventually.of_forall fun N => (h2 N).2 _ (h2 N).1 le_rfl)
  have h4 : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ∃ y : z'.G.CC, (s.pt (unpairFst n)).Cl y ∧ ‖x n - s'.φ y‖ ≤ μ (unpairFst n) := by
    filter_upwards [hx, h3] with n a b
    obtain ⟨y, c, d⟩ := b.2.2.2.1 _ a
    exact ⟨y, c.1, d⟩
  obtain ⟨y, hy⟩ := h4.choice
  obtain ⟨κ, -, k2, k3⟩ := Cm.exists_limit_class_eventually_clu h.h.cl s h0 iteratedHyperfilter (fun n => (unpairFst n)) (fun m a b => hW.eventually (hF m a b)) y
    (hy.mono fun n a => a.1)
  refine ⟨κ, ?_, ?_⟩
  · have hφ : Continuous s'.φ := (AddMonoidHomClass.isometry_of_norm s'.φ s'.φ_norm).continuous
    have h5 : Tendsto (fun n => x n - s'.φ (y n)) iteratedHyperfilter (𝓝 0) :=
      squeeze_zero_norm' (hy.mono fun n a => a.2) (h1.comp hW)
    simpa using h5.add ((hφ.tendsto _).comp k2)
  · filter_upwards [hx, h3, hy, k3] with n a b c d
    exact ⟨a, y n, ⟨c.1, κ, rfl, d⟩, Cm.clu_of_norm_sub_le _ b a c.1 c.2⟩

theorem exists_valuation_lt_of_over_constant_classes (h : In p) (hef : PointFormValueAtZero p) (hr : ThirdPartStatement p) (s : Step z z') (s' : Step z' z'') (hz' : z'.Alg A)
    (hz'' : z''.Alg A) (T : Pre A) {g : Fin (M''.d + 1) → T.KK} (hg : OmZ T.toPre0 z'' g) (h0 : ∃ j, g (s'.ι j) ≠ 0)
    (io : ℕ → (T.KK →+* z''.G.CC)) (x : ℕ → z''.G.CC) (q : ℕ → z''.G.De → X.F) (O : Place (Qb p) T.KK)
    (hO : TendsToPlace iteratedHyperfilter (fun n => io n) O) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), P (unpairFst n) (unpairSnd n) n)
    (hP' : ∀ N N' n, P N N' n → IsPt T.toPre0 M''.V z''.G (io n) (q n) ∧
      ((scaledSecondStep s s' N).pt N').eta (x n) = - z''.G.hy (fun δ => M''.ab (q n δ)) ∧ ((scaledSecondStep s s' N).pt N').Cl (x n) ∧
      ∃ κ, ((scaledSecondStep s s' N).scale N').Par (x n) κ ∧ (s.pt N).eta κ = 0) :
    ∃ l, ∀ j, O.1.valuation (g (s'.ι j)) < O.1.valuation (g l) := by
  obtain ⟨μ, C, -, h2⟩ := exists_fine_scaledSecondStep h s s'
  have h1 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ l ∈ (Set.univ : Set (Fin (M''.d + 1))), g l ≠ 0 ∧ ∀ j,
      Tendsto (fun N' => ‖io (Nat.pair N N') (g (s'.ι j) / g l)‖) (hyperfilter ℕ) (𝓝 0) := by
    filter_upwards [(eventually_iteratedHyperfilter_unpair_iff P).mp hP] with N a
    have a := a.mono fun N' b => hP' _ _ _ b
    obtain ⟨b1, b2, -⟩ := Cm.cm_dat h T hz'' hg (z''.scale (unscaledFormIndices s s') N) _ (Cm.cm_scale_c z'' _ N)
    have b3 := Cm.cm_E_lim (scaledSecondStep s s' N) (h2 N).1 _ id (h2 N).2 (fun N' => x (Nat.pair N N')) 0 (a.mono fun _ b => b.2.2)
    rcases hr X A T M' M'' _ _ (scaledSecondStep s s' N) _ (hyperfilter ℕ) (fun N' => io (Nat.pair N N'))
      (fun N' => q (Nat.pair N N')) (alg_scale z' _ N hz') b1 b2 (h0.imp fun j hj e => hj (by
        have := congrArg O.1.valuation e
        rwa [place_valuation_prime_pow_mul, map_zero, Valuation.zero_iff] at this)) Nat.hyperfilter_le_atTop (a.mono fun N' b => ⟨b.1, fun k => by
        simp only [Cm.ept_eq_neg_E (on (on z'' (z''.scale (unscaledFormIndices s s') N)) ((scaledSecondStep s s' N).pt N')) b.2.1, mul_neg,
          Finset.sum_neg_distrib, neg_eq_zero]
        exact ((h.h.cl X M'' ((scaledSecondStep s s' N).pt N')).2.2.2.2.2.2.2.2 _ b.2.2.1).2.1 k⟩)
      with ⟨io0, q0, -, ⟨j, k, c1⟩, c2⟩ | ⟨-, O', c1, l, c2⟩
    · have c4 := tendsto_nhds_unique (c2 j k) ((b3 j k).neg.congr' (a.mono fun N' b =>
        (Cm.ept_eq_neg_E (on (on z'' (z''.scale (unscaledFormIndices s s') N)) ((scaledSecondStep s s' N).pt N')) b.2.1 _ _).symm))
      exact absurd (by simpa [GaussField₂.frm] using c4) c1
    · simp only [place_valuation_prime_pow_mul] at c2
      exact ⟨l, trivial, ((valuation_lt_iff_valuation_div_lt_one _ _ _).mp (c2 0)).1, fun j => (c1 _).mp ((valuation_lt_iff_valuation_div_lt_one _ _ _).mp (c2 j)).2⟩
  obtain ⟨l, -, hl⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  exact ⟨l, fun j => (valuation_lt_iff_valuation_div_lt_one _ _ _).mpr ⟨hl.exists.choose_spec.1, (hO _).mpr
    (tendsto_iteratedHyperfilter_of_eventually (f := fun n => ‖io n (g (s'.ι j) / g l)‖) (hl.mono fun N a => a.2 j))⟩⟩

end
end AbsoluteGrothendieck.W82.G3
