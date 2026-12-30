import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepClusters


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

open Classical in
theorem st_count_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') {μ : ℝ} (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a)
    {T0 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)} {x0 : Fin M'.R → z.G.CC}
    {w0 : Fin M'.R → Fin M'.R → PowerSeries z.G.CC} {i0 : Fin M'.R}
    (hE0 : EigBasis p (fun a => z.β (s.π a)) T0 x0 w0) (hx0 : x0 i0 = 0)
    (h00 : dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w0 i0) = PowerSeries.X)
    (h01 : ∀ i, i ≠ i0 → dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w0 i) = 0)
    (hiso : ∀ κ, Module.finrank z.G.CC (KK (fun a => z.β (s.π a)) T0 (fun r => M'.ab (M'.b r)) κ) = z.m κ ∧
      Module.finrank z.G.CC (KernelEigensectionsVanishingAtZero (fun a => z.β (s.π a)) T0 (fun r => M'.ab (M'.b r)) κ) ≤
        Module.finrank z.G.CC (z.MarkedTorsionVanishingSections s.k κ))
    (hcmp : ∀ x1 w1, Split p z'.β z'.T x1 w1 → ∀ y : z'.G.CC,
      (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i))).card ∧
      Module.finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i)) ∧ v = ev0 fun r => PowerSeries.map s.φ (w0 i r)}) ≤
        Module.finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i) ∧ v = ev0 (w1 i)})) :
    (∀ x', z'.RepresentsMarkedClass x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
    ∀ XX', z'.Reps XX' → ∀ κ, z.RepresentsMarkedClass κ →
      ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧
      ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), Module.finrank z'.G.CC (z'.MarkedConstantCoeffKernel x') ≤
        Module.finrank z.G.CC (z.MarkedTorsionVanishingSections s.k κ) := by
  obtain ⟨x1, w1, i1, hE1, hx1, h10, h11⟩ := (hC X M' z').1
  have d0 := st_dim hE0 h00 h01
  have d1 := st_dim hE1 h10 h11
  set B : M'.B → z'.G.CC := fun a => s.φ (z.β (s.π a)) with hB
  have hB0 : B 0 = 0 := by simp [hB, et_zero_atEveryPrime]
  have hind : ∀ y, IsNearModLattice B μ y (x1 i1) ↔ IsNearModLattice B μ y (s.φ (x0 i0)) := fun y => by rw [hx0, hx1, map_zero]
  have hcard : ∀ y, (Finset.univ.filter fun i => i ≠ i1 ∧ IsNearModLattice B μ y (x1 i)).card =
      (Finset.univ.filter fun i => i ≠ i0 ∧ IsNearModLattice B μ y (s.φ (x0 i))).card := fun y => by
    have h := (hcmp x1 w1 hE1.1 y).1
    rw [st_card _ i1, st_card _ i0, hind y] at h
    exact Nat.add_right_cancel h
  have cl0 : ∀ i, i ≠ i0 → z.RepresentsMarkedClass (x0 i) := fun i hi => by
    unfold PtAtEveryPrime.RepresentsMarkedClass
    rw [← (hiso _).1, (d0 _).1]
    exact Finset.card_pos.mpr ⟨i, by simpa [hi] using ⟨0, by simp [et_zero_atEveryPrime]⟩⟩
  have cl1 : ∀ i, i ≠ i1 → z'.RepresentsMarkedClass (x1 i) := fun i hi => by
    unfold PtAtEveryPrime.RepresentsMarkedClass PtAtEveryPrime.m PtAtEveryPrime.K
    rw [(d1 _).1]
    exact Finset.card_pos.mpr ⟨i, by simpa [hi] using et_refl_atEveryPrime z' _⟩
  have hN : ∀ x', z'.RepresentsMarkedClass x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ := by
    intro x' hx'
    unfold PtAtEveryPrime.RepresentsMarkedClass PtAtEveryPrime.m PtAtEveryPrime.K at hx'
    rw [(d1 _).1] at hx'
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hx'
    have hi' : i ≠ i1 ∧ Eqv z'.β (x1 i) x' := by simpa using hi
    have h2 : IsNearModLattice B μ x' (x1 i) := st_nr_atEveryPrime s hμ hl ⟨0, by simpa [hB0, et_zero_atEveryPrime] using hμ⟩ (et_symm_atEveryPrime z' hi'.2)
    have h3 : 0 < (Finset.univ.filter fun i => i ≠ i0 ∧ IsNearModLattice B μ x' (s.φ (x0 i))).card := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨i, by simp [hi'.1, h2]⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h3
    obtain ⟨hj0, a, ha⟩ : j ≠ i0 ∧ IsNearModLattice B μ x' (s.φ (x0 j)) := by simpa using hj
    have h4 : z.RepresentsMarkedClass (x0 j + z.β (s.π (-a))) := st_cl_atEveryPrime hC z ⟨_, rfl⟩ (cl0 j hj0)
    obtain ⟨κ, hκ⟩ := st_near_atEveryPrime hC s x' h4
    refine ⟨κ, hκ, (hκ.2 _ h4).trans ?_⟩
    rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) ha
    simp only [hB, map_neg, et_neg_atEveryPrime, map_add]
    ring
  refine ⟨hN, fun XX' hX κ hκ => ?_⟩
  set S := XX'.filter (fun x' => s.Clu x' κ) with hS
  have hA0 : ∀ i, (i ≠ i0 ∧ IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) ↔ (i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ) :=
    fun i => and_congr_right fun hi => near_step_iff_equivalent_atEveryPrime s hC hμ hs hr (cl0 i hi) hκ
  have hA1 : ∀ i, (i ≠ i1 ∧ IsNearModLattice B μ (s.φ κ) (x1 i)) ↔ ∃ x' ∈ S, i ≠ i1 ∧ Eqv z'.β (x1 i) x' := by
    intro i
    constructor
    · rintro ⟨hi, hn⟩
      obtain ⟨x', hx', he⟩ := hX.2.2 _ (cl1 i hi)
      exact ⟨x', Finset.mem_filter.mpr ⟨hx', (step_cluster_iff_near_atEveryPrime s hC hs hr (hN x' (hX.1 x' hx')) hκ).mpr
        (st_nr_atEveryPrime s hμ hl hn (et_symm_atEveryPrime z' he))⟩, hi, et_symm_atEveryPrime z' he⟩
    · rintro ⟨x', hx', hi, he⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx'
      exact ⟨hi, st_nr_atEveryPrime s hμ hl ((step_cluster_iff_near_atEveryPrime s hC hs hr (hN x' (hX.1 x' h1)) hκ).mp h2) (et_symm_atEveryPrime z' he)⟩
  have hsum : ∑ x' ∈ S, (Finset.univ.filter fun i => i ≠ i1 ∧ Eqv z'.β (x1 i) x').card =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ).card := by
    rw [← Finset.card_biUnion, ← Finset.filter_congr fun i _ => hA0 i, ← hcard]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hA1]
    · intro a ha b hb hab
      refine Finset.disjoint_left.mpr fun i hi hi' => hab ?_
      exact hX.2.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (et_trans_atEveryPrime z' (et_symm_atEveryPrime z' (Finset.mem_filter.mp hi).2.2) (Finset.mem_filter.mp hi').2.2)
  refine ⟨?_, ?_⟩
  · rw [← (hiso κ).1, (d0 κ).1, ← hsum]
    exact Finset.sum_congr rfl fun x' _ => (d1 x').1
  refine le_trans ?_ (hiso κ).2
  have r1 := (hcmp x1 w1 hE1.1 (s.φ κ)).2
  have r2 := st_rk_le (fun i => IsNearModLattice B μ (s.φ κ) (x1 i)) i1 fun i => ev0 (w1 i)
  have r3 := st_rk_ge (fun i => IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) i0 (fun i => ev0 (w0 i))
    (st_notin h00 h01 fun v ⟨i, hi, e⟩ => ⟨i, hi.1, e⟩)
  have r4 := st_rank_map s.φ {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ v = ev0 (w0 i)}
  have e4 : (fun (v : Fin M'.R → z.G.CC) r => s.φ (v r)) '' {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ v = ev0 (w0 i)} =
      {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ v = ev0 fun r => PowerSeries.map s.φ (w0 i r)} := by
    have : ∀ i, (fun r => s.φ (ev0 (w0 i) r)) = ev0 fun r => PowerSeries.map s.φ (w0 i r) := fun i => by
      funext r
      simp only [ev0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    ext v
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, this i⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, this i⟩
  rw [e4] at r4
  have r5 : Module.finrank z'.G.CC (Submodule.span z'.G.CC
      {v | ∃ i, (i ≠ i1 ∧ IsNearModLattice B μ (s.φ κ) (x1 i)) ∧ v = ev0 (w1 i)}) ≤ ∑ x' ∈ S, Module.finrank z'.G.CC
        (Submodule.span z'.G.CC {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = ev0 (w1 i)}) := by
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (st_sup S _)
    rintro v ⟨i, hi, rfl⟩
    obtain ⟨x', hx', h⟩ := (hA1 i).mp hi
    exact Finset.le_sup (f := fun x' => Submodule.span z'.G.CC
      {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = ev0 (w1 i)}) hx' (Submodule.subset_span ⟨i, h, rfl⟩)
  have r6 : ∑ x' ∈ S, Module.finrank z'.G.CC (z'.MarkedConstantCoeffKernel x') + ∑ x' ∈ S, Module.finrank z'.G.CC
        (Submodule.span z'.G.CC {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = ev0 (w1 i)}) =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ).card := by
    rw [← hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x' _ => (d1 x').2
  have r7 := (d0 κ).2
  rw [show {v | ∃ i, (i ≠ i0 ∧ IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) ∧ v = ev0 (w0 i)} =
    {v | ∃ i, (i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ) ∧ v = ev0 (w0 i)} from
      Set.ext fun v => exists_congr fun i => and_congr_left fun _ => hA0 i] at r3
  rw [hind (s.φ κ)] at r2
  omega

theorem step_main_atEveryPrime (p : ℕ) [Fact p.Prime] : StepBoundStatementAtEveryPrime p := by
  intro _ _ hS hBC hC hCmp hIso hFox hEta X M M' z z' s
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, h1, h2⟩ := ((st_sep_atEveryPrime hC z s.k).and self_mem_nhdsWithin).exists
    exact ⟨μ, h2, h1⟩
  obtain ⟨c, C, hc, hE⟩ := hEta X M M' z
  obtain ⟨hL, hT, hr, ⟨x0, w0, i0, hS0, hx0, h00, h01⟩, hD⟩ := hFox X M M' z s.k s.π s.hV s.hπ _ rfl
  obtain ⟨-, ⟨c0, hc0, hc0'⟩, hL0, ⟨XX, hX⟩, -, -, hK, -⟩ := hC X M z
  have hE0 := hS _ z.G.io _ _ _ _ _ _ z.G.io_norm hL hS0
  have hiso := fun κ => (hIso _ z.G.io _ _ s.k _ _ z.β _ c0 z.T _ _ _ z.G.io_norm hL0 hL hc0 hc0' hr hS0.1 hD κ
    (hK κ).1).2
  have hS0' := (hBC _ z'.G.CC z.G.io s.φ _ _ _ _ _ _ z.G.io_norm s.φ_norm hL hE0).1.1
  rw [Matrix.map_map, show (⇑(PowerSeries.map s.φ) ∘ onS z.G.io fun a => z.β (s.π a)) =
    onS z'.G.io fun a => s.φ (z.β (s.π a)) from funext (map_restriction_eq s.φ _ _ s.mapCompEmbedding _)] at hS0'
  have hL' : Lin z'.G.io fun a => s.φ (z.β (s.π a)) := fun a => by
    have := congrArg s.φ (hL a)
    simpa only [map_sum, map_mul, s.mapCompEmbedding] using this
  have main : ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C := by
    intro μ hμ hs
    have hm : 0 < min μ (μ / c) := lt_min hμ (div_pos hμ hc)
    have hcm : c * min μ (μ / c) ≤ μ := by
      rw [mul_comm, ← le_div_iff₀ hc]; exact min_le_right _ _
    obtain ⟨η, hη, hη'⟩ := hCmp _ z'.G.io _ _ _ M'.T _ _ z'.G.io_norm hL' hT hS0' _ hm
    filter_upwards [st_small_atEveryPrime s hm, st_small_atEveryPrime s hη] with N h1 h2
    obtain ⟨a1, a2⟩ := st_count_atEveryPrime hC (s.scale N) hm.le (st_sep_mono_atEveryPrime hs (min_le_left _ _)) h1 hr hE0 hx0 h00 h01
      hiso (hη' (s.pt N).β (hC X M' (s.pt N)).2.2.1 fun i => et_diff_atEveryPrime (s.scale N) hη.le h2 _)
    refine ⟨hμ, hs, fun l hl i => (h1 l hl i).trans (min_le_left _ _), fun x' hx' => ?_, a2, ?_⟩
    · obtain ⟨κ, b1, b2⟩ := a1 x' hx'
      exact ⟨κ, b1, b2.trans (min_le_left _ _)⟩
    · rintro x' x hx' ⟨κ0, h3, h4⟩
      obtain ⟨κ, b1, b2⟩ := a1 x' hx'
      obtain ⟨e1, e2, e3⟩ := hE (s.pt N) (s.scale N) _ hm h1 x' κ0 hx' h3.1 ((h3.2 κ b1.1).trans b2)
      rw [((hK κ0).2.2.2.1 x h4).2]
      exact ⟨fun i j => (e1 i j).trans hcm, fun i l hl => (e2 i l hl).trans hcm, e3⟩
  refine ⟨⟨C, main⟩, fun hlev => ?_⟩
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ x ∈ XX, ∃ i j, μ < ‖z.eta x i j‖ := by
    refine (eventually_all_finset XX).mpr fun x hx => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hlev x (hX.1 x hx))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hj))] with μ hμ
    exact ⟨i, j, hμ⟩
  obtain ⟨μ, ⟨g1, g2⟩, g3⟩ := ((h1.and (st_sep_atEveryPrime hC z s.k)).and self_mem_nhdsWithin).exists
  filter_upwards [main μ g3 g2] with N hN x' hx' h0
  obtain ⟨κ, b1, -⟩ := hN.2.2.2.1 x' hx'
  obtain ⟨x, hx, he⟩ := hX.2.2 κ b1.1
  obtain ⟨i, j, hij⟩ := g1 x hx
  have := (hN.2.2.2.2.2 x' x hx' ⟨κ, b1, et_symm_atEveryPrime z he⟩).1 i j
  rw [h0] at this
  simp only [StepAtEveryPrime.πC, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg,
    (s.scale N).φ_norm] at this
  exact absurd hij (not_lt.mpr this)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

end
