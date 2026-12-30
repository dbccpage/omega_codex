import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.TwoPointSequences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem step_frm_eq_sum_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (j : Fin (M.d + 1)) (y : Fin M'.h → z'.G.CC) :
    z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  classical
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    have h := s.hc j (Pi.single i' 1)
    rw [form, form, Finset.sum_eq_single i' (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)] at h
    simpa using h
  simp only [GaussField₂.frm, StepAtEveryPrime.πC, h1, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  change _ = _ * (z'.G.io (GaussFieldAbelConverse.zc p _) * _)
  ring

theorem norm_step_entry_sub_le_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ : ℝ} {x : z.G.CC} {x' : z'.G.CC}
    (h : ∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ) (j k : Fin (M.d + 1)) :
    ‖z'.E x' (s.ι j) (s.ι k) - s.φ (z.E x j k)‖ ≤ (∑ i, ‖z.c j i‖) * μ := by
  rw [PtAtEveryPrime.E, step_frm_eq_sum_atEveryPrime, PtAtEveryPrime.E, GaussField₂.frm, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, s.mapCompEmbedding, ← mul_sub, norm_mul, z'.G.io_norm]
  exact mul_le_mul_of_nonneg_left (h i k) (norm_nonneg _)

theorem tendsto_step_E_atEveryPrime (h : W82.InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {x : z.G.CC} (x' : ℕ → z'.G.CC)
    (hx : ∀ᶠ N in atTop, (s.pt N).Cl (x' N) ∧ (s.scale N).Clu (x' N) x) (j k : Fin (M.d + 1)) :
    Tendsto (fun N => (s.pt N).E (x' N) (s.ι j) (s.ι k)) atTop (𝓝 (s.φ (z.E x j k))) := by
  obtain ⟨⟨μ0, hμ0, hS⟩, ⟨C, hC⟩, -⟩ := h.h.step X M M' z z' s
  refine (Metric.tendsto_nhds (α := z'.G.CC)).mpr fun ε hε => ?_
  have hB : 0 ≤ ∑ i, ‖z.c j i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set B := ∑ i, ‖z.c j i‖
  have hμ : 0 < min μ0 (ε / (B + 1)) := lt_min hμ0 (by positivity)
  filter_upwards [hx, hC _ hμ fun κ κ' a b c => hS κ κ' a b (c.trans (min_le_left _ _))] with N h1 h2
  obtain ⟨κ0, a, h3, h4⟩ := h1.2
  have h5 := norm_step_entry_sub_le_atEveryPrime (s.scale N) (h2.2.2.2.2.2 (x' N) x h1.1 ⟨κ0, h3, _, h4⟩).1 j k
  refine ((dist_eq_norm _ _).trans_le h5).trans_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans_lt ?_)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

open Classical in
theorem exists_two_clustering_sequences_atEveryPrime (h : W82.InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {x : z.G.CC} (hx : z.Cl x) (h1 : z.m x ≠ 1)
    (XX : ℕ → Finset z'.G.CC) (hX : ∀ N, (s.pt N).Reps (XX N)) (hm : ∀ N, ∀ y ∈ XX N, (s.pt N).m y = 1) :
    ∃ x1 x2 : ℕ → z'.G.CC, ∀ᶠ N in atTop, x1 N ≠ x2 N ∧ (x1 N ∈ XX N ∧ (s.scale N).Clu (x1 N) x) ∧
      x2 N ∈ XX N ∧ (s.scale N).Clu (x2 N) x := by
  obtain ⟨⟨μ0, hμ0, hS⟩, ⟨C, hC⟩, -⟩ := h.h.step X M M' z z' s
  have h2 : ∀ᶠ N in atTop, ∃ y : z'.G.CC × z'.G.CC, y.1 ≠ y.2 ∧ (y.1 ∈ XX N ∧ (s.scale N).Clu y.1 x) ∧
      y.2 ∈ XX N ∧ (s.scale N).Clu y.2 x := by
    filter_upwards [hC μ0 hμ0 hS] with N hN
    have h3 := (hN.2.2.2.2.1 (XX N) (hX N) x hx).1
    have h5 := ((Finset.card_eq_sum_ones _).trans
      (Finset.sum_congr rfl fun y hy => (hm N y (Finset.mem_filter.mp hy).1).symm)).trans h3
    have h4 : 0 < z.m x := hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp ((by omega : 1 < z.m x).trans_eq h5.symm)
    exact ⟨(a, b), hab, Finset.mem_filter.mp ha, Finset.mem_filter.mp hb⟩
  obtain ⟨y, hy⟩ := h2.choice
  exact ⟨fun N => (y N).1, fun N => (y N).2, hy⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
