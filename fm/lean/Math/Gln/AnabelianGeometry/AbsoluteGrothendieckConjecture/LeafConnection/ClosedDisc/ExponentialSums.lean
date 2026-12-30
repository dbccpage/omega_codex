import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.ExponentialIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.HolomorphicRing

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m : ℕ} {r : Fin (m + 1) → ℝ}

def boundedExpSums (r : Fin (m + 1) → ℝ) (L : AddSubgroup (Fin (m + 1) → CC)) (c : ℝ) : AddSubgroup (PS m CC) :=
  AddSubgroup.closure {φ | ∃ y ∈ L, ∃ f, HasGaussNormLe r f c ∧ φ = ex y * f}

theorem exp_mul_mem_boundedExpSums {L : AddSubgroup (Fin (m + 1) → CC)} {c : ℝ} {y : Fin (m + 1) → CC} (hy : y ∈ L)
    {f : PS m CC} (hf : HasGaussNormLe r f c) : ex y * f ∈ boundedExpSums r L c :=
  AddSubgroup.subset_closure ⟨y, hy, f, hf, rfl⟩

theorem boundedExpSums_mono₂ {L L' : AddSubgroup (Fin (m + 1) → CC)} {c c' : ℝ} (hL : L ≤ L') (hc : c ≤ c')
    {φ : PS m CC} (h : φ ∈ boundedExpSums r L c) : φ ∈ boundedExpSums r L' c' := by
  refine AddSubgroup.closure_mono ?_ h
  rintro _ ⟨a, ha, f, hf, rfl⟩
  exact ⟨a, hL ha, f, gaussLe_mono hf hc, rfl⟩

theorem mem_boundedExpSums_of_polydiscBound (L : AddSubgroup (Fin (m + 1) → CC)) {c : ℝ} {f : PS m CC} (hf : HasGaussNormLe r f c) :
    f ∈ boundedExpSums r L c := by
  have := exp_mul_mem_boundedExpSums (zero_mem L) hf
  rwa [expSeries_zero₂, one_mul] at this

theorem mul_mem_boundedExpSums₂ (hr : ∀ i, 0 ≤ r i) {L : AddSubgroup (Fin (m + 1) → CC)} {c c' : ℝ} {y z : PS m CC}
    (hy : y ∈ boundedExpSums r L c) (hz : z ∈ boundedExpSums r L c') : y * z ∈ boundedExpSums r L (c * c') := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hy
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, hb, f', hf', rfl⟩ := hz
      rw [mul_mul_mul_comm, ← expSeries_add]
      exact exp_mul_mem_boundedExpSums (add_mem ha hb) (gaussLe_mul hr hf hf')
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem pow_mem_boundedExpSums (hr : ∀ i, 0 ≤ r i) {L : AddSubgroup (Fin (m + 1) → CC)} {c : ℝ} {φ : PS m CC}
    (h : φ ∈ boundedExpSums r L c) (n : ℕ) : φ ^ n ∈ boundedExpSums r L (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mem_boundedExpSums_of_polydiscBound L (gaussLe_one₂ r)
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_mem_boundedExpSums₂ hr ih h

def expConvergencePolydisc (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    (hr : ∀ i, 0 ≤ r i) : AddSubgroup (Fin (m + 1) → CC) :=
  AddSubgroup.pi Set.univ fun i => expConvergenceDisc p CC (r i) (hr i)

theorem mem_expConvergencePolydisc (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC} :
    y ∈ expConvergencePolydisc p CC hr ↔ ∀ i, r i * ‖y i‖ < expConvergenceRadius p :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

open Classical in
theorem boundedExpSums_normal_form (hP : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {N L : AddSubgroup (Fin (m + 1) → CC)}
    (hN : N ≤ expConvergencePolydisc p CC hr) {c : ℝ} {φ : PS m CC} (h : φ ∈ boundedExpSums r L c) :
    ∃ G : ((Fin (m + 1) → CC) ⧸ N) →₀ PS m CC, (∀ k, MvPowerSeries.IsRestricted r (G k)) ∧
      (∀ k, (∀ y ∈ L, k ≠ QuotientAddGroup.mk y) → G k = 0) ∧ φ = G.sum fun k f => ex k.out * f := by
  induction h using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨y, hy, f, hf, rfl⟩ := hφ
    have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk y : (Fin (m + 1) → CC) ⧸ N))
    refine ⟨Finsupp.single (QuotientAddGroup.mk y) (ex (-(QuotientAddGroup.mk y : (Fin (m + 1) → CC) ⧸ N).out + y)
      * f), fun k => ?_, fun k hk => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact (gaussLe_mul hr (gaussLe_expSeries_one hP hr ((mem_expConvergencePolydisc hr).1 (hN h1))) hf).1
      · exact (gaussLe_zero r le_rfl).1
    · exact Finsupp.single_eq_of_ne (hk y hy)
    · rw [Finsupp.sum_single_index (mul_zero _), ← mul_assoc, ← expSeries_add, add_neg_cancel_left]
  | zero => exact ⟨0, fun k => (gaussLe_zero r le_rfl).1, fun k _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, h1, h2, rfl⟩ := hx
    obtain ⟨G', h1', h2', rfl⟩ := hy
    refine ⟨G + G', fun k => ?_, fun k hk => by simp [h2 k hk, h2' k hk], ?_⟩
    · obtain ⟨K, -, hK⟩ := Le_of_restr (h1 k)
      obtain ⟨K', -, hK'⟩ := Le_of_restr (h1' k)
      exact (gaussLe_add hr hK hK').1
    · rw [Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _]
  | neg x _ hx =>
    obtain ⟨G, h1, h2, rfl⟩ := hx
    refine ⟨-G, fun k => ?_, fun k hk => by simp [h2 k hk], ?_⟩
    · obtain ⟨K, -, hK⟩ := Le_of_restr (h1 k)
      exact (gaussLe_neg hK).1
    · rw [Finsupp.sum_neg_index (fun _ => mul_zero _)]
      simp [Finsupp.sum]

theorem exp_notMem_boundedExpSums (hP : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {M L : AddSubgroup (Fin (m + 1) → CC)}
    (hM : ∀ y ∈ M, y ∉ expConvergencePolydisc p CC (fun i => (hr i).le) → ∃ i, expConvergenceRadius p < r i * ‖y i‖)
    (hT : M ⊓ expConvergencePolydisc p CC (fun i => (hr i).le) ≤ L) (hL : L ≤ M) {a : Fin (m + 1) → CC} (haM : a ∈ M)
    (ha : a ∉ L) {c : ℝ} : (ex a : PS m CC) ∉ boundedExpSums r L c := by
  classical
  intro h
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  set N := M ⊓ expConvergencePolydisc p CC hr0 with hN
  obtain ⟨G, h1, h2, h3⟩ := boundedExpSums_normal_form hP hr0 (N := N) inf_le_right h
  set k0 : (Fin (m + 1) → CC) ⧸ N := QuotientAddGroup.mk a with hk0
  have e0 : -k0.out + a ∈ N := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' k0)
  have hG0 : G k0 = 0 := h2 k0 fun y hy e => ha (by
    have := hT (QuotientAddGroup.eq.1 e.symm)
    simpa using add_mem hy this)
  have hout : ∀ y ∈ M, (QuotientAddGroup.mk y : (Fin (m + 1) → CC) ⧸ N).out ∈ M := fun y hy => by
    have e : -(QuotientAddGroup.mk y : (Fin (m + 1) → CC) ⧸ N).out + y ∈ N :=
      QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    simpa using sub_mem hy e.1
  have hk : k0 ∉ G.support := by simpa using hG0
  have hin : ∀ k ∈ insert k0 G.support, k.out ∈ M := fun k hk => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hout a haM
    · by_contra hc
      exact Finsupp.mem_support_iff.1 hk (h2 k fun y hy e => hc (e ▸ hout y (hL hy)))
  have key := eq_zero_of_sum_exp_mul_eq_zero hP hr (insert k0 G.support) (fun k => k.out)
    (fun k => if k = k0 then -ex (-k0.out + a) else G k) (fun k _ => ?_) (fun k hk k' hk' hne => ?_) ?_
    k0 (Finset.mem_insert_self _ _)
  · simp only [if_true, neg_eq_zero] at key
    exact expSeries_ne_zero₂ _ key
  · split_ifs
    · exact (gaussLe_neg (gaussLe_expSeries_one hP hr0 ((mem_expConvergencePolydisc hr0).1 e0.2))).1
    · exact h1 k
  · refine hM (k.out - k'.out) (sub_mem (hin k hk) (hin k' hk')) fun hs => hne ?_
    rw [← QuotientAddGroup.out_eq' k, ← QuotientAddGroup.out_eq' k']
    refine (QuotientAddGroup.eq.2 ?_).symm
    rw [neg_add_eq_sub]
    exact AddSubgroup.mem_inf.2 ⟨sub_mem (hin k hk) (hin k' hk'), hs⟩
  · rw [Finset.sum_insert hk, if_pos rfl, mul_neg, ← expSeries_add, add_neg_cancel_left, h3, neg_add_eq_zero,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun k hk' => by rw [if_neg fun e : k = k0 => hk (e ▸ hk')]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
