import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.BinomialBounds

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖)
include iso
private theorem continuous_group_smul (s : G) : Continuous fun x : E => s • x := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]
variable [IsUltrametricDist E] {A : AddSubgroup E} {s : G} {c : ℝ} (c0 : 0 ≤ c) (st : ∀ x ∈ A, s • x ∈ A) (h : KernelImageSplittingBound nb s (A : Set E) c)
include c0 st h
theorem mem_closure_fixed_of_fixed {z : E} (hz : z ∈ closure (A : Set E)) (sz : s • z = z) : z ∈ closure {a ∈ (A : Set E) | s • a = a} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨f, hf, n⟩ := Metric.mem_closure_iff.1 hz (ε / (c + 1)) (by positivity)
  rw [dist_eq_norm] at n
  have m : ‖s • f - f‖ ≤ ‖z - f‖ := by
    rw [show s • f - f = -(s • (z - f)) + (z - f) by rw [smul_sub, sz]; abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, iso, max_self])
  obtain ⟨a, -, y, hy, sa, e, -, ny⟩ := h.1 _ (sub_mem (st f hf) hf) _ m
  have e2 : s • (f - y) - (f - y) = a := by rw [smul_sub, sub_sub_sub_comm, e]; abel
  refine ⟨f - y, ⟨sub_mem hf hy, h.2 _ (sub_mem hf hy) (by rw [e2, sa])⟩, ?_⟩
  rw [dist_eq_norm, ← sub_add, lt_div_iff₀ (by positivity)] at *
  have := norm_add_le (z - f) y
  unfold nb at ny
  linarith
theorem tateSen_bound_closure [CompleteSpace E] : KernelImageSplittingBound nb s (closure (A : Set E)) c := by
  have sc := continuous_group_smul iso s
  refine ⟨fun f hf M hM => ?_, fun y hy e => ?_⟩
  · have M0 : 0 ≤ M := (norm_nonneg _).trans hM
    rcases M0.eq_or_lt with z | z
    · have : f = 0 := norm_le_zero_iff.1 (z ▸ hM)
      exact ⟨0, subset_closure (zero_mem A), 0, subset_closure (zero_mem A), smul_zero s, by simp [this], by simp [nb, ← z], by simp [nb, ← z]⟩
    obtain ⟨v, v1, v2, v3, v4⟩ := controlled_sum_of_mem_closure hf (b := fun n => M * (1 / 2) ^ n) fun n => by positivity
    have v5 : ∀ n, ‖v n‖ ≤ M * (1 / 2) ^ n := fun n => by
      rcases n.eq_zero_or_pos with rfl | q
      · have v6 : ‖v 0 - f‖ ≤ M * (1 / 2) ^ 0 := by
          refine le_of_eq_of_le ?_ v3.le
          first | rfl | (rw [← norm_neg]; congr 1; abel)
        rw [← sub_add_cancel (v 0) f]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v6 (by simpa [nb] using hM))
      · exact (v4 n q).le
    choose a ha y hy sa e na ny using fun n => h.1 (v n) (v2 n) _ (v5 n)
    have key : ∀ w : ℕ → E, (∀ n, w n ∈ A) → (∀ n, ‖w n‖ ≤ c * (M * (1 / 2) ^ n)) → ∃ W ∈ closure (A : Set E), HasSum w W ∧ ‖W‖ ≤ c * M := fun w w1 w2 => by
      have : Summable w := .of_norm_bounded ((summable_geometric_two.mul_left M).mul_left c) w2
      exact ⟨_, mem_closure_of_tendsto this.hasSum (.of_forall fun T => sum_mem fun n _ => w1 n), this.hasSum,
        IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => (w2 n).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right M0 (pow_le_one₀ (by norm_num) (by norm_num))) c0)⟩
    obtain ⟨a', a1, a2, a3⟩ := key a ha na
    obtain ⟨y', y1, y2, y3⟩ := key y hy ny
    have mp : ∀ {w W}, HasSum w W → HasSum (fun n : ℕ => s • w n) (s • W : E) := fun q => q.map (MulSemiringAction.toRingHom G E s) sc
    refine ⟨a', a1, y', y1, (mp a2).unique (by simpa only [sa] using a2), ?_, a3, y3⟩
    have := (a2.add ((mp y2).sub y2)).tendsto_sum_nat
    simp only [← e] at this
    exact tendsto_nhds_unique v1 (this.comp (tendsto_add_atTop_nat 1))
  · have z1 : s • y - y ∈ closure (A : Set E) := map_mem_closure (f := fun y => s • y - y) (by fun_prop) hy fun x hx => sub_mem (st x hx) hx
    have cl : IsClosed {q : E × E | ‖q.1‖ ≤ c * ‖q.1 - (s • q.2 - q.2)‖} := isClosed_le (by fun_prop) (by fun_prop)
    have : (s • y - y, y) ∈ closure ({a ∈ (A : Set E) | s • a = a} ×ˢ (A : Set E)) := by rw [closure_prod_eq]; exact ⟨mem_closure_fixed_of_fixed iso c0 st h z1 e, hy⟩
    have := cl.closure_subset_iff.2 (by
      rintro ⟨a, x⟩ ⟨⟨a1, a2⟩, x1⟩
      dsimp only at a1 a2 x1
      obtain ⟨a', -, y', hy', sa, e', na, -⟩ := h.1 _ (sub_mem a1 (sub_mem (st x x1) x1)) _ le_rfl
      have e2 : s • (y' + x) - (y' + x) = a - a' := by rw [smul_add, eq_comm, sub_eq_iff_eq_add]; exact (sub_eq_iff_eq_add.1 e').trans (by abel)
      have := h.2 _ (add_mem hy' x1) (by rw [e2, smul_sub, a2, sa])
      rw [this, sub_self, eq_comm, sub_eq_zero] at e2
      subst e2; exact na) this
    simpa [sub_eq_zero] using this
end
private def fixedElementsAddSubgroup {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] (J : Subgroup G) (X : Subring E) : AddSubgroup E where
  carrier := FixedElements₂ J X
  add_mem' a b := ⟨add_mem a.1 b.1, fun s hs => by rw [smul_add, a.2 s hs, b.2 s hs]⟩
  zero_mem' := ⟨zero_mem X, fun s _ => smul_zero s⟩
  neg_mem' a := ⟨neg_mem a.1, fun s hs => by rw [smul_neg, a.2 s hs]⟩
theorem TateSenConditions.fix {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] {X : Subring E} {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p X κ χ k e H 𝒩) {t g : G}
    (t1 : κ t = p ^ k) (t2 : χ t = 1) (g1 : κ g = 0) (g2 : (χ g : ℤ_[p]) = 1 + e) {x : E} (a : ∀ s ∈ H, s • x = x) (b : t • x = x) (s : G) (c : χ s = 1 ∨ g • x = x) : s • x = x := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, m, hN⟩ := h.con x ε hε
  obtain ⟨i, j, r, hr, n, hn, q, j0, -⟩ := (dn_holds₂ p G E X κ χ k e H 𝒩 h).2.2.2 t g s t1 t2 g1 g2 N m 1 one_pos
  have f1 : t ^ i • x = x := pow_mem (MulAction.mem_stabilizer_iff.2 b) i
  have f2 : g ^ j • x = x := by
    rcases c with c | c
    · simp [j0 c]
    · exact pow_mem (MulAction.mem_stabilizer_iff.2 c) j
  have : s • x - x = (t ^ i * g ^ j * r) • (n • x - (1 : G) • x) := by rw [smul_sub, ← mul_smul, ← q, one_smul, mul_smul, mul_smul, a r hr, f2, f1]
  rw [this, h.iso, zero_add]; exact hN n hn
theorem cp_holds₂ : TateSenCompletion := by
  intro p _ G E _ _ _ _ _ o iso X κ χ k e H 𝒩 h de lo
  obtain ⟨hn, ⟨t, t1, t2⟩, ⟨g, g1, g2⟩, -⟩ := dn_holds₂ p G E X κ χ k e H 𝒩 h
  have c0 : (0 : ℝ) ≤ p ^ 2 := by positivity
  have st : ∀ (J : Subgroup G) [J.Normal] (s : G), ∀ x ∈ fixedElementsAddSubgroup J X, s • x ∈ fixedElementsAddSubgroup J X := fun J _ s x hx => ⟨h.stb s x hx.1, (smul_mem_fxr_of_normal J s x ⟨trivial, hx.2⟩).2⟩
  have eq : ∀ J : Subgroup G, FixedElements₂ J (Set.univ : Set E) ⊆ closure (FixedElements₂ J (X : Set E)) → FixedElements₂ J (Set.univ : Set E) = closure (FixedElements₂ J (X : Set E)) := fun J q =>
    q.antisymm ((isClosed_fixedRing_of_isometry iso J).closure_subset_iff.2 fun x hx => ⟨trivial, hx.2⟩)
  have hk : H ≤ χ.ker := fun s hs => ((h.ker s).1 hs).2
  have a1 : FixedElements₂ H (Set.univ : Set E) ⊆ closure (FixedElements₂ H (X : Set E)) := fun f hf => by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, n⟩ := Metric.mem_closure_iff.1 (de f) (ε / (p ^ 2 + 1)) (by positivity)
    obtain ⟨N, m, hN⟩ := lo y hy
    obtain ⟨x, hx, ⟨x1, x2⟩, x3⟩ := h.tr N m
    have := (h.bas.2.1 N m).2
    have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
    rw [finsum_eq_sum_of_fintype] at x2
    refine ⟨∑ q : H ⧸ N.subgroupOf H, (q.out : G) • (x * y), ⟨sum_mem fun q _ => h.stb _ _ (mul_mem hx hy), fun s hs => ?_⟩, ?_⟩
    · rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm (⟨s, hs⟩ : H)) fun q : H ⧸ N.subgroupOf H => (q.out : G) • (x * y)]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) ((⟨s, hs⟩ : H) * q.out)
      have e : (MulAction.toPerm (⟨s, hs⟩ : H)) q = QuotientGroup.mk ((⟨s, hs⟩ : H) * q.out) := (MulAction.Quotient.mk_smul_out _ _ _).symm
      have nx : (n.1.1 : G) • (x * y) = x * y := by rw [smul_mul', x1 _ ⟨n.1.2, n.2⟩, hN n.1.1 n.2]
      rw [e, hn]
      simp only [Subgroup.coe_mul, mul_smul, nx]
    · have fq : ∀ q : H, (q : G) • f = f := fun q => hf.2 _ q.2
      rw [dist_eq_norm, show f - ∑ q : H ⧸ N.subgroupOf H, (q.out : G) • (x * y) = ∑ q : H ⧸ N.subgroupOf H, (q.out : G) • (x * (f - y)) by
        simp only [mul_sub, smul_sub, Finset.sum_sub_distrib, smul_mul' _ x f, fq, ← Finset.sum_mul, x2, one_mul]]
      rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at n
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := p ^ 2 * ‖f - y‖) (by positivity) fun q _ => ?_).trans_lt (by nlinarith [norm_nonneg (f - y)])
      rw [iso]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right x3 (norm_nonneg _))
  have a2 : FixedElements₂ χ.ker (Set.univ : Set E) ⊆ closure (FixedElements₂ χ.ker (X : Set E)) := fun f hf =>
    closure_mono (fun x hx => by exact ⟨hx.1.1, fun s hs => h.fix t1 t2 g1 g2 hx.1.2 hx.2 s (.inl hs)⟩)
      (mem_closure_fixed_of_fixed iso (A := fixedElementsAddSubgroup H X) c0 (st H t) (h.s1 t t1 t2) (a1 ⟨trivial, fun s hs => hf.2 s (hk hs)⟩) (hf.2 t t2))
  have a3 : FixedElements₂ (⊤ : Subgroup G) (Set.univ : Set E) ⊆ closure (FixedElements₂ (⊤ : Subgroup G) (X : Set E)) := fun f hf =>
    closure_mono (fun x hx => by exact ⟨hx.1.1, fun s _ => h.fix t1 t2 g1 g2 (fun r hr => hx.1.2 r (hk hr)) (hx.1.2 t t2) s (.inr hx.2)⟩)
      (mem_closure_fixed_of_fixed iso (A := fixedElementsAddSubgroup χ.ker X) c0 (st _ g) (h.s2 g g1 g2) (a2 ⟨trivial, fun s _ => hf.2 s trivial⟩) (hf.2 g trivial))
  refine ⟨{ h with
    stb := fun _ _ _ => trivial
    tr := fun N m => (h.tr N m).imp fun x hx => ⟨trivial, hx.2⟩
    s1 := fun s a b => ?_
    s2 := fun s a b => ?_ }, ?_⟩
  · rw [Subring.coe_top, eq _ a1]; exact tateSen_bound_closure iso (A := fixedElementsAddSubgroup H X) c0 (st H s) (h.s1 s a b)
  · rw [Subring.coe_top, eq _ a2]; exact tateSen_bound_closure iso (A := fixedElementsAddSubgroup χ.ker X) c0 (st _ s) (h.s2 s a b)
  · rintro J (rfl | rfl | rfl) <;> assumption
end ProPGrothendieck.SenTheoryCharts
