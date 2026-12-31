import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ClosedConvexSets

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem co_closed (A : Set X) : IsClosed (co A) := isClosed_of_closure_subset fun _ hx K a b d => closure_minimal (s := co A) (fun _ hy => hy K a b d) a hx
theorem cone_convexHull (A : Set X) : IsClosedUnderAddSmul (co A) := ⟨fun _ _ b _ => b.zero, fun c _ h K a b d => b.smul c (h K a b d), fun _ h _ k K a b d => b.box (h K a b d) (k K a b d)⟩
theorem sub_co (A : Set X) : A ⊆ co A := fun _ h _ _ _ d => d h
theorem co_le (h : IsClosed K) (k : IsClosedUnderAddSmul K) (l : A ⊆ K) : co A ⊆ K := fun _ m => m K h k l
theorem co_mono (l : A ⊆ co B) : co A ⊆ co B := co_le (co_closed B) (cone_convexHull B) l
theorem cone_closure (k : IsClosedUnderAddSmul K) : IsClosedUnderAddSmul (closure K) := ⟨subset_closure k.zero,
  fun c _ hx => map_mem_closure (HCone.continuous_smul.comp (.prodMk_right c)) hx fun _ => k.smul c,
  fun _ hx _ hy => map_mem_closure₂ continuous_box hx hy fun _ a _ b => k.box a b⟩
theorem co_cl (k : IsClosedUnderAddSmul K) (l : A ⊆ K) : co A ⊆ closure K := co_le isClosed_closure (cone_closure k) (l.trans subset_closure)
theorem co_nonneg₁ (h : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ ip x y) : ∀ y ∈ co B, ∀ x ∈ A, 0 ≤ ip y x := fun y m x a => by
  have : IsClosed {y | ∀ x ∈ A, 0 ≤ ip x y} := by
    simpa only [coneInner_comm] using (IsClosedConvex.all fun x => IsClosedConvex.all fun _ : x ∈ A => closedConvex_setOf_le_inner₂ x 0).1
  exact coneInner_comm x y ▸ co_le this (isCone_inner_nonneg₂ A) (fun y b x a => h x a y b) m x a
theorem co_nonneg (h : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ ip x y) : ∀ x ∈ co A, ∀ y ∈ co B, 0 ≤ ip x y := co_nonneg₁ (co_nonneg₁ h)
theorem Perp.symm (h : Perp A B) : Perp B A := fun x a y b => coneInner_comm y x ▸ h y b x a
theorem Perp.mono' (h : Perp A B) (l : A' ⊆ co A) (l' : B' ⊆ co B) : Perp A' B' := fun x a y b => h x (co_mono l a) y (co_mono l' b)
theorem Perp.mono (h : Perp A B) (l : A' ⊆ A) (l' : B' ⊆ B) : Perp A' B' := h.mono' (l.trans (sub_co _)) (l'.trans (sub_co _))
theorem Perp.ip0 (h : Perp A B) (a : x ∈ A) (b : y ∈ B) : ip x y = 0 := h x (sub_co _ a) y (sub_co _ b)
theorem Perp.of_le (k : IsClosedUnderAddSmul K) (k' : IsClosedUnderAddSmul K') (l : A ⊆ K) (l' : B ⊆ K') (h : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ ip x y)
    (h' : ∀ x ∈ K, ∀ y ∈ K', ip x y ≤ 0) : Perp A B := fun x a y b => le_antisymm
  (isClosed_Iic.closure_subset (map_mem_closure₂ (u := Iic 0) continuous_coneInner (co_cl k l a) (co_cl k' l' b) h')) (co_nonneg h x a y b)
theorem perp_one (h : ip x y = 0) : Perp {x} {y} := .of_le (isCone_ray₂ x) (isCone_ray₂ y) (singleton_subset_iff.2 ⟨1, one_smul _ _⟩) (singleton_subset_iff.2 ⟨1, one_smul _ _⟩)
  (by rintro _ rfl _ rfl; exact h.ge) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [coneInner_smul_smul, h, mul_zero])
theorem Perp.prod (h : Perp A B) (a : x ∈ co A) (a' : x' ∈ co A) (b : y ∈ co B) (b' : y' ∈ co B) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := prodStmt X _ _ (cone_convexHull A) (cone_convexHull B) h x a x' a' y b y' b'
theorem Perp.split (h : Perp A B) (m : z ∈ co (A ∪ B)) : ∃ x ∈ co A, ∃ y ∈ co B, z = x ⊞₂ y := by
  refine co_le (K := {z | ∃ x ∈ co A, ∃ y ∈ co B, z = x ⊞₂ y}) (isSeqClosed_iff_isClosed.1 fun s z ms t => ?_)
    ⟨⟨0, (cone_convexHull A).zero, 0, (cone_convexHull B).zero, by simp⟩, ?_, ?_⟩ ?_ m
  · choose x a y b e using ms
    have k := fun n m => (h.prod (a n) (a m) (b n) (b m)).1
    simp only [← e] at k
    have c := Metric.cauchySeq_iff.1 t.cauchySeq
    obtain ⟨x', hx⟩ := cauchySeq_tendsto_of_complete (u := x) (Metric.cauchySeq_iff.2 fun ε e => (c ε e).imp fun N a m b n c =>
      (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero |>.1 (by linarith [k m n, sq_nonneg (dist (y m) (y n))])).trans_lt (a m b n c))
    obtain ⟨y', hy⟩ := cauchySeq_tendsto_of_complete (u := y) (Metric.cauchySeq_iff.2 fun ε e => (c ε e).imp fun N a m b n c =>
      (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero |>.1 (by linarith [k m n, sq_nonneg (dist (x m) (x n))])).trans_lt (a m b n c))
    exact ⟨x', (co_closed A).mem_of_tendsto hx (.of_forall a), y', (co_closed B).mem_of_tendsto hy (.of_forall b),
      tendsto_nhds_unique t (((continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)).congr fun n => (e n).symm)⟩
  · rintro c _ ⟨x, a, y, b, rfl⟩
    exact ⟨_, (cone_convexHull A).smul c a, _, (cone_convexHull B).smul c b, smul_box _ _ _⟩
  · rintro _ ⟨x, a, y, b, rfl⟩ _ ⟨x', a', y', b', rfl⟩
    exact ⟨_, (cone_convexHull A).box a a', _, (cone_convexHull B).box b b', (h.prod a a' b b').2.2⟩
  · rintro x (a | a)
    exacts [⟨x, sub_co _ a, 0, (cone_convexHull B).zero, by simp⟩, ⟨0, (cone_convexHull A).zero, x, sub_co _ a, by simp⟩]
theorem Perp.union (h : Perp A' (A ∪ B)) (k : Perp A B) : Perp (A' ∪ A) B := fun z m w b => by
  obtain ⟨x, a, y, c, rfl⟩ := (h.mono le_rfl subset_union_left).split m
  have := (h.prod a (cone_convexHull _).zero (co_mono (subset_union_left.trans (sub_co _)) c) (co_mono (subset_union_right.trans (sub_co _)) b)).2.1
  simpa [k y c w b] using this
theorem Perp.ins (h : Perp {x} (A ∪ B)) (k : Perp A B) : Perp (insert x A) B := h.union k
theorem isCone_image_of_isometry (k : IsClosedUnderAddSmul K) (i : Iso r) : IsClosedUnderAddSmul (r '' K) := ⟨⟨0, k.zero, i.zero⟩,
  by rintro c _ ⟨x, a, rfl⟩; exact ⟨_, k.smul c a, i.smul _ _⟩, by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; exact ⟨_, k.box a b, i.box _ _⟩⟩
theorem co_image (i : Iso r) (A : Set X) : co (r '' A) = r '' co A := (co_le (i.1.isClosedEmbedding.isClosedMap _ (co_closed A))
  (isCone_image_of_isometry (cone_convexHull A) i) (image_mono (sub_co A))).antisymm (image_subset_iff.2 (co_le ((co_closed _).preimage i.1.continuous)
    ⟨by rw [mem_preimage, i.zero]; exact (cone_convexHull _).zero, fun c x a => by rw [mem_preimage, i.smul]; exact (cone_convexHull _).smul c a,
      fun x a y b => by rw [mem_preimage, i.box]; exact (cone_convexHull _).box a b⟩ fun x a => sub_co _ ⟨x, a, rfl⟩))
theorem Perp.image (h : Perp A B) (i : Iso r) : Perp (r '' A) (r '' B) := by
  rw [Perp, co_image i, co_image i]
  rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
  rw [i.cone_inner_map_map, h x a y b]
theorem Perp.four (h : Perp {x, x'} {y, y'}) : ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := (h.prod (sub_co _ (by simp)) (sub_co _ (by simp)) (sub_co _ (by simp)) (sub_co _ (by simp))).2
theorem Perp.assoc (h : Perp {x} {y, z}) : x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z ∧ ip x (y ⊞₂ z) = 0 ∧ ip (x ⊞₂ y) z = ip y z ∧
    dist (x ⊞₂ y) (x ⊞₂ z) = dist y z := by
  have a : x ∈ co {x} := sub_co _ rfl
  have b : y ∈ co {y, z} := sub_co _ (by simp)
  have c : z ∈ co {y, z} := sub_co _ (by simp)
  have k := (h.prod a (cone_convexHull _).zero b c).2
  have k' := (h.prod a a b c).1
  simp only [zero_box, box_zero, coneInner_zero_right, zero_add, dist_self, zero_pow two_ne_zero] at k k'
  exact ⟨k.2.symm, h _ a _ ((cone_convexHull _).box b c), k.1, (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 k'⟩
theorem dist_le_sqrt_add_norm (d : dist x x' ≤ nrm κ) (h : nrm κ ^ 2 ≤ ip x κ) (e : κ = y ⊞₂ z) (p : Perp {z} {y, x'}) :
    dist x κ ≤ √(2 * (nrm x' * nrm y)) + nrm x' := by
  have a : ip x' κ = ip y x' := by rw [e, coneInner_comm, box_comm]; exact p.assoc.2.2.1
  have b := pow_le_pow_left₀ dist_nonneg d 2
  have c : dist x (κ ⊞₂ x') ≤ √(2 * (nrm x' * nrm y)) := Real.le_sqrt_of_sq_le (by
    rw [dist_sq_eq] at b ⊢
    rw [nrm_box_sq]
    linarith [coneInner_box_superadditive x κ x', coneInner_comm κ x', (abs_le.1 (abs_coneInner_le y x')).2])
  linarith [dist_triangle x (κ ⊞₂ x') κ, dist_box_self κ x', dist_comm κ (κ ⊞₂ x')]
theorem Flat.of (h : FlatCone K) (l : A ⊆ K) : Flat A := ⟨(cone_convexHull A).1, (cone_convexHull A).2.1, (cone_convexHull A).2.2, fun x a y b z c => by
  have k := co_cl (isCone_of_flatCone h) l
  have m : (x, y, z) ∈ closure (K ×ˢ K ×ˢ K) := by rw [closure_prod_eq, closure_prod_eq]; exact ⟨k a, k b, k c⟩
  refine closure_minimal (t := {p : X × X × X | ip p.2.2 (p.1 ⊞₂ p.2.1) = ip p.2.2 p.1 + ip p.2.2 p.2.1})
    (fun p m => h.add _ m.1 _ m.2.1 _ m.2.2) (isClosed_eq ?_ ?_) m
  · exact continuous_coneInner.comp (continuous_snd.snd.prodMk (continuous_box.comp (continuous_fst.prodMk continuous_snd.fst)))
  · unfold ip nrm; fun_prop⟩
theorem flat_two (x y : X) : Flat {x, y} := by
  have s : ∀ (x y : X) (a b c : ℝ≥0), ip (c • x) (a • x ⊞₂ b • y) = c * (a * nrm x ^ 2 + b * ip x y) := fun x y a b c => by
    rcases eq_or_ne a 0 with rfl | h
    · simp [coneInner_smul_smul, mul_assoc]
    · have := inner_box_self₄ (a • x) (b • y)
      rw [coneInner_smul_left, coneInner_smul_smul, nrm_smul] at this
      rw [coneInner_smul_left]; congr 1
      exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 h) (by linarith)
  have s' : ∀ a b c : ℝ≥0, ip (c • y) (a • x ⊞₂ b • y) = c * (b * nrm y ^ 2 + a * ip x y) := fun a b c => by
    rw [box_comm, s, coneInner_comm]
  have key : ∀ a b c d : ℝ≥0, ip (a • x ⊞₂ b • y) (c • x ⊞₂ d • y) ≤ ip (c • x) (a • x ⊞₂ b • y) + ip (d • y) (a • x ⊞₂ b • y) →
      (a • x ⊞₂ b • y) ⊞₂ (c • x ⊞₂ d • y) = (a + c) • x ⊞₂ (b + d) • y := fun a b c d h => eq_of_sq (by
    have k := coneInner_box_superadditive ((a • x ⊞₂ b • y) ⊞₂ (c • x ⊞₂ d • y)) ((a + c) • x) ((b + d) • y)
    have k₁ := coneInner_box_superadditive ((a + c) • x) (a • x ⊞₂ b • y) (c • x ⊞₂ d • y)
    have k₂ := coneInner_box_superadditive ((b + d) • y) (a • x ⊞₂ b • y) (c • x ⊞₂ d • y)
    rw [coneInner_comm _ (_ ⊞₂ _ ⊞₂ _)] at k₁ k₂
    simp only [s, s', nrm_box_sq, nrm_smul, coneInner_smul_smul, NNReal.coe_add] at *
    linarith)
  have bil : ∀ a b c d : ℝ≥0, ip (a • x ⊞₂ b • y) (c • x ⊞₂ d • y) = ip (c • x) (a • x ⊞₂ b • y) + ip (d • y) (a • x ⊞₂ b • y) :=
    fun a b c d => by
    have k := key a b c 0 (by simp [coneInner_comm])
    rw [HCone.zero_smul, box_zero, add_zero, box_comm] at k
    rw [cone_inner_add_swap, coneInner_comm, coneInner_comm _ (d • y)]
    rw [k, s', s', coneInner_smul_smul, coneInner_comm y]; push_cast; ring
  have add := fun a b c d => key a b c d (bil a b c d).le
  refine Flat.of (K := {z | ∃ a b : ℝ≥0, z = a • x ⊞₂ b • y}) ⟨⟨0, 0, by simp⟩, ?_, ?_, ?_⟩ ?_
  · rintro c _ ⟨a, b, rfl⟩; exact ⟨c * a, c * b, by rw [smul_box, mul_smul, mul_smul]⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩; exact ⟨_, _, add a b c d⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [add, bil, s, s', NNReal.coe_add]; ring
  · rintro _ (rfl | rfl)
    exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
theorem Flat.inner_box_add_of_flat (h : Flat A) (a : x ∈ co A) (b : y ∈ co A) (m : z ∈ co A) : ip z (x ⊞₂ y) = ip z x + ip z y := h.add x a y b z m
theorem Flat.mono (h : Flat A) (l : B ⊆ co A) : Flat B := Flat.of h l
theorem flat_one (x : X) : Flat {x} := (flat_two x x).mono (singleton_subset_iff.2 (sub_co _ (by simp)))
theorem Flat.union (h : Flat A) (k : Flat B) (p : Perp A B) : Flat (A ∪ B) := ⟨(cone_convexHull _).1, (cone_convexHull _).2.1, (cone_convexHull _).2.2, fun _ a₀ _ b₀ _ c₀ => by
  obtain ⟨x, a, x', a', rfl⟩ := p.split a₀
  obtain ⟨y, b, y', b', rfl⟩ := p.split b₀
  obtain ⟨z, c, z', c', rfl⟩ := p.split c₀
  rw [(p.prod a b a' b').2.2, (p.prod c ((cone_convexHull _).box a b) c' ((cone_convexHull _).box a' b')).2.1, (p.prod c a c' a').2.1,
    (p.prod c b c' b').2.1, h.inner_box_add_of_flat a b c, k.inner_box_add_of_flat a' b' c']; ring⟩
theorem Flat.perp (h : Flat (A ∪ B)) (p : ∀ x ∈ A, ∀ y ∈ B, ip x y = 0) : Perp A B := by
  have k : ∀ A' B' : Set X, A' ⊆ co (A ∪ B) → B' ⊆ co (A ∪ B) → (∀ x ∈ A', ∀ y ∈ B', ip x y = 0) → ∀ y ∈ co B', ∀ x ∈ A', ip y x = 0 :=
    fun A' B' l l' p y m x a => coneInner_comm x y ▸ (co_le (K := {y | y ∈ co (A ∪ B) ∧ ip x y = 0})
      ((co_closed _).inter (isClosed_eq (continuous_coneInner.comp (.prodMk_right x)) continuous_const))
      ⟨⟨h.zero, by simp⟩, fun c y b => ⟨h.smul c y b.1, by rw [coneInner_smul_right, b.2, mul_zero]⟩,
        fun y b z c => ⟨h.box y b.1 z c.1, by rw [h.inner_box_add_of_flat b.1 c.1 (l a), b.2, c.2, add_zero]⟩⟩ (fun y b => ⟨l' b, p x a y b⟩) m).2
  have l := subset_union_left.trans (sub_co (A ∪ B))
  have l' := subset_union_right.trans (sub_co (A ∪ B))
  exact k _ _ (co_mono l') l (k _ _ l l' p)
theorem perp_empty : Perp ∅ B := fun x a y _ => by
  rw [co_le (K := {0}) isClosed_singleton ⟨rfl, by simp, by simp⟩ (empty_subset _) a, coneInner_zero_left]
theorem flat_empty : Flat (∅ : Set X) := (flat_one (0 : X)).mono (empty_subset _)
theorem orthant (s : ℕ → X) (n : ℕ) (h : ∀ i < n, Perp {s i} (s '' Ioo i n ∪ B)) : Perp (s '' Iio n) B ∧ Flat (s '' Iio n) := by
  have k : ∀ m ≤ n, Perp (s '' Ico m n) B ∧ Flat (s '' Ico m n) := fun m l => by
    induction l using Nat.decreasingInduction with
    | self => simpa using ⟨perp_empty, flat_empty⟩
    | of_succ m l ih =>
      have e : Ioo m n = Ico (m + 1) n := rfl
      rw [← Ioo_insert_left l, image_insert_eq, e]
      exact ⟨(h m l).ins ih.1, (flat_one _).union ih.2 ((h m l).mono le_rfl subset_union_left)⟩
  have e : Iio n = Ico 0 n := by ext; simp
  exact e ▸ k 0 n.zero_le
theorem perp_iUnion_and_flat_iUnion {ι : Type*} (s : ι → Set X) (h : ∀ i, Perp (s i) ((⋃ k ≠ i, s k) ∪ B)) :
    Perp (⋃ i, s i) B ∧ ((∀ i, Flat (s i)) → Flat (⋃ i, s i)) := by
  classical
  have k : ∀ t : Finset ι, Perp (⋃ i ∈ t, s i) B ∧ ((∀ i, Flat (s i)) → Flat (⋃ i ∈ t, s i)) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using ⟨perp_empty, fun _ => flat_empty⟩
    | insert a t m ih =>
      have l : (⋃ i ∈ t, s i) ⊆ ⋃ k ≠ a, s k := biUnion_subset_biUnion_left fun i b e => m (e ▸ b)
      rw [Finset.set_biUnion_insert]
      exact ⟨((h a).mono le_rfl (union_subset_union_left _ l)).union ih.1,
        fun f => (f a).union (ih.2 f) ((h a).mono le_rfl (l.trans subset_union_left))⟩
  have mo : ∀ {t t' : Finset ι}, t ⊆ t' → co (⋃ i ∈ t, s i) ⊆ co (⋃ i ∈ t', s i) := fun l =>
    co_mono ((biUnion_subset_biUnion_left l).trans (sub_co _))
  have cn : IsClosedUnderAddSmul {x | ∃ t : Finset ι, x ∈ co (⋃ i ∈ t, s i)} := ⟨⟨∅, (cone_convexHull _).zero⟩, fun c _ ⟨t, a⟩ => ⟨t, (cone_convexHull _).smul c a⟩,
    fun _ ⟨t, a⟩ _ ⟨t', b⟩ => ⟨t ∪ t', (cone_convexHull _).box (mo Finset.subset_union_left a) (mo Finset.subset_union_right b)⟩⟩
  have l : (⋃ i, s i) ⊆ {x | ∃ t : Finset ι, x ∈ co (⋃ i ∈ t, s i)} := iUnion_subset fun i x a => ⟨{i}, sub_co _ (by simpa using a)⟩
  refine ⟨.of_le cn (cone_convexHull B) l (sub_co B) (fun x a y b => let ⟨t, m⟩ := l a; ((k t).1 x m y (sub_co _ b)).ge)
    fun x ⟨t, m⟩ y b => ((k t).1 x m y b).le, fun f => .of ⟨cn.1, cn.2.1, cn.2.2, fun x ⟨t, a⟩ y ⟨t', b⟩ z ⟨t'', c⟩ => ?_⟩ l⟩
  exact ((k (t ∪ t' ∪ t'')).2 f).inner_box_add_of_flat (mo (by intro; simp +contextual) a) (mo (by intro; simp +contextual) b)
    (mo (by intro; simp +contextual) c)
theorem perp_range_and_flat_range {ι : Type*} (s : ι → X) (h : ∀ i, Perp {s i} (s '' {i}ᶜ ∪ B)) : Perp (range s) B ∧ Flat (range s) := by
  have := perp_iUnion_and_flat_iUnion (B := B) (fun i => {s i}) fun i => (h i).mono le_rfl (union_subset_union_left _
    (iUnion₂_subset fun k e => singleton_subset_iff.2 ⟨k, e, rfl⟩))
  rw [iUnion_singleton_eq_range] at this
  exact ⟨this.1, this.2 fun _ => flat_one _⟩
theorem Flat.nrm_sum {s : ℕ → X} {n : ℕ} (h : Flat A) (m : ∀ i < n, s i ∈ co A) :
    nrm (boxSum s n) ^ 2 = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, ip (s i) (s k) := by
  rw [← coneInner_self, flatCone_inner_boxSum h ((cone_convexHull A).boxSum m) m]
  exact Finset.sum_congr rfl fun i a => by rw [coneInner_comm, flatCone_inner_boxSum h (m i (Finset.mem_range.1 a)) m]
theorem Perp.sum {s s' : ℕ → X} {n : ℕ} (h : Perp A B) (m : ∀ i < n, s i ∈ co A ∧ s' i ∈ co B) :
    boxSum (fun i => s i ⊞₂ s' i) n = boxSum s n ⊞₂ boxSum s' n := by
  induction n with
  | zero => simp [boxSum]
  | succ n ih =>
    have m' := fun i (l : i < n) => m i (l.trans n.lt_succ_self)
    simp only [boxSum, ih m']
    exact (h.prod ((cone_convexHull A).boxSum fun i l => (m' i l).1) (m n n.lt_succ_self).1 ((cone_convexHull B).boxSum fun i l => (m' i l).2)
      (m n n.lt_succ_self).2).2.2
theorem boxSum_const (x : X) (n : ℕ) : boxSum (fun _ => x) n = (n : ℝ≥0) • x := by
  induction n with
  | zero => simp [boxSum]
  | succ n ih => rw [boxSum, ih, Nat.cast_succ, ← smul_box_smul, one_smul]
theorem Perp.cc (h : Perp {κ} B) (k : IsClosedConvex K) : IsClosedConvex {z | z ∈ co B ∧ κ ⊞₂ z ∈ K} := ⟨(co_closed B).inter (k.1.preimage (continuous_box.comp (.prodMk_right κ))), fun x a y b t ht => by
  refine ⟨(cone_convexHull B).geodesically_convex x a.1 y b.1 t ht, ?_⟩
  have m : κ ∈ co {κ} := sub_co _ rfl
  have := k.2 _ a.2 _ b.2 t ht
  rwa [geo_eq_box _ _ ht, smul_box, smul_box, (h.prod ((cone_convexHull _).smul _ m) ((cone_convexHull _).smul _ m) ((cone_convexHull _).smul _ a.1)
    ((cone_convexHull _).smul _ b.1)).2.2, smul_box_smul, ← Real.toNNReal_add (sub_nonneg.2 ht.2) ht.1, sub_add_cancel, Real.toNNReal_one,
    one_smul, ← geo_eq_box _ _ ht] at this⟩

end HadamardCones
