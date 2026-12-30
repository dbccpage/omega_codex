import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.TimesAtInfinity

namespace FormsAsCovers.Summit.Exact.Timed
open Grand Grand.Limit Grand.Entry FormsAsCovers.Tests.Flat FormsAsCovers.Tube Set Metric Filter Topology Real FormsAsCovers.Infinity FormsAsCovers.Infinity.Deep FormsAsCovers.Infinity.Patch
open FormsAsCovers.Near.Copy (IsPeriods)
open FormsAsCovers.Near (IsTube)
open Matrix hiding vec

variable {n k : ℕ}

def Starts (c : Chain n) (g : Label n) (a : ℝ) : Prop := ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t

theorem starts_of_eq {c : Chain n} {g t a} (s : Stays (seen c g)) (d : n * dist g std ≤ 8⁻¹) (ne : t ≠ 0) (e : T c 8⁻¹ (comb g (int t)) = a - age (seen c g) t) : Starts c g a := by
  obtain ⟨_, E, k⟩ := exists_expands s (by simp) le_rfl d
  rw [E.eq, when, ite_eq_right ne, (k t ne).1, sub_left_inj] at e
  exact fun t ne => e ▸ (k t ne).1

theorem sits_sharp {c : Chain n} {ε g A B E} (h : Sits c ε g A B E) (z : c.z = 0) : Stays (seen c g) ∧ E = duration (seen c g) := by
  obtain ⟨-, -, s⟩ | h := h
  exacts [⟨s, rfl⟩, absurd z h.1.z_pos.ne']

variable {P : Type} [Divisors P] {c : P → Chain n}

set_option maxHeartbeats 600000 in
theorem exists_sized (U : IsUnits c) {t l : Fin k → Fin n → ℤ} (ht : ∀ i, t i ≠ 0) (hl : ∀ i, l i ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ (Z : Set P) (g : P → Label n) (A B : P → _) (E : P → ℝ), (∀ p ∈ Z, Sits (c p) ε (g p) (A p) (B p) (E p)) →
      ∃ θ Y X C, Coords Z (fun p => (c p).z) E θ g (fun i p => A p (t i)) (fun i p => B p (l i)) Y X C ∧
        (∀ p ∈ Z, (c p).z = 0 → ∀ i, Y i p = T (c p) 8⁻¹ (comb (g p) (int (t i)))) ∧
        (∀ p ∈ Z, ∀ b, InPatch (c p) ε b → ∀ i, |(c p).z * log √b.q.trace - Y i p - A p (t i)| ≤ C * (c p).z) ∧
        ∃ K ≥ 0, ∀ p ∈ Z, ∀ b, InPatch (c p) ε b → ∀ i, letI τ := E p / 2 + (c p).z * log √b.q.trace
          |Y i p - entryOf τ (c p) b (t i)| ≤ K * |θ p| ∧ (B p (l i) ≤ 2 * E p → |X i p + exitOf τ (c p) b (l i)| ≤ K * |θ p|) := by
  obtain ⟨s, ne, short, mt, ml⟩ : ∃ s : Finset (Fin n → ℤ), (∀ t ∈ s, t ≠ 0) ∧ (∀ t ∈ Finset.Icc (-1) 1, t ≠ 0 → t ∈ s) ∧ (∀ i, t i ∈ s) ∧ ∀ i, l i ∈ s :=
    ⟨(.Icc (-1) 1 ∪ .image t .univ ∪ .image l .univ : Finset _).erase 0, fun _ => Finset.ne_of_mem_erase, by simp +contextual, by simpa, by simpa⟩
  obtain ⟨C, c₀, H⟩ := exists_timed s ne
  filter_upwards [H, eventually_deep (n := n) (8 * C + 1), convex_weight U, eventually_all.2 fun i => flat_entry U (t i), eventually_all.2 fun i => between_exit U (hl i)]
    with ε H deep weight entry exit Z g A B E sits
  choose! y b τ θ fits small M mid ey ex using fun p m => H (fun w => (U.fam_T w Z).1.continuous m) (sits p m)
  let D : Tubes c ε := ⟨Z, g, y, b, τ, θ, fun m => (sits _ m).dist_le, fits _⟩
  have z₀ p := (c p).z_nonneg
  have deep p m : 8 * (C * (c p).z) + (c p).z < E p ∧ 0 ≤ C * (c p).z ∧ 0 ≤ (c p).z := ⟨by linarith [deep (sits p m)], mul_nonneg c₀ (z₀ p), z₀ p⟩
  have age p (m : p ∈ Z) t (k : t ∈ Finset.Icc (-1) 1) (z : t ≠ 0) : E p ≤ 4 * (τ p - y p t) := by
    obtain ⟨a, b⟩ := (M p m).left (short t k z)
    linarith [abs_le.1 b, deep p m]
  have tiny p (m : p ∈ Z) : |θ p| ≤ C * (c p).z := le_of_mul_le_mul_right (a := E p) (by nlinarith [small p m, deep p m]) (by linarith [deep p m])
  choose Y cY C₁ p₁ eY using fun i => (entry i D).1
  choose X cX C₂ eX using fun i => exit i D Z subset_rfl (-1) (.inr rfl) (fun p => τ p + min (b p (l i) - τ p) (4 * E p)) 16 (by simp) fun p m =>
    ⟨by dsimp only [D]; linarith [min_le_left (b p (l i) - τ p) (4 * E p)], fun t k z => by
      dsimp only [D]
      grw [add_sub_cancel_left, abs_of_nonneg (le_min (sub_nonneg.2 ((fits p m).late _)) (by linarith [deep p m])), min_le_right, age p m t k z]; linarith⟩
  dsimp only [D] at eY eX
  obtain ⟨K, k₀, big⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => (eventually_ge_atTop (C₁ i)).and (eventually_ge_atTop (C₂ i)))).exists
  refine ⟨θ, Y, X, (1 + K) * C, ⟨fun i => ⟨cY i, cX i⟩, ⟨_, isCompact_closedBall std ε, fun p m => (sits p m).dist_le⟩,
    fun i => (entry i D).2.near (C₁ i) fun p m => by rw [neg_sub_neg]; exact eY i p m, fun i => ?_,
    fun {p} m => ⟨by linarith [deep p m], (small p m).trans (by gcongr; nlinarith)⟩, fun {p} m => ⟨τ p, fun i => ?_⟩, fun {S H u w} sub a b le L one => ?_⟩, fun p m z i => by
      obtain ⟨_, -, E, e⟩ := (fits p m).near (by simp) le_rfl
      have y := eY i p m
      simp only [show θ p = 0 by simpa [z] using tiny p m, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at e y
      rw [e, E.eq, y], fun p m b h i => by
      have y := eY i p m
      grw [(big i).1, tiny p m] at y
      have := abs_le.1 ((M p m).left (mt i)).2
      exact abs_le.2 ⟨by linarith [abs_le.1 y, mid p m b h], by linarith [abs_le.1 y, mid p m b h]⟩, K, k₀, fun p m ball h i => by
      rw [← mid p m _ h, ← ey p m _ h, ← ex p m _ h]
      refine ⟨by grw [eY i p m, (big i).1], fun le => ?_⟩
      obtain ⟨x, x'⟩ := eX i p m
      grw [(big i).2] at x x'
      rw [min_eq_left (not_lt.1 fun k => by
        have := (abs_le.1 ((M p m).right (ml i)).2).2
        rw [min_eq_right k.le] at this
        linarith [deep p m, min_le_left (E p / 2 + B p (l i)) (4 * E p)])] at x'
      exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have lt p (m : p ∈ {p ∈ Z | B p (l i) ≤ 2 * E p}) : b p (l i) - τ p ≤ 4 * E p := by
      by_contra! k
      have := (abs_le.1 ((M p m.1).right (ml i)).2).2
      rw [min_eq_right k.le] at this
      linarith [deep p m.1, m.2, min_le_left (E p / 2 + B p (l i)) (4 * E p)]
    refine (exit i D {p ∈ Z | B p (l i) ≤ 2 * E p} (fun _ m => m.1) 1 (.inl rfl) (b · (l i)) 16 (by simp) fun p m => ⟨le_rfl, fun t k z => ?_⟩).convexTo.near (C₂ i)
      fun p m => ?_ <;> dsimp only [D]
    · grw [abs_of_nonneg (sub_nonneg.2 ((fits p m.1).late _)), lt p m, age p m.1 t k z]; linarith
    · have := eX i p m.1
      rw [min_eq_left (lt p m)] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a, a'⟩ := (M p m).left (mt i)
    obtain ⟨e, e'⟩ := (M p m).right (ml i)
    have y := eY i p m
    obtain ⟨x, x'⟩ := eX i p m
    grw [(big i).1, tiny p m] at y
    grw [(big i).2, tiny p m] at x x'
    have nn := mul_nonneg k₀ (deep p m).2.1
    refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith [abs_le.1 a', abs_le.1 y], by linarith [abs_le.1 a', abs_le.1 y]⟩, ?_⟩
    have : |min (-X i p - τ p) (4 * E p) - min (b p (l i) - τ p) (4 * E p)| ≤ K * (C * (c p).z) := by
      generalize K * (C * (c p).z) = r at x x' nn
      clear * - x x' nn
      grind
    grw [abs_sub_le, this, e']; linarith
  obtain ⟨K, L⟩ := (L.locallyLipschitzOn (s := closedBall std ε)).exists_lipschitzOnWith_of_compact (isCompact_closedBall ..)
  simpa using weight D S sub H u w K (.of a) (.of b) L 1 one_pos (fun h _ => one h) 4 (by simp) fun p m i =>
    (le p m).trans (age p (sub m) _ (by simp [Pi.le_def, Pi.single_apply, apply_ite (-1 ≤ ·), apply_ite (· ≤ (1 : ℤ))]) (by simp))

theorem eventually_periods [NeZero k] {K : Complexify n k} {t l} (U : IsUnits c) (pair : IsPair K t l) {S : Tests.Space P} (hS : ∀ u, u ∈ S.Convex ↔ IsConvex u) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ κ > 0, ∀ W, ∀ D ∈ S.Div, ∀ e ∈ S.Div, ∀ m ∈ S.Div,
      0 ≤ D → 0 ≤ e → 0 ≤ m → D ≤ W ⊔ 0 → Tests.Below (e ⊓ m) (W ⊔ 0) → (∀ q, 0 < e q → OnTube K t l (c q) ε κ (max (e q) (W q)) (W q) (0 < m q)) →
      ∃ (g : P → Label n) (ξ η : P → ℝ) (a b : Fin k → P → ℝ) (C : ℝ), IsTube S (fun q => (c q).z) W D e m g ξ η a b ∧ IsPeriods c S t l e g ξ η ∧
        (∀ q, 0 < e q → (c q).z = 0 → Starts (c q) (g q) (ξ q)) ∧
        (∀ q, 0 < e q → ∃ A B E, Sits (c q) ε (g q) A B E ∧ (C * (c q).z < W q → |ξ q + η q + E| ≤ 2 * C * (c q).z)) ∧
        ∀ q b x, InPatch (c q) ε b → Represents K b.toBallForms x → |ξ q - (c q).z * log √b.q.trace| ≤ C * (c q).z := by
  obtain ⟨C₀, least⟩ := pair.exists_least
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge C₀ (log (2 * k))
  filter_upwards [exists_sized U (fun i => (pair.ne_zero i).1) fun i => (pair.ne_zero i).2, pair.eventually_twice, eventually_fine (n := n)]
    with ε coords twice fine κ hκ W D dD e de m dm D₀ e₀ m₀ le below on
  have key : ∀ q ∈ {q | 0 < e q ∨ ∃ b x, InPatch (c q) ε b ∧ Represents K b.toBallForms x}, ∃ g A B E, Sits (c q) ε g A B E ∧
      ((∃ i, A (t i) ≤ M * (c q).z) ∧ ∃ i, B (l i) ≤ M * (c q).z) ∧ (0 < e q →
      max (e q) (W q) ≤ E ∧ ∀ L j, 0 < m q → max (L + log 2) 1 / κ * (c q).z < W q → A (t j) + B (l j) < W q + L * (c q).z →
        ∃ i ≠ j, A (t i) + B (l i) ≤ A (t j) + B (l j) + M * (c q).z) := by
    intro q mem
    by_cases pos : 0 < e q
    swap
    · obtain ⟨_, _, h, r⟩ := mem.resolve_left pos
      have z := h.1.z_pos
      obtain ⟨a, b⟩ := least h.1 r (fine (dist_labelOf h))
      exact ⟨_, _, _, _, .blurred h, ⟨a.imp fun _ e => by nlinarith, b.imp fun _ e => by nlinarith⟩, (absurd · pos)⟩
    obtain ⟨z, d, st, l, a, b, tw⟩ | ⟨h, r, l, y⟩ := on q pos
    · exact ⟨_, _, _, _, .sharp z d st, ⟨a.imp fun _ e => by simp [e, z], b.imp fun _ e => by simp [e, z]⟩, fun _ => ⟨l, fun L j p _ => by simpa [z] using tw p j⟩⟩
    have z := h.1.z_pos
    obtain ⟨a, b⟩ := least h.1 r (fine (dist_labelOf h))
    refine ⟨_, _, _, _, .blurred h, ⟨a.imp fun _ e => by nlinarith, b.imp fun _ e => by nlinarith⟩, fun _ => ⟨l, fun L j p deep lt => ?_⟩⟩
    refine (twice h r _ (fun _ => rfl) j ?_).imp fun i ⟨ne, e⟩ => ⟨ne, by nlinarith⟩
    have := Patch.rho_pos h.1
    grw [y p (lt_of_le_of_lt (by grw [← le_max_right, one_div]) deep), mul_left_comm, ← exp_log two_pos, ← exp_add]
    gcongr
    rw [← lt_div_iff₀ z, div_lt_iff₀ hκ, max_lt_iff] at deep
    rw [← mul_add, ← lt_div_iff₀' z, add_div, mul_div_cancel_right₀ _ z.ne'] at lt
    linarith
  choose! g A B E sits basis spec using key
  obtain ⟨θ, Y, X, C, h, time, size, -⟩ := coords _ g A B E sits
  have finite {p} (x : 0 < e p ∧ (c p).z = 0) : θ p = 0 ∧ A p = age (seen (c p) (g p)) ∧ B p = age (seen (c p) (g p)).mirror ∧ E p = duration (seen (c p) (g p)) := by
    obtain ⟨pos, le⟩ := h.small (.inl x.1)
    refine ⟨abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left (by simpa [x.2] using le) pos), ?_⟩
    have s := sits p (.inl x.1)
    generalize g p = g, A p = A, B p = B, E p = E at s
    obtain _ | k := s
    exacts [⟨rfl, rfl, rfl⟩, absurd x.2 k.1.z_pos.ne']
  have same {p} (x : 0 < e p ∧ (c p).z = 0) i : Deep.top Y p - A p (t i) = Y i p ∧ (B p (l i) ≤ 2 * E p → Deep.top X p - B p (l i) = X i p) := by
    obtain ⟨a, -, b⟩ := (h.compare basis (p := p) (.inl x.1) (by simpa [x.2] using (h.small (.inl x.1)).1)).2 i
    simp only [x.2, mul_zero, abs_nonpos_iff] at a b
    exact ⟨by linarith, fun l => by linarith [b l]⟩
  have flat {Z T : Set P} {u v : P → ℝ} (cv : IsConvex v) (h : ConvexTo Z θ (-v ·)) (e : ∀ p ∈ T, p ∈ Z ∧ θ p = 0 ∧ u p = v p) : S.FlatOn T u :=
    let ⟨w, cw, _, _, l⟩ := h
    ⟨⟨v, (hS _).2 cv, fun p m => (e p m).2.2⟩, w, (hS _).2 cw, fun p m => (eq_neg_of_add_eq_zero_left (by simpa [e p m] using l p (e p m).1)).symm⟩
  refine ⟨g, Deep.top Y, Deep.top X, _, _, M + 3 * C, h.isTube (φ := id) basis (fun p => (c p).z_nonneg) (by simp [hS]) dD de dm D₀ e₀ m₀ le below
    (fun q p => ⟨.inl p, max_le_iff.1 (spec _ (.inl p) p).1⟩) _ fun q j p => (spec _ (.inl p) p).2 _ j,
    ⟨fun i => flat (h.convex i).1 (h.left i) fun p x => ⟨.inl x.1, (finite x).1, (finite x).2.1 ▸ (same x i).1⟩,
      fun i => flat (h.convex i).2 (h.right i) fun p ⟨x, l⟩ => ?_⟩, fun p x z => ?_,
    fun q p => ⟨_, _, _, sits _ (.inl p), fun deep => (h.compare basis (p := q) (.inl p) (deep.trans_le (max_le_iff.1 (spec _ (.inl p) p).1).2)).1.trans_eq (by ring)⟩,
    fun q b x patch r => ?_⟩
  · obtain ⟨z, -, a, b⟩ := finite x
    rw [← a, ← b] at l
    exact ⟨⟨.inl x.1, l⟩, z, a ▸ (same x i).2 l⟩
  · refine starts_of_eq (sits_sharp (sits p (.inl x)) z).1 (fine (sits p (.inl x)).dist_le) (pair.ne_zero 0).1 ?_
    rw [← time p (.inl x) z, ← (same ⟨x, z⟩ 0).1, (finite ⟨x, z⟩).2.1]
  obtain ⟨⟨i, low⟩, -⟩ := basis q (.inr ⟨b, x, patch, r⟩)
  obtain ⟨up, j, eq⟩ := top_spec Y q
  obtain ⟨_, near⟩ := h.near (p := q) (.inr ⟨b, x, patch, r⟩)
  replace size i := abs_le.1 (size q (.inr ⟨b, x, patch, r⟩) b patch i)
  exact abs_le.2 ⟨by linarith [size i, up i], by linarith [size j, (near j).1, (near i).1]⟩

end FormsAsCovers.Summit.Exact.Timed
