import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.TubeCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.UnitWithErrors
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.PatchNorm

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat Set Metric Filter Topology

variable {n k : ℕ} {P Q : Type} [Divisors P] {c : P → Chain n}

structure Coords (Z : Set P) (z E θ : P → ℝ) (g : P → Label n) (A B Y X : Fin k → P → ℝ) (C : ℝ) : Prop where
  convex (i) : IsConvex (Y i) ∧ IsConvex (X i)
  compact : ∃ K, IsCompact K ∧ ∀ p ∈ Z, g p ∈ K
  left (i) : ConvexTo Z θ (-Y i ·)
  right (i) : ConvexTo {p ∈ Z | B i p ≤ 2 * E p} θ (-X i ·)
  small {p} : p ∈ Z → 0 < E p ∧ |θ p| * E p ≤ C * z p ^ 2
  near {p} : p ∈ Z → ∃ τ, ∀ i, -(C * z p) ≤ A i p ∧ -(C * z p) ≤ B i p ∧ |τ - Y i p - (E p / 2 + A i p)| ≤ C * z p ∧
    |min (-X i p - τ) (4 * E p) - min (E p / 2 + B i p) (4 * E p)| ≤ C * z p
  weighs {S : Set P} {H u : P → ℝ} {w : Label n → ℝ} : S ⊆ Z → (IsConvex fun p => H p + u p) → (IsConvex fun p => H p - u p) → (∀ p ∈ S, |u p| ≤ E p) → LocallyLipschitz w →
    (∀ h, |w h| ≤ 1) → ConvexTo S θ fun p => H p + w (g p) * u p

theorem exists_coords (U : IsUnits c) {t l : Fin k → Fin n → ℤ} (ht : ∀ i, t i ≠ 0) (hl : ∀ i, l i ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ (Z : Set P) (g : P → Label n) (A B : P → _) (E : P → ℝ), (∀ p ∈ Z, Sits (c p) ε (g p) (A p) (B p) (E p)) →
      ∃ θ Y X C, Coords Z (fun p => (c p).z) E θ g (fun i p => A p (t i)) (fun i p => B p (l i)) Y X C := by
  obtain ⟨s, ne, short, mt, ml⟩ : ∃ s : Finset (Fin n → ℤ), (∀ t ∈ s, t ≠ 0) ∧ (∀ t ∈ Finset.Icc (-1) 1, t ≠ 0 → t ∈ s) ∧ (∀ i, t i ∈ s) ∧ ∀ i, l i ∈ s :=
    ⟨(.Icc (-1) 1 ∪ .image t .univ ∪ .image l .univ : Finset _).erase 0, fun _ => Finset.ne_of_mem_erase, by simp +contextual, by simpa, by simpa⟩
  obtain ⟨C, c₀, H⟩ := exists_matches s ne
  filter_upwards [H, eventually_deep (n := n) (8 * C + 1), convex_weight U, eventually_all.2 fun i => flat_entry U (t i), eventually_all.2 fun i => between_exit U (hl i)]
    with ε H deep weight entry exit Z g A B E sits
  choose! y b τ θ fits small M using fun p m => H (fun w => (U.fam_T w Z).1.continuous m) (sits p m)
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
  refine ⟨θ, Y, X, (1 + K) * C, fun i => ⟨cY i, cX i⟩, ⟨_, isCompact_closedBall std ε, fun p m => (sits p m).dist_le⟩,
    fun i => (entry i D).2.near (C₁ i) fun p m => by rw [neg_sub_neg]; exact eY i p m, fun i => ?_,
    fun {p} m => ⟨by linarith [deep p m], (small p m).trans (by gcongr; nlinarith)⟩, fun {p} m => ⟨τ p, fun i => ?_⟩, fun {S H u w} sub a b le L one => ?_⟩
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

variable [NeZero k] {Z : Set P} {z E θ : P → ℝ} {g : P → Label n} {A B Y X : Fin k → P → ℝ} {C K : ℝ}

noncomputable def top (Y : Fin k → P → ℝ) (p : P) : ℝ := Finset.univ.sup' Finset.univ_nonempty (Y · p)

omit [Divisors P] in
theorem top_spec (Y : Fin k → P → ℝ) (p) : (∀ i, Y i p ≤ top Y p) ∧ ∃ i, top Y p = Y i p :=
  ⟨fun i => Finset.le_sup' (Y · p) (Finset.mem_univ i), (Finset.exists_mem_eq_sup' _ _).imp fun _ => And.right⟩

namespace Coords

variable (h : Coords Z z E θ g A B Y X C) (basis : ∀ p ∈ Z, (∃ i, A i p ≤ K * z p) ∧ ∃ i, B i p ≤ K * z p)
include h basis

theorem compare {p} (m : p ∈ Z) (deep : (K + 3 * C) * z p < E p) : |top Y p + top X p + E p| ≤ (2 * K + 6 * C) * z p ∧ ∀ i,
    |top Y p - Y i p - A i p| ≤ (K + 4 * C) * z p ∧ (top X p - X i p ≤ E p → B i p ≤ 2 * E p) ∧ (B i p ≤ 2 * E p → |top X p - X i p - B i p| ≤ (K + 4 * C) * z p) := by
  obtain ⟨τ, e⟩ := h.near m
  obtain ⟨⟨a, la⟩, b, lb⟩ := basis p m
  obtain ⟨ly, y, ey⟩ := top_spec Y p
  obtain ⟨lx, x, ex⟩ := top_spec X p
  have c₀ := (abs_nonneg _).trans (e a).2.2.1
  have k₀ := (e a).1.trans la
  have fy i := abs_le.1 (e i).2.2.1
  have fx i (l : -X i p - τ < 4 * E p - C * z p ∨ E p / 2 + B i p < 4 * E p - C * z p) : |-X i p - τ - (E p / 2 + B i p)| ≤ C * z p := by
    have := (e i).2.2.2
    generalize C * z p = r at this l c₀
    clear * - this l c₀
    grind
  have fb := abs_le.1 (fx b (.inr (by linarith)))
  have fx' := abs_le.1 (fx x (.inl (by linarith [lx b])))
  have := lx b
  have := ly a
  have := (e y).1
  have := (e x).2.1
  refine ⟨abs_le.2 ⟨by linarith [fy a], by linarith [fy y]⟩, fun i => ⟨abs_le.2 ⟨by linarith [fy a, fy i], by linarith [fy y, fy i]⟩, fun l => ?_, fun l => ?_⟩⟩
  · linarith [abs_le.1 (fx i (.inl (by linarith)))]
  · have := abs_le.1 (fx i (.inr (by linarith)))
    exact abs_le.2 ⟨by linarith, by linarith⟩

open FormsAsCovers.Near in
theorem isTube (z₀ : 0 ≤ z) {S : Tests.Space Q} {φ : Q → P} (hS : ∀ u, u ∈ S.Convex ↔ ∃ v, IsConvex v ∧ u = v ∘ φ) {W D e m : Q → ℝ}
    (dD : D ∈ S.Div) (de : e ∈ S.Div) (dm : m ∈ S.Div) (D₀ : 0 ≤ D) (e₀ : 0 ≤ e) (m₀ : 0 ≤ m) (le : D ≤ W ⊔ 0) (below : Tests.Below (e ⊓ m) (W ⊔ 0))
    (on : ∀ q, 0 < e q → φ q ∈ Z ∧ e q ≤ E (φ q) ∧ W q ≤ E (φ q))
    (L : ℝ) (twice : ∀ q j, 0 < e q → 0 < m q → L * z (φ q) < W q →
      A j (φ q) + B j (φ q) < W q + (2 * K + 8 * C) * z (φ q) → ∃ i ≠ j, A i (φ q) + B i (φ q) ≤ A j (φ q) + B j (φ q) + K * z (φ q)) :
    IsTube S (z ∘ φ) W D e m (g ∘ φ) (top Y ∘ φ) (top X ∘ φ) (fun i => top Y ∘ φ - Y i ∘ φ) fun i => top X ∘ φ - X i ∘ φ := by
  have mem {v} (c : IsConvex v) : v ∘ φ ∈ S.Convex := (hS _).2 ⟨v, c, rfl⟩
  have near {Z' u} {T : Set Q} (c : ConvexTo Z' θ u) (sub : ∀ q ∈ T, 0 < e q ∧ ((K + 3 * C) * z (φ q) < W q → φ q ∈ Z')) : NearConvex S (z ∘ φ) W T (u ∘ φ) := by
    obtain ⟨v, c, C', c₀, l⟩ := c
    refine ⟨_, mem c, fun δ pos => ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (K + 3 * C), tendsto_natCast_atTop_atTop.eventually_ge_atTop (C' * C / δ)] with N a b q t (d : N * z (φ q) < _)
    obtain ⟨m, -, w⟩ := on q (sub q t).1
    have z₀ : 0 ≤ z (φ q) := z₀ _
    refine (l _ ((sub q t).2 (by grw [a]; exact d))).trans (le_of_mul_le_mul_right ?_ (h.small m).1)
    rw [div_le_iff₀ pos] at b
    change _ ≤ δ * z (φ q) * _
    grw [mul_assoc, (h.small m).2, ← w, ← d, ← mul_assoc, b]; linarith
  have frame {Y : Fin k → P → ℝ} (c : ∀ i, IsConvex (Y i))
      (f : ∀ i, NearConvex S (z ∘ φ) W {q | 0 < (e ⊓ m) q ∧ top Y (φ q) - Y i (φ q) < W q} ((-Y i ·) ∘ φ)) :
      IsNearFrame S (z ∘ φ) W (e ⊓ m) (top Y ∘ φ) fun i => top Y ∘ φ - Y i ∘ φ := by
    have d : top Y ∘ φ ∈ S.Div := Tests.Space.mem_div (mem (IsConvex.sup' Finset.univ_nonempty fun i _ => c i))
    have zero {T} {u : Q → ℝ} {δ : ℝ} (p : 0 ≤ δ) (e : ∀ q, u q = 0) : Near.Within (z ∘ φ) W T δ u :=
      .of_forall fun _ q _ _ => by rw [e, abs_zero]; exact mul_nonneg p (z₀ _)
    exact ⟨d, fun i => sub_mem d (Tests.Space.mem_div (mem (c i))), fun i q => sub_nonneg.2 ((top_spec Y _).1 i), fun q _ => (top_spec Y _).2.imp fun _ => sub_eq_zero.2,
      fun i => ⟨_, 0, zero le_rfl (by simp), f i, _, mem (c i), fun _ p => zero p.le (by simp)⟩⟩
  have weighs {u} (d : u ∈ S.Div) (l : ∀ q, |u q| ≤ e q) : NearWeighs S (z ∘ φ) W e (g ∘ φ) u := by
    obtain ⟨_, a, b⟩ := Tests.mem_span_cone.1 d
    obtain ⟨v, cv, rfl⟩ := (hS _).1 a
    obtain ⟨v', cv', e'⟩ := (hS _).1 b
    obtain rfl := eq_sub_of_add_eq' e'
    exact ⟨_, Tests.Space.mem_div (mem (cv.add cv')), fun w one => near (h.weighs (S := φ '' {q | 0 < e q}) (H := fun p => v p + v' p) (u := fun p => v' p - v p)
      (image_subset_iff.2 fun q k => (on q k).1) ((cv'.add cv').congr fun _ => by ring) ((cv.add cv).congr fun _ => by ring)
      (forall_mem_image.2 fun q k => (l q).trans (on q k).2.1) w.2 one) fun q k => ⟨k, fun _ => mem_image_of_mem _ k⟩⟩
  refine ⟨⟨dD, de⟩, D₀, le, ⟨Tests.Space.inf_div de dm, le_inf e₀ m₀, below, frame (fun i => (h.convex i).1) fun i => near (h.left i) fun q t => ?_,
    frame (fun i => (h.convex i).2) fun i => near (h.right i) fun q t => ?_, |L| + 7 * K + 20 * C, fun q j pos d l => ?_⟩, ?_, weighs de fun q => (abs_of_nonneg (e₀ q)).le,
    weighs (Tests.Space.inf_div dD de) fun q => (abs_of_nonneg (le_inf D₀ e₀ q)).trans_le inf_le_right⟩
  · have p := (lt_min_iff.1 t.1).1
    exact ⟨p, fun _ => (on q p).1⟩
  · have p := (lt_min_iff.1 t.1).1
    obtain ⟨m, -, w⟩ := on q p
    exact ⟨p, fun d => ⟨m, ((h.compare basis m (d.trans_le w)).2 i).2.1 (t.2.le.trans w)⟩⟩
  · obtain ⟨p, p'⟩ := lt_min_iff.1 pos
    obtain ⟨m, -, w⟩ := on q p
    simp only [Function.comp_apply, Pi.sub_apply] at d l ⊢
    obtain ⟨τ, e⟩ := h.near m
    have c₀ := (abs_nonneg _).trans (e j).2.2.1
    have k₀ := (basis _ m).1.elim fun i l => (e i).1.trans l
    have l₀ : 0 ≤ |L| * z (φ q) := mul_nonneg (abs_nonneg _) (z₀ _)
    have l₁ := mul_le_mul_of_nonneg_right (le_abs_self L) (z₀ (φ q))
    have f := (h.compare basis m (by linarith)).2
    have a := abs_le.1 (f j).1
    have b := abs_le.1 ((f j).2.2 ((f j).2.1 (by linarith [(top_spec Y (φ q)).1 j])))
    refine (twice q j p p' (by linarith) (by linarith)).imp fun i ⟨ne, k⟩ => ⟨ne, ?_⟩
    linarith [abs_le.1 (f i).1, abs_le.1 ((f i).2.2 (by linarith [(e i).1]))]
  · exact h.compact.imp fun _ k => ⟨k.1, fun q p => k.2 _ (on q p).1⟩

end Coords

end FormsAsCovers.Infinity.Deep
