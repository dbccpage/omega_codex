import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.HeightSeries

noncomputable section
namespace FormsAsCovers.Summit.Exact.Pure
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {n m q : ℕ} {z V W : P → ℝ} {σ σ' : Y → P × ℝ} {C : Y → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ}
  {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' H u : Up P → ℝ} {π : Patches (Up P)}

theorem push_dom (s : Pulls σ') {c : ℝ} (pc : 0 ≤ c) (h : (whole _).Dominates (c • H) u) (same : u ∘ Inert.of ∘ σ' = u ∘ Inert.of ∘ σ) :
    ∀ᶠ T in (whole Y).rich, ∀ {R} (one : 1 ≤ R) {R₀ : ℝ}, R₀ • T.H - H ∘ Inert.of ∘ σ' ∈ T.Nef → (Weighted.push ⟨T, R, one⟩ σ).sheaves.Dom (c * (R₀ / R)) u := by
  filter_upwards [eventually_nef (Y := whole Y) (Pulls.of.comp s h.1), eventually_nef (Y := whole Y) (Pulls.of.comp s h.2)] with T a b R one R₀ nef
  refine Push.dom.2 ?_
  rw [Slope.map_eq (div_of_dominates h), ← same, show c * (R₀ / R) = R⁻¹ * (c * R₀) by ring]
  refine Objects.Dom.smul ⟨?_, ?_⟩ (abs_of_pos (by positivity)).le
  · convert add_mem a (T.Nef.smul_mem pc nef) using 1; ext; dsimp; ring
  · convert add_mem b (T.Nef.smul_mem pc nef) using 1; ext; dsimp; ring

variable (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (s : Pulls σ) (ν : Series n m F.z (W ∘ down) (point (V ∘ down) coord) π (origin ∘ down))
include h

include s in
theorem op_point (dC : C ∈ (whole Y).Div) (on : ∀ y, 0 < C y → (σ y).2 < V (σ y).1) : ∀ᶠ T in (whole Y).rich, ∀ {R} (one : 1 ≤ R) {θ a r c χ M}, letI S := (Weighted.push ⟨T, R, one⟩ σ).sheaves
    Norms S θ a → 0 < r → T.Dom r (Line.pt ∘ σ) → T.IsTest (fun _ => True) 1 χ → T.IsTest (T.LiesOn C) c χ → T.LiesOn C M →
      |S.op (X (point (V ∘ down) coord) * θ) χ M| ≤ R⁻¹ * (r * (T.price 1 * (a * c)) * T.mass M) := by
  filter_upwards [eventually_div (s.div h.div), (Times.of (Θ := 1) (s.div h.div)).op_eq (.of (s.div (Space.mem_div ((whole (P × ℝ)).sup_mem (IsConvex.of_unit True.unit_snd) (zero_mem _))))) dC
    fun y p => congrArg (max · 0) (min_eq_left (on y p).le)] with T mem eq R one θ a r c χ M norm pr dom test near lies
  have q := thick_liesOn (T := T) C
  have all := Push.isTest.1 (norm thick_top (Push.isTest.2 test))
  simp only [mul_one] at eq
  rw [op_mul, Push.op_eq (ζ := X _), MvPolynomial.rename_X, Slope.map_eq (Setup.tame_div h.sound.tame)]
  refine (congrArg abs ((T.thick_top.op_X_smul all trivial mem _).trans (congrArg _ (eq all lies)))).trans_le ?_
  rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left ((isTest_of_dom q (Push.isTest.1 (norm (Q := T.LiesOn C) ⟨q.1, fun _ => q.2 _, q.3, q.4⟩ (Push.isTest.2 near))) pr dom).le lies) (by positivity)

include s in
theorem gather (G : Grid F.z (W ∘ down)) (concavity : IsConvex (-C)) : ∀ᶠ T in (whole Y).rich, ∀ k L : ℕ, k ≤ L → ∀ {R} (one : 1 ≤ R) {θ χ a}, letI S := (Weighted.push ⟨T, R, one⟩ σ).sheaves
    Fit κ T → S.Dom 1 F.z → T.IsTest (fun _ => True) 1 χ → 0 ≤ a → (∀ M, T.LiesOn C M → S.LiesOn F.z M → |S.op θ χ M| ≤ a * T.mass M) →
      (∀ᶠ δ in 𝓝[>] 0, ∀ j M, T.LiesOn C M → S.LiesOn (G.F ⟨k, j⟩ ⊓ (W ∘ down - (L : ℝ) • F.z)) M → |S.op θ χ M| ≤ a * (T.mass M + Near.slope S δ M F.z)) →
      ∀ M, T.LiesOn C M → S.LiesOn (W ∘ down - (L : ℝ) • F.z) M → |S.op θ χ M| ≤ (2 ^ κ.C) ^ 2 * (κ.K * a) * T.mass M :=
    eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun L => eventually_imp_distrib_left.2 fun le => by
  have up := Pulls.of.comp s; have := κ.one_le
  obtain ⟨u, cu, -, eu⟩ := F.unit
  have deep : IsConvex (-(W ∘ down - (L : ℝ) • F.z)) := (IsConvex.add h.sound.band.concave (IsConvex.const_mul (show IsConvex F.z from eu ▸ IsConvex.max cu .zero) L.cast_nonneg)).congr fun _ => by dsimp; ring
  filter_upwards [Space.eventually_inf (div_of_concave concavity) (up.div (h.sound.band.deep L)),
    eventually_local (Y := whole Y) (show IsConvex (-(C ⊓ (W ∘ down - (L : ℝ) • F.z) ∘ Inert.of ∘ σ)) from (concavity.max (up deep)).congr fun _ => max_neg_neg ..) _ (fun j => up.div (G.div ⟨k, j⟩)) le_rfl fun y p =>
      (G.cover k (.of (σ y)) ((lt_min_iff.1 p).2.trans_le (sub_le_self _ (mul_nonneg L.cast_nonneg (F.nonneg _))))).imp fun j x =>
        min_le_of_right_le (((sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (F.nonneg _)) _).trans x).trans (one_mul _).ge)]
    with T both cut R one θ χ a fit dom test pa top slopes M on lies
  rw [Objects.cost, mul_one, fit.rules.const] at cut
  obtain ⟨N, slopes, pN⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually slopes).and (eventually_gt_atTop 0)).exists
  have add := thick_top.additive_op ((Push.isTest (π := Weighted.push ⟨T, R, one⟩ σ)).2 test).1 θ
  have same {u M} (d : u ∈ (whole (Up P)).Div) : (Weighted.push ⟨T, R, one⟩ σ).sheaves.LiesOn u M ↔ T.LiesOn (u ∘ Inert.of ∘ σ) M := by
    rw [Push.liesOn, Slope.map_eq d, Near.Copy.liesOn_smul (by positivity)]
  rw [same (h.sound.band.deep L)] at lies
  refine cut _ _ (by positivity) add (fun j M ⟨E, pos, d, kills, sub⟩ => ?_) M (both M on lies)
  have firm {M'} (i : Inherits T M M') : KilledByDominatedDivisor T _ _ M' := ⟨E, pos, d, i pos (d.mono (by norm_num)) kills, sub⟩
  have inside {M'} (i : Inherits T M M') : T.LiesOn C M' := ((firm i).mono (inf_le_right.trans inf_le_left)).liesOn
  refine fit.rules.even (by rw [Slope.map_eq F.dom.div]; exact smul_nonneg (by positivity) fun _ => F.nonneg _) (Push.dom.1 dom) pN pa add
    (fun M i z => top M (inside i) (Push.liesOn ▸ z)) fun M i =>
      (slopes j M (inside i) ((same (Space.inf_div (G.div _) (h.sound.band.deep L))).2 ((firm i).mono (inf_le_inf_left _ inf_le_right)).liesOn)).trans_eq ?_
  rw [Near.slope, ← map_smul, Function.comp, abs_inv, Nat.abs_cast, div_inv_eq_mul, mul_comm _ (N : ℝ)]

set_option maxHeartbeats 800000 in
theorem exists_deep : ∃ B ≥ 0, ∀ {Y : Type} [Divisors Y] {σ : Y → P × ℝ}, Pulls σ → ∀ {C}, IsConvex (-C) → (∀ y, 0 < C y → (σ y).2 < V (σ y).1 ∧ C y ≤ W (σ y).1) → ∀ᶠ T in (whole Y).rich,
    Fit κ T → ∀ {R} (one : 1 ≤ R) {R₀ r : ℝ}, R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef → R • T.H - ν.H ∘ Inert.of ∘ σ ∈ T.Nef → 1 ≤ R₀ →
      R₀ • T.H - (fun y => F.H (.of ((σ y).1, 0))) ∈ T.Nef → R₀ • T.H - (fun y => ν.H (.of ((σ y).1, 0))) ∈ T.Nef → 0 < r → T.Dom r (Line.pt ∘ σ) → ∀ η > 0, ∀ᶠ j in atTop, ∀ {c χ a},
        letI S := (Weighted.push ⟨T, R, one⟩ σ).sheaves; letI θ := (ζ.pull down).poly (point (V ∘ down) coord) j - X F.z * ν.upto j
        T.IsTest (fun _ => True) 1 χ → T.IsTest (T.LiesOn C) c χ → 0 ≤ a → (∀ M, T.LiesOn C M → S.LiesOn F.z M → |S.op θ χ M| ≤ a * T.mass M) → ∀ {M}, T.LiesOn C M →
          |S.op θ χ M| ≤ (2 ^ κ.C) ^ 2 * ((2 ^ κ.C * κ.K) ^ 2 * (a + B * (R₀ ^ (m + 1) * r * c / R ^ (m + 1 + 1)) + 3 * η)) * T.mass M := by
  have := κ.one_le; have := local_to_sheaf_const_pos F
  obtain ⟨⟨B, pB, norms⟩, ⟨S₁, p₁, total₁⟩, S₂, p₂, total₂⟩ := And.intro ν.exists_norms (And.intro (h.sound.exists_sum q) (h.sound.exists_sum (ν.q * m)))
  choose sets count div follows using fun i => (ν.wide i).exists_follows F.nonneg
  obtain ⟨G, narrow⟩ := exists_narrows F.dom.div F.nonneg (div_of_concave h.sound.band.concave) (Set.countable_iUnion fun i => (count i).insert (π.e i))
    (Set.iUnion_subset fun i => Set.insert_subset (h.good i).valid.3.1 (div i))
  choose o c one slights using fun i => exists_slight (κ := κ) (h.good i) (follows i G fun _ m => narrow _ (Set.mem_iUnion_of_mem i (.inr m))) (narrow _ (Set.mem_iUnion_of_mem i (.inl rfl)))
    (ν.sub i) (ν.height i) (ν.weight i) (ν.mild i) (Setup.tame_div h.sound.tame) le_sup_right h.frames.half (ν.weight i ▸ (Slope.first_div h 0 i).1) fun d => div_of_dominates (ν.first i d)
  choose J rest using fun k : ℕ => ((h.sound.summable (ν.q * (m + 1))).mul_right (fee F * B * fee F ^ (m + 1))).vanishing (Iic_mem_nhds (Nat.one_div_pos_of_nat (n := k)))
  choose I tail sub using fun k : ℕ => ((h.tail _ (Nat.one_div_pos_of_nat (n := k))).and (tendsto_finset_range.eventually_ge_atTop (J k))).exists
  refine ⟨fee F * (S₁ + S₂ * (B * fee F ^ (m + 1))), by positivity, fun {Y} _ σ s C concavity on => ?_⟩
  have : CountableInterFilter F.theories := inferInstanceAs (CountableInterFilter (_ ⊓ _))
  have s₀ := (Pulls.fst.comp s).line (zero_mem _)
  have pos (i : ℕ) : (0 : ℝ) < (i + 2) ^ ν.q := by positivity
  filter_upwards [fitted_iff.1 ((h.frames.unit s ((price_eventually_theory_constants_eq F).and ((eventually_countable_forall.2 tail).and (F.rich (eventually_countable_forall.2 slights))))).and
    (eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun k : ℕ =>
      h.frames.late h.sound s ((h.good i).edge.infinity 0 _ (Nat.one_div_pos_of_nat (n := k))))), h.cut s concavity fun y p => (on y p).2, gather h s G concavity,
    h.main s s₀ rfl (div_of_concave concavity) fun y p => (on y p).1, op_point h s (div_of_concave concavity) fun y p => (on y p).1,
    (push_dom s zero_le_one ν.fibre rfl).and (push_dom (σ := σ) s₀ zero_le_one ν.fibre (by rw [h.frames.fibre]; rfl)), eventually_countable_forall.2 fun i =>
      (eventually_all.2 fun d => push_dom s (pos i).le (ν.first i d) rfl).and <| eventually_all.2 fun b =>
        (push_dom s (pos i).le (ν.slot i b) rfl).and (push_dom (σ := σ) s₀ (pos i).le (ν.slot i b) (congrArg (· ∘ Inert.of ∘ σ) (ν.free i b)))]
    with T all cut gather main point fibre dom fit R big R₀ r n₁ n₂ large n₃ n₄ pr pt η pη
  obtain ⟨⟨⟨⟨price, -⟩, tail, slights⟩, long⟩, edge⟩ := all fit R big n₁
  have pR := one_pos.trans_le big
  have norm {c R₁ : ℝ} {u} (p : 0 < c) (p₁ : 0 < R₁) (d : (Weighted.push ⟨T, R, big⟩ σ).sheaves.Dom (c * (R₁ / R)) u) := price ▸ norms_X (by positivity) d
  obtain ⟨k, small⟩ := exists_nat_one_div_lt pη
  have slight := sum_mem (t := range (I k)) fun i _ => Submodule.smul_mem _ (π.c i) <| slights i ⟨Push.fit_directImage _ fit, long.fibre, fun η p =>
    let ⟨k, small⟩ := exists_nat_one_div_lt p; (edge i k long).exists.imp fun _ h => h.mono (by simpa using small.le)⟩
  obtain ⟨K, pieces⟩ := (eventually_comap.1 (eventually_curry_iff.1 (slight η pη))).exists
  filter_upwards [tail k 1 long, eventually_ge_atTop (I k), (tendsto_atTop_mono h.late tendsto_id).eventually
    ((eventually_ge_atTop K).and (eventually_all.2 fun j => eventually_curry_iff.1 (pieces ⟨K, j⟩ rfl)))] with j tail late ⟨le, pieces⟩ c₀ χ a test near pa top M lies
  have := near.nonneg
  obtain ⟨b, pb, eb⟩ : ∃ b ≥ 0, R₀ ^ (m + 1) * r * c₀ / R ^ (m + 1 + 1) = b := ⟨_, by positivity, rfl⟩
  obtain ⟨A, pA, eA⟩ : ∃ A ≥ 0, fee F * (S₁ + S₂ * (B * fee F ^ (m + 1))) * b = A := ⟨_, by positivity, rfl⟩
  rw [eb, eA]
  replace top M x y := (top M x y).trans (mul_le_mul_of_nonneg_right (show a ≤ a + A + 3 * η by linarith) (T.mass_nonneg M))
  refine cut (l j) big fit (by positivity) test (fun M x y => (top M x y).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) κ.one_le) (T.mass_nonneg M)))
    (fun M x y => (gather K _ le big fit long.fibre test (by positivity) top ((eventually_all.2 pieces).mono fun δ pieces x M on deep => ?_) M x y).trans
      (by have := T.mass_nonneg M; rw [mul_pow, ← mul_assoc]; gcongr; exact le_self_pow₀ κ.one_le two_ne_zero)) lies
  have := T.mass_nonneg M
  have far := (((norm one_pos pR (fibre.1 big n₂)).mul (norms_sum (s := Ico (I k) j) fun i _ =>
    ((norms (by positivity) fun b => norm (pos i) pR (((dom i).2 b).1 big n₂)).2 fun d => norm (pos i) pR ((dom i).1 d big n₂)).smul (π.c i))).mono (b := η) (by
      refine le_trans (le_of_eq ?_) ((rest k (Ico (I k) j) (disjoint_left.2 fun i a b => (mem_Ico.1 a).1.not_gt (mem_range.1 (sub k b)))).trans small.le)
      rw [mul_sum, div_self pR.ne']; exact sum_congr rfl fun _ _ => by rw [pow_mul]; ring) thick_top (Push.isTest.2 test)).le (M := M) trivial
  have core := (abs_op_sum (T := (Weighted.push ⟨T, R, big⟩ σ).sheaves) (I := I k) (c := π.c) (χ := χ) (M := M)
    (θ := fun i => c i ⟨K, x⟩ • (X (Exact.point (V ∘ down) coord) * (π.Θ i - X F.z * ∑ d, ν.φ d (o i ⟨K, x⟩) • rename (ν.ξ i) (ν.Q d))))
    (a := fun i => ((i + 2) ^ q + (i + 2) ^ (ν.q * m) * (B * fee F ^ (m + 1))) * (fee F * b * T.mass M)) fun i _ ne => by
      have p₀ := one_pos.trans_le large
      have := point big ((norm one_pos p₀ (fibre.2 big n₄)).mul ((norms (by positivity) fun b => norm (pos i) p₀ (((dom i).2 b).2 big n₄)).1 (o i ⟨K, x⟩))) pr pt test near on
      grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, one, one_mul, mul_sub, map_sub]
      refine (norm_sub_le_of_le (E := ℝ) (main i fit big R₀ large n₃ r pr pt test near ne M on) this).trans_eq ?_
      rw [show T.price 1 = _ from price, ← eb, pow_mul]; simp only [mul_pow, div_pow, pow_succ]; field_simp).trans (c := A * T.mass M) (by
    simp only [← mul_assoc |_|, ← sum_mul, mul_add |_|, sum_add_distrib]
    grw [total₁, total₂, ← eA]; apply le_of_eq; ring)
  have first := tail (Push.isTest.2 test) (deep.mono fun _ _ => min_le_right ..)
  have := slope_nonneg (T := (Weighted.push ⟨T, R, big⟩ σ).sheaves) (δ := δ) (M := M) (z := F.z)
  have sum {S : Sheaves (Up P)} {χ M θ a b c d} {x y z w : ℝ} (p : |S.op a χ M| ≤ x) (q : |S.op b χ M| ≤ y) (r : |S.op c χ M| ≤ z) (s : |S.op d χ M| ≤ w) (e : θ = a - b + c + d) :
      |S.op θ χ M| ≤ x + y + z + w := by rw [e, map_add, map_add, map_sub]; exact norm_add_le_of_le (E := ℝ) (norm_add_le_of_le (norm_sub_le_of_le p q) r) s
  refine (sum first far (pieces x χ M (Push.isTest.2 test) deep) core ?_).trans ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_sub (π.c _), sum_sub_distrib, sum_Ico_eq_sub _ late, Patches.upto, Series.upto, Series.term, ← mul_smul_comm (π.c _) (X F.z), ← mul_sum,
      show (h.frames.data h.sound).F.z = F.z from rfl]
    ring
  change _ * 1 * 1 * T.mass M + η * 1 * T.mass M + η * (T.mass M + _) + _ ≤ _
  grw [small.le]; nlinarith

end FormsAsCovers.Summit.Exact.Pure
