import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.ExactNormContinuity

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
open Steady (back)
open Slope (Moved paired paired_le_whole_rich eventually_fit_paired paired_both paired_left paired_right normOn_back slopeBoundConstant slopeBoundConstant_pos)
variable {P : Type} [Divisors P] {n m q : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {z b V W : P → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ} {R η ε : ℝ}
  {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

def Class.HasSmallDefect (ζ : Class P) (pr : P → Graph.Pair n) (V : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) : Prop :=
  ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ A > (0 : ℝ), ∃ B : ℝ, ∀ᶠ N₀ : ℝ in atTop, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Moved pr g ρ σ →
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ N ≥ N₀, (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - H ∘ φ ∈ T.Nef ∧ T.H - N • Z ∘ φ ∈ T.Nef) → T.Dom N⁻¹ (Line.pt ∘ ρ) →
      ∀ᶠ j in atTop, ∀ χ M, T.IsTest (fun _ => True) 1 χ →
        N * |T.op (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) χ M| ≤ ε * T.mass M + B * T.mass (T.cone (A • Line.pt ∘ ρ) M)

theorem Class.HasSmallDefect.mono {H H' Z Z'} (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.HasSmallDefect pr V H Z κ) : ζ.HasSmallDefect pr V H' Z' κ := fun R one ε p =>
  (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h => (h.and (eventually_ge_atTop 1)).mono fun _ h => h.1.mono fun _ k i Y _ ρ σ e => by
    filter_upwards [k i Y ρ σ e, e.1.above x y, e.2.above x y] with T k a b fit N big nef
    exact k fit N big (by simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at nef ⊢; exact ⟨nef.1.imp a.1 (a.2 (h.2.trans big)), nef.2.imp b.1 (b.2 (h.2.trans big))⟩)

variable (h : Stock κ m q z V W ζ t l F Z τ Z' V' π)
include h

theorem Stock.abs_cut {i p} {E : ℝ} (pos : 0 ≤ E) (le : E ≤ point (V ∘ down) coord p) (edge : π.w i p ≠ 0 → E < point (V ∘ down) coord p → 8 * π.e i p ≤ 7 * W (down p)) :
    letI v := (patch π i).first (point (V ∘ down) coord) p - π.w i p * min E (π.e i p); |v| ≤ 4 * π.G i p := by
  have e : 0 ≤ π.e i p := (h.good i).valid.1 p; have g : 0 ≤ π.G i p := (h.good i).edge.nonneg p
  by_cases z : π.w i p = 0
  · simp [Term.first, z, g]
  obtain rfl | lt := le.eq_or_lt
  · simp [Term.first, g]
  have half : _ ≤ W (down p) := (le_max_iff.1 (h.frames.half p)).resolve_right (by linarith)
  have := (h.good i).abs_le (p := p) (a := (min (point (V ∘ down) coord p) (π.e i p) - min E (π.e i p)) / 4)
  rw [abs_of_nonneg (a := _ / _) (div_nonneg (sub_nonneg.2 (by gcongr)) zero_le_four)] at this
  replace := this (by linarith [le_min pos e, min_le_right (point (V ∘ down) coord p) (π.e i p)]) fun _ =>
    show _ ≤ W (down p) - _ by linarith [le_min pos e, min_le_left (point (V ∘ down) coord p) (π.e i p), edge z lt]
  rwa [← mul_div_assoc, abs_div, abs_of_pos (four_pos (α := ℝ)), div_le_iff₀' four_pos, mul_sub] at this

variable (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) (deep : ∀ p, 2 * V p + 16 * b p ≤ W p)
  (drift : ∀ i, ∀ η > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → IsPlaceComparison F.z (b ∘ down) (π.e i) (π.w i) (π.Θ i) (Takes (pr ∘ down) g) η)
  (torsion : ∀ ε > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ → (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) →
      ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ F.z (.of (ρ y))) → ∀ R > 0, ∀ k : ℕ, ∀ᶠ j in atTop, ∀ᶠ T in (whole Y).rich,
        Fit κ T ∧ T.Dom (1 / (k + 1)) (R⁻¹ • point (V ∘ down) coord ∘ Inert.of ∘ ρ) ∧ (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ φ ∈ T.Nef) →
          NormNear T (F.z ∘ Inert.of ∘ ρ) C (back R ρ ((ζ.pull down).poly (point (V ∘ down) coord) j) - back R σ ((ζ.pull down).poly (point (V ∘ down) coord) j)) (ε / (k + 1)))
  (sloped : ζ.IsSloped pr V W (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ)
include same deep drift torsion sloped

set_option maxHeartbeats 1600000 in
theorem Stock.exists_abs_op_rename_sub_le (one : 1 ≤ R) (pε : 0 < ε) : ∃ B ≥ 0, ∀ᶠ N₀ : ℝ in atTop, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Moved pr g ρ σ →
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ N ≥ N₀, (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - (F.H ∘ Inert.of) ∘ φ ∈ T.Nef ∧ T.H - N • (Z' ∘ Inert.of) ∘ φ ∈ T.Nef) → ∀ᶠ j in atTop, ∀ᶠ δ in 𝓝[>] 0,
      ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) χ M| ≤ N⁻¹ * (ε * T.mass M + B * Near.slope T δ M (Line.pt ∘ ρ)) := by
  obtain ⟨S, pS, total⟩ := h.sound.exists_sum 0
  simp only [pow_zero, mul_one] at total
  have := κ.one_le; have := local_to_sheaf_const_pos F; have two : 1 ≤ R + 2 := by linarith
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε ((R + 2) ^ (m + 1 + 1) * κ.K * ((2 ^ κ.C) ^ 2 * ((2 ^ κ.C) ^ 2 * κ.K * 2 * (S + 2)) + 2))
  obtain ⟨I, tail⟩ := (h.tail η pη).exists
  choose a pa c pc edged using h.exists_edged
  obtain ⟨A, pA, top⟩ := ((eventually_gt_atTop 0).and ((range I).eventually_all.2 fun i _ => eventually_ge_atTop (a i))).exists
  obtain ⟨B, pB, eB⟩ : ∃ B ≥ 0, B = S * (2 * A) * slopeBoundConstant₂ F := ⟨_, by have := slopeBoundConstant_pos₂ F; positivity, rfl⟩
  refine ⟨(R + 2) ^ (m + 1 + 1) * B, by positivity, ?_⟩
  filter_upwards [sloped R one ((R + 2) ^ (m + 1 + 1) * η) (by positivity),
    eventually_forall_ge_atTop.2 ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop B).eventually_le_const pη))] with N₀ sloped large
  filter_upwards [torsion η pη, sloped, (range I).eventually_all.2 fun i _ => (drift i 1 one_pos).and (h.eventually_inner same deep drift i two pη)]
    with g torsion sloped each mem
  choose! C tube using fun i m => ((each i m).1 mem).tube
  intro Y _ ρ σ moved
  obtain ⟨r, s, takes, line⟩ := id moved
  replace same y := same _ _ (takes y).2
  have ez : F.z ∘ Inert.of ∘ σ = F.z ∘ Inert.of ∘ ρ := by rw [h.frames.fibre]; exact funext (same · |>.1)
  have eW : W ∘ Prod.fst ∘ σ = W ∘ Prod.fst ∘ ρ := funext (same · |>.2.2)
  have band := h.isBand_comp_of_pulls r; have dW := band.dW; have pR := inv_pos.2 (one_pos.trans_le two)
  let E i := ((patch π i).pull (Inert.of ∘ ρ)).inner (W ∘ Prod.fst ∘ ρ) (point (V ∘ down) coord ∘ Inert.of ∘ ρ)
  have side {φ : Y → P × ℝ} (s : Pulls φ) (ez : F.z ∘ Inert.of ∘ φ = F.z ∘ Inert.of ∘ ρ) (eW : W ∘ Prod.fst ∘ φ = W ∘ Prod.fst ∘ ρ)
      (eD : ∀ y, point (V ∘ down) coord (.of (φ y)) = point (V ∘ down) coord (.of (ρ y))) i {C : ℝ}
      (tube : ∀ y, π.w i (.of (φ y)) ≠ 0 → 0 < V (φ y).1 → π.e i (.of (φ y)) ≤ π.e i (.of (ρ y)) + C * F.z (.of (φ y)) + W (φ y).1 / 16) : ∃ μ : ℕ → Tests.Poly Y, ∀ᶠ T in (whole Y).rich,
      (∀ {a c}, Fit κ T → 0 ≤ a → 0 < c → Edged T (F.z ∘ Inert.of ∘ φ) (W ∘ Prod.fst ∘ φ) (π.G i ∘ Inert.of ∘ φ) (back (R + 2) φ (π.Θ i)) a c →
        Mild T (F.z ∘ Inert.of ∘ ρ) (point (V ∘ down) coord ∘ Inert.of ∘ ρ) a μ) ∧ ∀ᶠ l : ℕ in atTop, ∀ {χ M}, T.IsTest (fun _ => True) 1 χ →
        T.LiesOn (W ∘ Prod.fst ∘ ρ - ((l + 1 : ℕ) : ℝ) • F.z ∘ Inert.of ∘ ρ) M → T.op (back (R + 2) φ (π.cycle (point (V ∘ down) coord) i)) χ M =
          (R + 2)⁻¹ * (T.op (X (((patch π i).pull (Inert.of ∘ φ)).first (E i)) * back (R + 2) φ (π.Θ i)) χ M + T.op (μ l) χ M) := by
    have up := Pulls.of.comp s; have v := (h.good i).valid.pull up; have pE : 0 ≤ E i := le_inf (fun _ => le_max_right ..) le_sup_right
    have d₁ := v.first (up.div (Setup.tame_div h.sound.tame)) fun _ => le_max_right ..; have d₂ := v.first (D := E i) ((Pulls.of.comp r).div (Setup.tame_div (h.fine i).inner)) pE
    have le y : E i y ≤ point (V ∘ down) coord (.of (φ y)) := (min_le_left ..).trans (eD y).ge
    obtain ⟨μ, eq, mild⟩ := exists_mild (κ := κ) (D := point (V ∘ down) coord ∘ Inert.of ∘ ρ) (h.isBand_comp_of_pulls s) (sub_mem d₁ d₂) (up.div (Setup.tame_div (h.good i).edge.tame))
      (fun _ => (h.good i).edge.nonneg _) (fun y => (congrArg abs (mul_sub ..)).ge.trans ((norm_mul_le_of_le (α := ℝ) ((h.good i).weight _) ((abs_of_nonneg (sub_nonneg.2 (min_le_min_right _ (le y)))).trans_le
        ((sub_le_self _ (le_min (pE y) (v.1 y))).trans (min_le_left ..)))).trans_eq ((one_mul _).trans (eD y))))
      (eW ▸ fun y => (le_mul_of_one_le_left (le_max_right ..) one_le_two).trans (h.frames.half (.of (ρ y)))) (back (R + 2) φ (π.Θ i))
    choose u times eq using eq
    refine ⟨μ, (mild.and ((eventually_div d₁).and (eventually_rich_atTop_swap ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * C)).mono fun (l : ℕ) big =>
      ((Times.of d₁).sub (times l)).op_eq (.of d₂) ((h.isBand_comp_of_pulls s).deep (l + 1 : ℕ)) fun y (p : 0 < W (φ y).1 - (l + 1 : ℕ) * F.z (.of (φ y))) => ?_)))).mono fun T ⟨mild, div, eq⟩ =>
      ⟨fun a b c d => ez ▸ mild a b c d, eq.mono fun l eq χ M t on => ?_⟩⟩
    · push_cast at p
      refine (congrArg (_ - ·) (eq l y (sub_pos.1 p) (h.abs_cut (p := .of (φ y)) (pE y) (le y) fun ne lt => ?_))).trans (sub_sub_cancel ..)
      have pD := (pE y).trans_lt lt; have z : 0 ≤ F.z (.of (φ y)) := F.nonneg _
      have half : _ ≤ W (φ y).1 := (le_max_iff.1 (h.frames.half (.of (φ y)))).resolve_right (mul_pos two_pos pD).not_ge
      replace lt : π.e i (.of (ρ y)) - 4⁻¹ * max (W (ρ y).1) 0 < _ := (max_lt_iff.1 ((min_lt_iff.1 lt).resolve_left (eD y).not_gt)).1
      rw [← show W (φ y).1 = W (ρ y).1 from congrFun eW y, max_eq_left ((mul_pos two_pos pD).le.trans half)] at lt
      show _ ≤ 7 * W (φ y).1
      linarith [tube y ne (lt_min_iff.1 ((lt_max_iff.1 pD).resolve_right (lt_irrefl _))).2, mul_le_mul_of_nonneg_right big z]
    rw [← eq t (by rwa [ez, eW]), map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_add_cancel, op_mul, ← thick_top.op_X_smul (thick_top.exists_op t _).choose_spec trivial div, Patches.cycle, map_mul, op_mul]
    exact congrArg (T.op · _ M) (MvPolynomial.rename_X ..)
  choose μ left using fun i => side r rfl rfl (fun _ => rfl) i (C := 0) fun y _ p => by linarith [h.frames.le (ρ y).1]
  choose! ν right using fun i m => side s ez eW (fun y => congr(max (min $(line y) $((same y).2.1)) 0)) i (C := C i) fun y ne p =>
    (tube i m (.of (σ y)) (.of (ρ y)) (.inr (takes y)) ne).trans (add_le_add le_rfl (show b (σ y).1 ≤ _ by linarith [deep (σ y).1]))
  have gauge i {φ : Y → P × ℝ} (s : Pulls φ) := ((h.good i).valid.pull (Pulls.of.comp s)).gauge dW fun _ => (h.good i).weight _
  choose J _ G grid cover using fun k : ℕ => exists_grid (ε := (k + 64)⁻¹) (fun i : Option (range I × Bool × Bool) => i.elim (V ∘ Prod.fst ∘ ρ ⊔ -W ∘ Prod.fst ∘ ρ) fun i =>
      ((patch π i.1).pull (Inert.of ∘ cond i.2.1 ρ σ)).gauge (W ∘ Prod.fst ∘ ρ) i.2.2) dW
    (by rintro (_ | ⟨i, _ | _, b⟩); exacts [sup_div ((Pulls.fst.comp r).div (div_of_concave h.frames.concave)) (neg_mem dW), (gauge i s b).1, (gauge i r b).1])
    (by rintro (_ | ⟨i, _ | _, b⟩); exacts [fun y (p : 0 < W (ρ y).1) => abs_le.2 ⟨le_max_right .., max_le (show V (ρ y).1 ≤ W (ρ y).1 by linarith [h.frames.le (ρ y).1]) (neg_le_self p.le)⟩,
      (gauge i s b).2, (gauge i r b).2]) (by positivity)
  obtain ⟨u, up, dn, eu⟩ := F.unit
  have both {σ : Y → _} (s : Pulls σ) := (s.long F h.frames.dim h.frames.div h.frames.dom (tail.and (price_eventually_theory_constants_eq F))).and <| (h.op_line s).and <|
    (fitted_iff.1 (eventually_countable_forall.2 fun i => edged i s)).and <| (eventually_nef (Y := whole Y) (s (Pulls.of Z.2))).and (eventually_nef (Y := whole Y) (s (Pulls.of (h.frames.dom _ (.inl rfl)).2)))
  filter_upwards [both r, both s, sloped mem Y ρ σ r s fun y => ⟨takes y, line y⟩, band.abs_le (C := κ.C) (K := κ.K), h.dom r (u := F.z) (by simp), h.dom r (u := W ∘ down ⊔ 0) (by simp),
    eventually_eff (r.div (Space.mem_div (IsConvex.of_unit True.unit_snd))), eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun l : ℕ =>
      eventually_local (concave_deep band l) (G k · ⊓ W ∘ Prod.fst ∘ ρ) (fun j => Space.inf_div (grid k j).1 dW) le_rfl fun y p =>
        have le := sub_le_self (W (ρ y).1) (mul_nonneg l.cast_nonneg (band.nonneg y)); (cover k y (p.trans_le le)).imp fun _ x => (le.trans (le_min x le_rfl)).trans (one_mul _).ge,
    eventually_countable_forall.2 fun k => eventually_rich_atTop_swap (torsion mem Y ρ σ r s (fun y => ⟨takes y, line y⟩) (u ∘ Inert.of ∘ ρ) (Pulls.of.comp r dn) (fun y _ => eu ▸ le_max_left ..) (R + 2) (by positivity) k),
    (range I).eventually_all.2 fun i m => ((left i).and (right i m)).and (eventually_inf_principal.1 ((each i m).2 mem moved (G · · ⊓ W ∘ Prod.fst ∘ ρ) fun k j =>
      have n i : Narrow _ (G k j ⊓ W ∘ Prod.fst ∘ ρ) _ _ := fun _ _ p q => (grid k j).2 i (lt_min_iff.1 p).1 (lt_min_iff.1 q).1
      ⟨Space.inf_div (grid k j).1 dW, inf_le_right, n none, fun b => ⟨n (some (⟨i, m⟩, true, b)), n (some (⟨i, m⟩, false, b))⟩⟩))]
    with T ⟨l₁, e₁, g₁, n₁⟩ ⟨l₂, e₂, g₂, n₂⟩ sloped whole fibre width eff cut torsion each fit N big nef
  replace sloped := sloped fit N big nef
  obtain ⟨big, slow⟩ := large N big
  obtain ⟨k, lo, hi⟩ := exists_scale big
  have above {σ} (n : (Z.1 ∘ Inert.of) ∘ σ ∈ T.Nef ∧ ((Z' - Z.1) ∘ Inert.of) ∘ σ ∈ T.Nef) (x : R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef ∧ T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef) :
      (R + 2) • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef ∧ (R + 2) • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef ∧ (R + 2) • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ σ ∈ T.Nef :=
    have one {c : ℝ} (le : c ≤ 2 * N) := add_mem (add_mem x.1 (T.Nef.smul_mem zero_le_two x.2)) (T.Nef.smul_mem (sub_nonneg.2 le) (add_mem n.1 n.2))
    ⟨by convert one (c := 0) (by linarith) using 1; ext; dsimp; ring, by convert one (c := 1) (by linarith) using 1; ext; dsimp; ring,
      by convert add_mem (one (c := k + 2) (by linarith)) (T.Nef.smul_mem (r := (k + 2 : ℝ)) (by positivity) n.2) using 1; ext; dsimp; ring⟩
  obtain ⟨⟨a₁, b₁, c₁⟩, a₂, b₂, c₂⟩ := And.intro (above n₁ (nef ρ (.inl rfl))) (above n₂ (nef σ (.inr rfl)))
  obtain ⟨x, y⟩ := And.intro (nef ρ (.inl rfl)).2 (nef σ (.inr rfl)).2
  obtain ⟨⟨⟨t₁, price⟩, l₁⟩, ⟨t₂, -⟩, l₂⟩ := And.intro (l₁ fit _ two a₁ N big x) (l₂ fit _ two a₂ N big y)
  obtain ⟨K, inner⟩ := ((range I).eventually_all.2 fun i m => (each i m).2 ⟨fit, b₁, b₂⟩ N big x y).exists
  have pN := inv_pos.2 (one_pos.trans_le big); have lim := tendsto_atTop_mono h.late tendsto_id
  filter_upwards [t₁ _ l₁, t₂ _ l₂, torsion k, sloped, lim.eventually ((range I).eventually_all.2 fun i m => ((each i m).1.1.2.and (each i m).1.2.2).and
    ((tendsto_add_atTop_nat 1).eventually (eventually_all.2 (inner i m)))), lim.eventually ((range I).eventually_all.2 fun i m =>
      ((each i m).1.1.1 fit (mul_pos (pa i) pN).le (mul_pos (pc i) pR) (g₁ fit _ two b₁ i N big x)).sub ((each i m).1.2.1 fit (mul_pos (pa i) pN).le (mul_pos (pc i) pR) (g₂ fit _ two b₂ i N big y))
        _ (mul_pos pη pN))] with j t₁ t₂ torsion sloped inner mild
  have sum {θ : ℕ → _} {χ M a} (p : 0 ≤ a) (k : ∀ i ∈ range I, |T.op (θ i) χ M| ≤ a) : |T.op (∑ i ∈ range I, π.c i • θ i) χ M| ≤ S * a := by grw [abs_op_sum fun i m _ => k i m, ← sum_mul, total]
  have less {x a : ℝ} (k : |x| ≤ a) : |(R + 2)⁻¹ * x| ≤ a := by grw [abs_mul, abs_of_pos pR, inv_le_one_of_one_le₀ two, one_mul, k]
  obtain ⟨ω, eω⟩ : ∃ ω, ω = ∑ i ∈ range I, π.c i • (R + 2)⁻¹ • (μ i - ν i) (l j) := ⟨_, rfl⟩
  have slants {Z} (e : T.Eff Z) le : ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op ω χ M| ≤ B * N⁻¹ * Near.slope T δ M Z :=
    ((range I).eventually_all.2 fun i m => (mild i m).2 Z e le).mono fun δ k χ M t => by
      have := slope_nonneg (T := T) (δ := δ) (M := M) (z := Z); have := slopeBoundConstant_pos T
      grw [eω, sum (a := (A * N⁻¹ + A * N⁻¹) * (slopeBoundConstant T * Near.slope T δ M Z)) (by positivity) fun i m => by rw [map_smul]; exact less ((k i m χ M t).trans (by grw [top i m])), eB, slopeBoundConstant, slopeBoundConstant₂,
        show T.price 1 = _ from price.1, show T.cost 1 = _ from price.2]; apply le_of_eq; ring
  let Δ := (back (R + 2) ρ).toLinearMap - (back (R + 2) σ).toLinearMap
  have eΔ {θ} (i : θ ∈ F.polys) χ M : T.op (Δ θ) χ M = (Push.inert T ρ pR).sheaves.op θ χ M - (Push.inert T σ pR).sheaves.op θ χ M := by
    rw [Push.op_eq, Push.op_eq, back_eq i, back_eq i]; exact congrArg (· χ M) (map_sub T.op ..)
  filter_upwards [slants (Z := Line.pt ∘ ρ) eff fun _ => max_le_max_right 0 (min_le_left ..)] with δ last χ M t
  have scale M : |T.op (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) χ M| = (R + 2) ^ (m + 1 + 1) * |T.op (Δ ((ζ.pull down).poly (point (V ∘ down) coord) j)) χ M| := by
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, e₁ j two M t, e₂ j two M t, ← mul_sub, abs_mul, abs_of_pos (by positivity), eΔ (h.mem j)]
  have add := thick_top.additive_op t.1 (Δ ((ζ.pull down).poly (point (V ∘ down) coord) j) - ω)
  have vertical M (on : T.LiesOn (F.z ∘ Inert.of ∘ ρ) M) : |T.op (Δ ((ζ.pull down).poly (point (V ∘ down) coord) j) - ω) χ M| ≤ (S + 2) * η * N⁻¹ * T.mass M := by
    have := T.mass_nonneg M
    rw [map_sub, eω]
    refine (norm_sub_le_of_le (E := ℝ) ((torsion ⟨fit, (Push.dom.1 l₁.point).mono (by grw [lo, one_div]), by
      simpa only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] using And.intro c₁ c₂⟩ t (t.mono (by simp))).le (by rw [← eu] at on; exact liesOn_sup_zero ▸ on))
      (sum (a := η * N⁻¹ * 1 * T.mass M) (by positivity) fun i m => by rw [map_smul]; exact less ((mild i m).1 t on))).trans ?_
    grw [← hi]; apply le_of_eq; field_simp; ring
  have := whole fit.rules _ pN (width big x) _ ((2 ^ κ.C) ^ 2 * κ.K * 2 * ((S + 2) * η * N⁻¹)) (η + η) (l j + 1) (by positivity) (by positivity) add
    ((sloped.and (slants ⟨(width big x).div, fun _ => le_max_right ..⟩ fun y => (le_mul_of_one_le_left (le_max_right ..) one_le_two).trans (h.frames.half (.of (ρ y))))).mono fun δ k M => by
      rw [map_sub, add_mul η]
      exact norm_sub_le_of_le (E := ℝ) (le_of_mul_le_mul_left ((scale M).ge.trans ((k.1 χ M t).trans_eq (mul_assoc ..))) (by positivity))
        ((k.2 χ M t).trans (mul_le_mul_of_nonneg_right slow slope_nonneg)))
    (fun M on _ => (vertical M on).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ one_le_two)) κ.one_le) one_le_two)) (T.mass_nonneg M))) (fun M on => ?_) M
  · rw [map_sub] at this
    have _ := T.mass_nonneg M
    grw [scale, sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub (T.op (Δ _) χ M) (T.op ω χ M)).trans this), last χ M t, ← small]; apply le_of_eq; ring
  refine (cut K (l j + 1) _ (κ.K * ((S + 2) * η * N⁻¹ + (S + 2) * η * N⁻¹)) (by positivity) add (fun a M firm => fit.rules.abs_le band.nonneg (fibre big x) pN add (by positivity) (by positivity)
    (fun M _ => vertical M) (((range I).eventually_all.2 fun i m => (inner i m).2 a).mono fun δ close L i => ?_)) M on).trans_eq (by rw [Objects.cost, fit.rules.const]; ring)
  have on := (firm.inherits i).liesOn; have far := ((firm.inherits i).mono inf_le_right).liesOn
  have := T.mass_nonneg L; have := slope_nonneg (T := T) (δ := δ) (M := L) (z := F.z ∘ Inert.of ∘ ρ)
  have near : T.LiesOn (W ∘ Prod.fst ∘ ρ - (l j : ℝ) • F.z ∘ Inert.of ∘ ρ) L := far.mono fun y _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (by simp) (band.nonneg y)) _
  have first := sum (θ := fun i => Δ (π.cycle (point (V ∘ down) coord) i) - (R + 2)⁻¹ • (μ i - ν i) (l j)) (χ := χ) (M := L) (a := η * (N⁻¹ * T.mass L + Near.slope T δ L (F.z ∘ Inert.of ∘ ρ)))
    (by positivity) fun i m => le_of_eq_of_le (congrArg _ (by
      simp only [Δ, LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_sub, map_smul, Pi.sub_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, (inner i m).1.1 t far, (inner i m).1.2 t far, E]
      ring)) (less (close i m t on))
  have rest : |T.op (Δ ((ζ.pull down).poly (point (V ∘ down) coord) j - π.upto (point (V ∘ down) coord) I)) χ L| ≤ η * N⁻¹ * 1 * T.mass L + η * N⁻¹ * 1 * T.mass L := by
    rw [eΔ (sub_mem (h.mem j) (show π.upto _ I ∈ F.polys from sum_mem fun i _ => F.polys.smul_mem (h.sound.tidy.bounded_cycle i).mem _))]
    refine norm_sub_le_of_le (E := ℝ) (t₁ (Push.isTest.2 t) (M := L) ?_) (t₂ (Push.isTest.2 t) (M := L) ?_) <;> rw [Push.liesOn_comp, ← inert_div (h.sound.band.deep _)]
    exacts [near, by rwa [← ez, ← eW] at near]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (E := ℝ) first rest).trans ?_)
  · rw [← Pi.add_apply, ← LinearMap.add_apply, ← map_add, eω]; refine congrArg (T.op · χ L) ?_; simp only [smul_sub _ (Δ _), sum_sub_distrib, map_sub, Patches.upto, map_sum, map_smul]; abel
  rw [← sub_nonneg]; generalize Near.slope T δ L _ = a at this; ring_nf; positivity

theorem Stock.isCalm {B₀} (exact : ζ.IsExact V (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ (m + 1) B₀) : ζ.HasSmallDefect pr V (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ := fun R one ε pε => by
  have := κ.one_le
  obtain ⟨η, pη, rfl⟩ : ∃ η > 0, ε = 3 * κ.K * η := ⟨ε / _, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨B, pB, calm⟩ := h.exists_abs_op_rename_sub_le same deep drift torsion sloped one pη
  obtain ⟨A, pA, long⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop B).eventually_le_const pη)).exists
  obtain ⟨k, pk, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * |B₀| * R ^ (m + 1 + 1))).eventually_le_const pη)).exists
  refine ⟨A, pA, κ.K * (2 * |B₀| * R ^ (m + 1 + 1)), (calm.and ((eventually_ge_atTop 1).and (eventually_ge_atTop (k * A)))).mono
    fun N₀ ⟨calm, l₁, l₂⟩ => calm.mono fun g calm mem Y _ ρ σ moved => ?_⟩
  filter_upwards [calm mem Y ρ σ moved, exact Y ρ moved.1, exact Y σ moved.2] with T calm x y fit N le nef dom
  have big := l₁.trans le
  filter_upwards [calm fit N le nef, x fit R one (nef ρ (.inl rfl)).1 N big (nef ρ (.inl rfl)).2, y fit R one (nef σ (.inr rfl)).1 N big (nef σ (.inr rfl)).2] with j calm x y χ M t
  obtain ⟨n, calm, pn⟩ := (((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat A, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩).eventually calm).and
    (eventually_gt_atTop 0)).exists
  have := T.mass_nonneg M
  grw [fit.calm (Z := (k * A) • Line.pt ∘ ρ) (t := T.op (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) χ) (M := M) (a := 2 * |B₀| * R ^ (m + 1 + 1) / N * 1) (b := N⁻¹ * (2 * η))
    (smul_nonneg (by positivity) fun _ => le_max_right ..) ((dom.smul (abs_of_nonneg (by positivity)).le).mono (mul_inv_le_one_of_le₀ (l₂.trans le) (by positivity))) pk pn (by positivity)
    ⟨thick_top.additive_op t.1 _, by positivity, fun m => by
      simp only [Class.line, ← Class.pull_poly, Class.pull_pull]
      exact NormOn.mono (one_smul ℝ (Class.poly _ _ j : Tests.Poly Y) ▸ normOn_sub x y zero_le_one) (by grw [← le_abs_self B₀]; apply le_of_eq; ring) t m⟩
    (fun L _ => (calm χ L t).trans (by
      have := slope_nonneg (T := T) (δ := A / n) (M := L) (z := Line.pt ∘ ρ); have := T.mass_nonneg L
      grw [smul_smul, show ((n * k : ℕ) : ℝ)⁻¹ * (k * A) = A / n by push_cast; field_simp, mass_cone_eq (by positivity), (div_le_iff₀ pA).1 long, ← one_le_two]; apply le_of_eq; field_simp)) trivial]
  refine le_of_eq_of_le (b := κ.K * (2 * η + 2 * |B₀| * R ^ (m + 1 + 1) / k) * T.mass M + κ.K * (2 * |B₀| * R ^ (m + 1 + 1)) * T.mass (T.cone (A • Line.pt ∘ ρ) M)) ?_ (by grw [many]; apply le_of_eq; ring)
  rw [smul_smul, inv_mul_cancel_left₀ (by positivity)]; field_simp; ring

end FormsAsCovers.Summit.Exact
