import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.GreenFormTranslate

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider Freezes IsFrozen)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
open Steady (back big)
variable {P : Type} [Divisors P] {n m q N : ℕ} [Grand.HasField n]

def Class.IsSloped (ζ : Class P) (pr : P → Graph.Pair n) (V W : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) : Prop :=
  ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∀ᶠ N : ℝ in atTop, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ →
    (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ N' ≥ N,
      (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - H ∘ φ ∈ T.Nef ∧ T.H - N' • Z ∘ φ ∈ T.Nef) → ∀ᶠ j in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ →
        |T.op (rename (· ∘ ρ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V j)) χ M| ≤ ε * Near.slope T δ M (W ∘ Prod.fst ∘ ρ ⊔ 0)

variable {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {z b V W : P → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ} {ε : ℝ}
  {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

namespace Slope

theorem map_eq {Y} {T : Sheaves Y} {ρ : Y → P} {c} {p : 0 < c} {u} (d : u ∈ (whole (Inert P)).Div) : (Push.inert T ρ p).map u = c • u ∘ Inert.of ∘ ρ :=
  congrArg (Push.inert T ρ p).map (inert_div d).symm

variable (F V W π) in
def beyond (l i : ℕ) : Up P → ℝ := (patch π i).first (point (V ∘ down) coord) - (patch π i).first (trim F.z (W ∘ down) (point (V ∘ down) coord) l)

variable (h : Stock κ m q z V W ζ t l F Z τ Z' V' π)
include h

theorem first_div (l i : ℕ) : (patch π i).first (point (V ∘ down) coord) ∈ (whole _).Div ∧ (patch π i).first (trim F.z (W ∘ down) (point (V ∘ down) coord) l) ∈ (whole _).Div :=
  have d := Setup.tame_div h.sound.tame
  ⟨(h.good i).valid.first d le_sup_right, (h.good i).valid.first (by have := h.sound.band.dW; have := F.dom.div; unfold trim; divisor) (h.sound.tidy.trim_nonneg l)⟩

theorem beyond_le (l i : ℕ) (x : Up P) : letI d := point (V ∘ down) coord x - trim F.z (W ∘ down) (point (V ∘ down) coord) l x
    (0 ≤ d ∧ d ≤ max (W (down x)) 0) ∧ |beyond V W F π l i x| ≤ min d (π.e i x) ∧ (0 < d → 0 < V (down x) ∧ 2 * d ≤ W (down x) ∧ d ≤ 2 * (W (down x) - l * F.z x)) ∧
      (W (down x) ≤ 2 * π.e i x → beyond V W F π l i x = π.w i x * d) := by
  obtain ⟨a, b, c, d⟩ : 0 ≤ π.e i x ∧ 0 ≤ F.z x ∧ 0 ≤ l * F.z x ∧ 2 * V (down x) ≤ W (down x) := ⟨(h.good i).valid.1 x, F.nonneg x, mul_nonneg l.cast_nonneg (F.nonneg x), h.frames.le _⟩
  rw [show beyond V W F π l i x = π.w i x * (min (point (V ∘ down) coord x) (π.e i x) - min (trim F.z (W ∘ down) (point (V ∘ down) coord) l x) (π.e i x)) from (mul_sub ..).symm,
    show trim F.z (W ∘ down) (point (V ∘ down) coord) l x = min (point (V ∘ down) coord x) (max (2 * (l * F.z x) + 4 * F.z x - W (down x)) 0) by rw [← mul_assoc, ← add_mul]; rfl]
  obtain ⟨pos, half⟩ : 0 ≤ point (V ∘ down) coord x ∧ point (V ∘ down) coord x ≤ max (V (down x)) 0 := ⟨le_max_right .., max_le_max_right 0 (min_le_right ..)⟩
  have one := (h.good i).weight x
  generalize point (V ∘ down) coord x = D, π.e i x = e, l * F.z x = y, F.z x = z, V (down x) = v, W (down x) = w, π.w i x = f at a b c d pos half one
  clear * - a b c d pos half one
  exact ⟨by grind, (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) one).trans (by grind)), by grind, fun _ => congrArg _ (by grind)⟩

theorem isLong {Y : Type} [Divisors Y] {σ : Y → P × ℝ} (s : Pulls σ) : ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ N ≥ (1 : ℝ), x.T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ x.T.Nef →
    IsLong F τ (W ∘ down) (point (V ∘ down) coord) (fun _ : Unit => Z.1) κ.K (x.push σ).sheaves N⁻¹ := by
  filter_upwards [eventually_fitted_fit_and_sub_mem_nef, h.frames.above s, eventually_fitted_of_eventually_rich (s.long F h.frames.dim h.frames.div h.frames.dom F.fits)] with x fit above long N big nef
  exact (long fit.1 _ x.one above N big nef).2

theorem exists_edge (i : ℕ) : ∃ b > (0 : ℝ), ∀ {Y : Type} [Divisors Y] {σ : Y → P × ℝ}, Pulls σ → ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ N ≥ (1 : ℝ),
    x.T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ x.T.Nef → ∀ᶠ l : ℕ in atTop, NormThin x.T (fun y => min (π.G i (.of (σ y))) (W (σ y).1 - l * F.z (.of (σ y)))) (back x.R σ (π.Θ i)) (b * N⁻¹) := by
  obtain ⟨b, pb, c, pc, deep⟩ := (h.good i).edge.deep
  refine ⟨b, pb, fun {Y} _ σ s => ?_⟩
  filter_upwards [h.frames.late h.sound s deep, isLong h s] with x late long N big nef
  have pR := inv_pos.2 (one_pos.trans_le x.one)
  refine (late (long N big nef)).mono fun l norm => ⟨_, mul_pos pR pc, fun a χ t M kills => ?_⟩
  rw [← back_eq (T := x.T) (F := F) (p := pR) (h.sound.bounded i).mem, ← Push.op_eq]
  refine norm (Push.isTest.2 t) ⟨show x.T.Kills ((x.push σ).map _) M from ?_, ?_⟩
  · rw [map_smul, map_eq (Setup.tame_div (h.good i).edge.tame), smul_smul, mul_comm]
    exact x.T.kills_mono kills fun _ _ => mul_le_mul_of_nonneg_left (min_le_left ..) (mul_pos pR pc).le
  show (x.push σ).sheaves.LiesOn _ M
  rw [Push.liesOn_comp, ← inert_div (u := (h.frames.data h.sound).deep l) (h.sound.band.deep l)]; exact kills.liesOn.of_smul.mono fun _ _ => min_le_right ..

variable {L : Polar.Labels (m + 2) (Up P)} (steady : (Steady.Moves L N fun x => (pr (down x)).chain) ∧ Steady.Rounds L π F.H ∧ F.z = L.z)
  (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q)
  (drift : ∀ i, ∀ η > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → IsPlaceComparison F.z (b ∘ down) (π.e i) (π.w i) (π.Θ i) (Takes (pr ∘ down) g) η)
include steady same drift

theorem eventually_form (i : ℕ) (pε : 0 < ε) : ∀ᶠ N₀ : ℝ in atTop, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ {Y : Type} [Divisors Y] {ρ σ : Y → P × ℝ}, Moved pr g ρ σ → ∀ R ≥ 1,
    ∀ᶠ T in paired κ ρ σ R F Z', ∀ N ≥ N₀, T.H - N • (Z' ∘ Inert.of) ∘ ρ ∈ T.Nef →
      NormThin T (fun y => min (π.e i (.of (ρ y))) (π.e i (.of (σ y))) - F.z (.of (ρ y))) (back R ρ (π.Θ i) - back R σ (π.Θ i)) ε := by
  have := κ.one_le
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (κ.K * (κ.K * 2 + 1))
  obtain ⟨B, form⟩ := h.frames.exists_linear (h.sound.bounded i).mem
  filter_upwards [eventually_forall_ge_atTop.2 ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop |B|).eventually_le_const pη))] with N₀ large
  filter_upwards [steady.1 _ (steady.2.1 (F := big (wider F) Z 0) steady.2.2 (by simp) i i η pη), drift i 1 one_pos] with g near drift mem Y _ ρ σ moved R one
  obtain ⟨a, close, turns⟩ := near mem
  replace form := form (r := fun p q => Takes (pr ∘ down) g p q ∧ 0 < min (π.e i p) (π.e i q)) 1 one_pos fun _ v =>
    ((drift mem).form v).imp fun _ => .imp_right fun k p q r => k p q r.1 (lt_min_iff.1 r.2).1 (lt_min_iff.1 r.2).2
  rw [mul_one] at form
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.frames.fibre]; exact (same _ _ (moved.takes y).2).1
  have u₁ := Pulls.of.comp moved.left; have pR := inv_pos.2 (one_pos.trans_le one)
  have dG : (fun y => min (π.e i (.of (ρ y))) (π.e i (.of (σ y))) - F.z (.of (ρ y))) ∈ (whole Y).Div :=
    sub_mem (Space.inf_div (u₁.div (h.good i).valid.3.1) ((Pulls.of.comp moved.right).div (h.good i).valid.3.1)) (u₁.div F.dom.div)
  obtain ⟨u, up, dn, eu⟩ := F.unit
  filter_upwards [normThin_of_weak (𝓣 := paired κ ρ σ R F Z') (θ := back R ρ (π.Θ i) - back R σ (π.Θ i)) paired_le_whole_rich eventually_fit_paired pη (u₁ up) (u₁ dn) (congrArg (· ∘ Inert.of ∘ ρ) eu) dG fun U on => by
      obtain ⟨twin, weak⟩ := exists_twin h.frames (U := U) moved.left moved.right (one_pos.trans_le one) ez (on.mono fun _ => And.left)
      replace on := on.mono fun _ p => le_min_iff.1 (sub_pos.1 p.2).le
      exact weak (close twin (turns (ρ := Inert.of ∘ ρ) (σ := Inert.of ∘ σ) (moved.takes · |>.1)).1 (on.mono fun _ => And.left) (on.mono fun y p => (ez y).trans_le p.2)),
    paired_both one (form Y moved.left moved.right dG fun y p => ⟨moved.takes y, (F.nonneg _).trans_lt (sub_pos.1 p)⟩), paired_left one (isLong h moved.left)] with T norm form long N big nef
  obtain ⟨big, slow⟩ := large N big
  refine (norm (b := |B|) pR.le (inv_pos.2 (one_pos.trans_le big)) (abs_nonneg B) (map_eq (T := T) (ρ := ρ) (p := pR) F.dom.div ▸ Push.dom.1 (long N big nef).fibre)
    (form.mono fun δ k χ M t on => ?_)).imp fun _ => .imp_right fun k =>
    k.mono (by grw [← small, show |B| * N⁻¹ ≤ η from slow]; apply le_of_eq; ring)
  have := k t on
  rw [back_eq (F := F) (h.sound.bounded i).mem, back_eq (F := F) (h.sound.bounded i).mem, map_eq F.dom.div, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self B) slope_nonneg)

variable (deep : ∀ p, 0 < V p → 16 * b p ≤ W p)
include deep

set_option maxHeartbeats 800000 in
theorem eventually_beyond (i : ℕ) (pε : 0 < ε) : ∀ᶠ N₀ : ℝ in atTop, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ {Y : Type} [Divisors Y] {ρ σ : Y → P × ℝ}, Moved pr g ρ σ → ∀ R ≥ 1,
    ∀ᶠ T in paired κ ρ σ R F Z', ∀ N ≥ N₀, T.H - N • (Z' ∘ Inert.of) ∘ ρ ∈ T.Nef → T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ᶠ l in atTop, IsBoundedBySlope T (W ∘ Prod.fst ∘ ρ ⊔ 0)
      (back R ρ (X (beyond V W F π l i) * π.Θ i) - back R σ (X (beyond V W F π l i) * π.Θ i)) ε := by
  obtain ⟨⟨η, pη, small⟩, B, pB, edge⟩ := And.intro (exists_pos_mul_lt pε ((i + 2) ^ q + 3)) (exists_edge h i)
  filter_upwards [eventually_form h steady same drift i pη, eventually_forall_ge_atTop.2 ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop B).eventually_le_const pη))] with N₀ form large
  filter_upwards [form, drift i η pη] with g form drift mem Y _ ρ σ moved R one
  obtain ⟨C, tube⟩ := (drift mem).tube
  replace same y := same _ _ (moved.takes y).2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.frames.fibre]; exact (same y).1
  have u₁ := Pulls.of.comp moved.left; have u₂ := Pulls.of.comp moved.right; have pR := inv_pos.2 (one_pos.trans_le one)
  have less (a : ℝ) : |R⁻¹ * a| ≤ |a| := by grw [abs_mul, abs_of_pos pR, inv_le_one_of_one_le₀ one, one_mul]
  have size l x := (less _).trans (((beyond_le h l i x).2.1.trans (min_le_left ..)).trans (beyond_le h l i x).1.2)
  have div l := sub_mem (first_div h l i).1 (first_div h l i).2
  have main l := eventually_patches (κ := κ) (k := fun y => 4 * max (2 * min (π.e i (.of (ρ y))) (π.e i (.of (σ y))) - W (ρ y).1) 0) (Z := W ∘ Prod.fst ∘ ρ ⊔ 0)
    (Submodule.smul_mem _ R⁻¹ (u₁.div (div l))) (Submodule.smul_mem _ R⁻¹ (u₂.div (div l)))
    (Submodule.smul_mem _ (4 : ℝ) (sup_div (sub_mem (Submodule.smul_mem _ (2 : ℝ) (Space.inf_div (u₁.div (h.good i).valid.3.1) (u₂.div (h.good i).valid.3.1))) (u₁.div h.sound.band.dW)) (zero_mem _)))
    (sup_div (u₁.div h.sound.band.dW) (zero_mem _)) (fun _ => mul_nonneg zero_le_four (le_max_right ..)) pη (fun y => size l (.of (ρ y)))
    (fun y => (size l (.of (σ y))).trans_eq (congrArg (max · 0) (same y).2.2)) fun y p => by
      obtain ⟨x₁, x₂⟩ : W (ρ y).1 ≤ 2 * π.e i (.of (ρ y)) ∧ W (ρ y).1 ≤ 2 * π.e i (.of (σ y)) := by clear * - p; grind only [= min_def, = max_def]
      obtain ⟨⟨⟨pos, top⟩, -, -, e₁⟩, -, -, -, e₂⟩ := And.intro (beyond_le h l i (.of (ρ y))) (beyond_le h l i (.of (σ y)))
      have eD : point (V ∘ down) coord (.of (σ y)) = point (V ∘ down) coord (.of (ρ y)) := congr(max (min $(moved.line y) $((same y).2.1)) 0)
      refine (congrArg abs (mul_sub R⁻¹ (beyond V W F π l i (.of (ρ y))) (beyond V W F π l i (.of (σ y))))).ge.trans ((less _).trans ?_)
      rw [e₁ x₁, e₂ ((same y).2.2.trans_le x₂), eD, show trim F.z (W ∘ down) (point (V ∘ down) coord) l (.of (σ y)) = trim F.z (W ∘ down) (point (V ∘ down) coord) l (.of (ρ y)) from
        congr(min $eD (max ((2 * l + 4) * $(ez y) - $((same y).2.2)) 0)), ← sub_mul, abs_mul, abs_of_nonneg pos]
      obtain z | p := pos.eq_or_lt
      · rw [← z, mul_zero]; exact mul_nonneg pη.le (le_max_right ..)
      have pW : 0 < W (ρ y).1 := by simpa using! p.trans_le top
      exact mul_le_mul ((drift mem).weight (moved.takes y) (by linarith) (by linarith)) top pos pη.le
  filter_upwards [eventually_fit_paired, paired_le_whole_rich (eventually_countable_forall.2 main), form mem moved R one, paired_left one (edge moved.left), paired_right one (edge moved.right),
    paired_left one (normOn_back h.frames moved.left (h.sound.bounded i))] with T fit main form e₁ e₂ norm N le n₁ n₂
  obtain ⟨big, slow⟩ := large N le
  filter_upwards [e₁ N big n₁, e₂ N big n₂, tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * C), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with l e₁ e₂ far two
  have rim {x x' : Up P} (r : Takes (pr ∘ down) g x x' ∨ Takes (pr ∘ down) g x' x) : letI a := |R⁻¹ * beyond V W F π l i x| - 4 * max (2 * min (π.e i x) (π.e i x') - W (down x)) 0
      0 < a → a ≤ 2 * min (π.G i x) (W (down x) - l * F.z x) := fun p => by
    have pos := (p.trans_le (sub_le_self _ (mul_nonneg zero_le_four (le_max_right ..)))).trans_le (less _)
    have ne : π.w i x ≠ 0 := fun z => by simp [beyond, Term.first, z] at pos
    obtain ⟨-, le, on, -⟩ := beyond_le h l i x
    obtain ⟨pV, half, low⟩ := on (pos.trans_le (le.trans (min_le_left ..)))
    have near : 8 * π.e i x ≤ 8 * π.e i x' + W (down x) := by
      linarith [show _ ≤ _ + b (down x) from tube x x' r ne, deep _ pV, mul_le_mul_of_nonneg_right far (F.nonneg x), le.trans (min_le_left ..)]
    have cover : min (π.e i x) (W (down x) - π.e i x) ≤ π.G i x := (h.good i).cover x ne
    replace le := (less _).trans le
    generalize |R⁻¹ * _| = a, point (V ∘ down) coord x - _ = d, π.e i x = e, π.e i x' = e', l * F.z x = y, W (down x) = w, π.G i x = G at p le half low near cover
    clear * - p le half low near cover; grind
  simp only [map_mul, show ∀ (φ : Y → P × ℝ) u, back R φ (X u) = X (R⁻¹ • u ∘ Inert.of ∘ φ) from fun _ _ => MvPolynomial.rename_X ..]
  refine (main l fit (by positivity) (by positivity) pη.le norm (e₁.of_le two_pos fun y => rim (x := .of (ρ y)) (x' := .of (σ y)) (.inl (moved.takes y)))
    (e₂.of_le two_pos fun y => by rw [min_comm (π.e i _), ← (same y).2.2]; exact rim (x := .of (σ y)) (x' := .of (ρ y)) (.inr (moved.takes y)))
    ((form N le n₁).of_le (r := 8) (by simp) fun y p => ?_)).mono (by grw [← small, show B * N⁻¹ ≤ η from slow]; apply le_of_eq; ring)
  obtain ⟨⟨p, k⟩, -, le, on, -⟩ := And.intro (lt_min_iff.1 p) (beyond_le h l i (.of (σ y)))
  replace p := p.trans_le ((less _).trans (le.trans (min_le_left ..)))
  have : 2 * F.z (.of (ρ y)) ≤ W (ρ y).1 := by
    rw [← ez, ← (same y).2.2]; linarith [show _ ≤ 2 * (W (σ y).1 - _) from (on p).2.2, mul_le_mul_of_nonneg_right two (F.nonneg (.of (σ y)))]
  refine (min_le_right ..).trans ?_
  clear * - k this; grind only [= max_def]

end Slope

open Slope in
set_option maxHeartbeats 800000 in
theorem Stock.isSloped {r Det full} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m r Det full)
    (steady : (Steady.Moves leaf.L N fun x => (pr (down x)).chain) ∧ Steady.Rounds leaf.L π F.H ∧ F.z = leaf.L.z) (wide : (2 : ℝ) • V ∘ down + F.z ≤ V')
    (frozen : ∀ j, ∃ l ≥ j, IsFrozen l V' (W ∘ down) (point (V ∘ down) coord) π (Freezes (m := m) leaf.A leaf.ω) ((ζ.pull down).poly (point (V ∘ down) coord) j))
    (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) (deep : ∀ p, 0 < V p → 16 * b p ≤ W p)
    (drift : ∀ i, ∀ η > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → IsPlaceComparison F.z (b ∘ down) (π.e i) (π.w i) (π.Θ i) (Takes (pr ∘ down) g) η) :
    ζ.IsSloped pr V W (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ := fun R one ε pε => by
  obtain ⟨S, pS, total⟩ := h.sound.exists_sum q
  have two : 1 ≤ R + 1 := by linarith
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε ((R + 1) ^ (m + 1 + 1) * slopeBoundConstant₂ F * (S + 5))
  obtain ⟨J, tail⟩ := (h.sound.summable q).vanishing (Iic_mem_nhds pη)
  filter_upwards [eventually_ge_atTop 1, J.eventually_all.2 fun i _ => eventually_beyond h steady same drift deep i (show 0 < (i + 2) ^ q * η by positivity)] with N₀ big first
  filter_upwards [eventually_green h.frames leaf steady h.sound wide same pη, J.eventually_all.2 first] with g green first mem Y _ ρ σ r s moved
  replace moved : Moved pr g ρ σ := ⟨r, s, (moved · |>.1), (moved · |>.2)⟩
  choose L late c G eq formula freezes using frozen
  have lim := tendsto_atTop_mono late tendsto_id
  replace green := (lim.eventually (green mem)).mono fun j k => eventually_inf_principal.1 (k (eq j) (freezes j) moved _ two)
  have each {φ : Y → _} (s : Pulls φ) := (h.op_line s).and <| (eventually_nef (Y := whole Y) (s (Pulls.of (h.frames.dom _ (.inl rfl)).convex))).and <|
    eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun i => (eventually_div (Submodule.smul_mem _ (R + 1)⁻¹ ((Pulls.of.comp s).div (first_div h l i).1))).and
      (eventually_div (Submodule.smul_mem _ (R + 1)⁻¹ ((Pulls.of.comp s).div (first_div h l i).2)))
  filter_upwards [eventually_rich_atTop_swap green, each r, each s, eventually_inf_principal.1 ((J.eventually_all.2 fun i m => first i m mem moved _ two).and (eventually_countable_forall.2 fun i =>
    (paired_left two (normOn_back h.frames r (h.sound.bounded i))).and (paired_right two (normOn_back h.frames s (h.sound.bounded i))))),
    eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun i => (Set.toFinite {ρ, σ}).eventually_all.2 fun φ mem =>
      eventually_slants (κ := κ) (v := (R + 1)⁻¹ • Slope.beyond V W F π l i ∘ Inert.of ∘ φ) (Z := W ∘ Prod.fst ∘ ρ ⊔ 0)
        (Submodule.smul_mem _ _ ((Pulls.of.comp (show Pulls φ by obtain rfl | rfl := mem <;> assumption)).div (sub_mem (first_div h l i).1 (first_div h l i).2)))
        (sup_div ((Pulls.of.comp r).div h.sound.band.dW) (zero_mem _)) one_pos fun y => (abs_mul ..).trans_le <|
          mul_le_mul ((abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ two)) ((((beyond_le h l i _).2.1.trans (min_le_left ..)).trans (beyond_le h l i _).1.2).trans_eq
            (by obtain rfl | rfl := mem; exacts [rfl, congrArg (max · 0) (same _ _ (moved.takes y).2).2.2])) (abs_nonneg _) zero_le_one]
    with T green ⟨e₁, n₁, d₁⟩ ⟨e₂, n₂, d₂⟩ all crude fit N' le nef
  obtain ⟨⟨a₁, b₁⟩, a₂, b₂⟩ := And.intro (nef ρ (.inl rfl)) (nef σ (.inr rfl))
  have above {φ} (n : (Z' ∘ Inert.of) ∘ φ ∈ T.Nef) (a : R • T.H - (F.H ∘ Inert.of) ∘ φ ∈ T.Nef) (b : T.H - N' • (Z' ∘ Inert.of) ∘ φ ∈ T.Nef) :
      (R + 1) • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ φ ∈ T.Nef := by convert add_mem (add_mem a b) (T.Nef.smul_mem (sub_nonneg.2 (big.trans le)) n) using 1; ext; dsimp; ring
  have both := And.intro fit (And.intro (above n₁ a₁ b₁) (above n₂ a₂ b₂))
  obtain ⟨first, norm⟩ := all both
  filter_upwards [green, lim.eventually (J.eventually_all.2 fun i m => first i m N' le b₁ b₂)] with j green first
  have sum := (green both).add ((IsBoundedBySlope.sum (s := range (2 * L j + 5) ∩ J) fun i m => (first i (mem_inter.1 m).2).smul (π.c i)).add
    (IsBoundedBySlope.sum (s := range (2 * L j + 5) \ J) fun i _ => (((crude (L j) i ρ (.inl rfl) fit (by positivity) (normThin_of_top (norm i).1)).sub
      (crude (L j) i σ (.inr rfl) fit (by positivity) (normThin_of_top (norm i).2))).congr le_rfl
        (ξ := back (R + 1) ρ (X (Slope.beyond V W F π (L j) i) * π.Θ i) - back (R + 1) σ (X (Slope.beyond V W F π (L j) i) * π.Θ i)) (by simp [back])).smul (π.c i)))
  rw [sum_inter_add_sum_sdiff] at sum
  refine Eventually.mono (sum.mono (b := 3 * η + (S * η + η * 2)) (add_le_add le_rfl (add_le_add ?_ ?_))) fun δ k χ M test => ?_
  · simp only [← mul_assoc]; grw [← sum_mul, total]
  · simp only [one_mul, ← mul_two, ← mul_assoc]; grw [← sum_mul, Set.mem_Iic.1 (tail _ sdiff_disjoint)]
  have split {φ : Y → P × ℝ} (d : ∀ i, (R + 1)⁻¹ • (patch π i).first (point (V ∘ down) coord) ∘ Inert.of ∘ φ ∈ T.Div ∧
      (R + 1)⁻¹ • (patch π i).first (trim F.z (W ∘ down) (point (V ∘ down) coord) (L j)) ∘ Inert.of ∘ φ ∈ T.Div) :
      (Weighted.push ⟨T, R + 1, two⟩ φ).sheaves.op ((ζ.pull down).poly (point (V ∘ down) coord) j) χ M =
        T.op (back (R + 1) φ (Norm.poly (c j) (G j))) χ M + ∑ i ∈ range (2 * L j + 5), π.c i * T.op (back (R + 1) φ (X (Slope.beyond V W F π (L j) i) * π.Θ i)) χ M := by
    rw [Push.op_eq, back_eq (h.mem j), formula j, eq j, sub_add_eq_add_sub, add_sub_assoc]
    simp only [Patches.upto, map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => (mul_sub ..).symm.trans (congrArg _ ?_))
    simp only [Patches.cycle, map_mul (back _ _), show ∀ u, back (R + 1) φ (X u) = X ((R + 1)⁻¹ • u ∘ Inert.of ∘ φ) from fun _ => MvPolynomial.rename_X ..]
    exact (op_X_sub_mul test (d i).1 (d i).2 _ M).symm.trans (congrArg (fun u => T.op (X u * _) χ M) (smul_sub ..).symm)
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, e₁ j two M test, e₂ j two M test, ← mul_sub, abs_mul, abs_of_pos (by positivity), split (d₁ _), split (d₂ _)]
  refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg abs ?_) (k χ M test)) (by positivity)).trans ?_
  · simp only [map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    ring
  have := slope_nonneg (T := T) (δ := δ) (M := M) (z := W ∘ Prod.fst ∘ ρ ⊔ 0); have dim := fit.rules.const.trans h.frames.dim.symm
  grw [← small, slopeBoundConstant, slopeBoundConstant₂, show T.price 1 = fee F from (Near.exists_bound _).choose_spec.2 T dim, Objects.cost, dim, mul_one]; apply le_of_eq; ring

open NumberField in
theorem TubeFamily.IsBand.patches_isPlaceComparison [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {A : TubeFamily N pr ε} {o ψ} (band : A.IsBand o ψ V) (h : A.Drift) (f i) : ∀ η > 0, ∀ᶠ g in 𝓝 1,
    g ∈ Grand.linearGL n → IsPlaceComparison (fun x => (pr (down x)).chain.z) ((fun p => (pr p).chain.zp A.d₀) ∘ down) ((band.patches f).e i) ((band.patches f).w i) ((band.patches f).Θ i)
      (Takes (pr ∘ down) g) η := fun η p => (h f i η p).mono fun g k mem => by
  rw [show (band.patches f).Θ i = rename (· ∘ down) ((A.patches f).Θ i) by
    simp only [IsBand.patches, TubeFamily.patches, Copy.Copies.patches, polyOf_pull pulls_down A.u, MvPolynomial.rename_rename]; rfl]
  refine ⟨(k mem).tube.imp fun _ k p q => k (down p) (down q), fun {p q} => (k mem).weight (p := down p) (q := down q), fun v => ?_,
    (k mem).both.imp fun _ k p q => k (down p) (down q)⟩
  classical obtain ⟨u, j, rfl⟩ := MvPolynomial.mem_vars_rename _ _ v
  obtain ⟨v, unit, le⟩ := (k mem).form j
  exact ⟨v ∘ down, ⟨_, Submodule.mem_sup_left ⟨v, unit, rfl⟩, rfl⟩, fun p q => le (down p) (down q)⟩

end FormsAsCovers.Summit.Exact
