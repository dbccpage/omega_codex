import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.PatchEdge
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThinStrictTransform

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
open Steady (back)
open Slope (Moved paired paired_le_whole_rich eventually_fit_paired paired_both paired_left paired_right normOn_back)
variable {P : Type} [Divisors P] {n m q : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {z b V W : P → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ} {R η ε : ℝ}
  {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}
variable (h : Stock κ m q z V W ζ t l F Z τ Z' V' π)
include h

theorem Stock.isBand_comp_of_pulls {Y : Type} [Divisors Y] {σ : Y → P × ℝ} (s : Pulls σ) : IsBand (whole Y) (F.z ∘ Inert.of ∘ σ) (W ∘ Prod.fst ∘ σ) :=
  ⟨Pulls.of.comp s h.sound.band.convex, fun _ => F.nonneg _, Pulls.of.comp s h.sound.band.concave⟩

theorem Stock.dom {Y : Type} [Divisors Y] {σ : Y → P × ℝ} (s : Pulls σ) {u} (i : u ∈ ({Z.1, F.z, W ∘ down ⊔ 0, point (V ∘ down) coord} : Set _)) :
    ∀ᶠ T in (whole Y).rich, ∀ {N : ℝ}, 1 ≤ N → T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef → T.Dom N⁻¹ (u ∘ Inert.of ∘ σ) :=
  ((Pulls.of.comp s).dominates (h.frames.dom u i)).eventually.mono fun T k N big nef => k _ (by
    simpa only [smul_sub, inv_smul_smul₀ (one_pos.trans_le big).ne'] using! T.Nef.smul_mem (inv_nonneg.2 (zero_le_one.trans big)) nef)

theorem Stock.patch_label_constant {Y : Type} [Divisors Y] {σ : Y → P × ℝ} (s : Pulls σ) (i) {E} (d : E ∈ (whole Y).Div) (p : 0 ≤ E) : letI t := (patch π i).pull (Inert.of ∘ σ)
    ∃ H ∈ (whole Y).Div, Thaws (F.z ∘ Inert.of ∘ σ) (W ∘ Prod.fst ∘ σ) κ t.e t.f (E ⊓ t.e) H :=
  have up := Pulls.of.comp s; have v := (h.good i).valid.pull up; let ⟨_, dH, k⟩ := (h.fine i).heavy
  exists_freezes κ (h.isBand_comp_of_pulls s) (nearWeighs_part ⟨_, up.div dH, fun w one => up.nearConvex (k w one)⟩ v.3.1 (Space.inf_div d v.3.1) (le_inf p v.1) inf_le_right) (Space.inf_div d v.3.1)
    (v.first d p) (le_inf p v.1)

variable (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) (deep : ∀ p, 2 * V p + 16 * b p ≤ W p)
  (drift : ∀ i, ∀ η > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → IsPlaceComparison F.z (b ∘ down) (π.e i) (π.w i) (π.Θ i) (Takes (pr ∘ down) g) η)
include same deep drift

set_option maxHeartbeats 1600000 in
theorem Stock.eventually_inner (i : ℕ) (one : 1 ≤ R) (pη : 0 < η) : ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ {Y : Type} [Divisors Y] {ρ σ : Y → P × ℝ}, Moved pr g ρ σ →
    letI W := W ∘ Prod.fst ∘ ρ; letI z := F.z ∘ Inert.of ∘ ρ; letI t (φ : Y → P × ℝ) := (patch π i).pull (Inert.of ∘ φ); letI E := (t ρ).inner W (point (V ∘ down) coord ∘ Inert.of ∘ ρ)
    ∀ {J : ℕ → Type} [∀ k, Fintype (J k)] (A : ∀ k, J k → Y → ℝ), (∀ k j, A k j ∈ (whole Y).Div ∧ A k j ≤ W ∧ Narrow W (A k j) (V ∘ Prod.fst ∘ ρ ⊔ -W) (k + 64)⁻¹ ∧
      ∀ b, Narrow W (A k j) ((t ρ).gauge W b) (k + 64)⁻¹ ∧ Narrow W (A k j) ((t σ).gauge W b) (k + 64)⁻¹) → ∀ᶠ T in paired κ ρ σ R F Z', ∀ N ≥ (1 : ℝ),
      T.H - N • (Z' ∘ Inert.of) ∘ ρ ∈ T.Nef → T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ᶠ k in atTop, ∀ j, ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ {χ M},
        T.IsTest (fun _ => True) 1 χ → T.LiesOn (A k j ⊓ (W - (l : ℝ) • z)) M →
          |T.op (X ((t ρ).first E) * back R ρ (π.Θ i)) χ M - T.op (X ((t σ).first E) * back R σ (π.Θ i)) χ M| ≤ η * (N⁻¹ * T.mass M + Near.slope T δ M z) := by
  obtain ⟨⟨a, pa, c, pc, edged⟩, ⟨U, pU, tame⟩, e, form⟩ := And.intro (h.exists_edged i) (And.intro (h.fine i).inner (h.frames.exists_linear (h.sound.bounded i).mem))
  have := local_to_sheaf_const_pos F; have := F.one_le; have pR := inv_pos.2 (one_pos.trans_le one)
  obtain ⟨δ, ⟨pδ, δ₁⟩, -, δ₂⟩ := (Eventually.and (Ioc_mem_nhdsGT (show 0 < (R * (U * F.R) + 1)⁻¹ by positivity)) (Ioc_mem_nhdsGT (show 0 < c * R⁻¹ / 32 by positivity))).exists
  obtain ⟨B, B₁, B₂, B₃⟩ := ((eventually_ge_atTop (fee F * (i + 2) ^ q)).and ((eventually_ge_atTop (a * fee F ^ 2 / δ)).and (eventually_ge_atTop (e * δ⁻¹ * fee F / R)))).exists
  obtain ⟨θ, pθ, small⟩ := exists_pos_mul_lt (half_pos pη) B
  refine (drift i θ pθ).mono fun g drift mem Y _ ρ σ moved J _ A grid => ?_
  obtain ⟨⟨C, tube⟩, r, s, takes, line⟩ := And.intro (drift mem).both moved
  obtain ⟨L, large⟩ := exists_nat_ge (32 * C)
  replace same y := same _ _ (takes y).2
  have ez : F.z ∘ Inert.of ∘ σ = F.z ∘ Inert.of ∘ ρ := by rw [h.frames.fibre]; exact funext (same · |>.1)
  have eW : W ∘ Prod.fst ∘ σ = W ∘ Prod.fst ∘ ρ := funext (same · |>.2.2)
  have band := h.isBand_comp_of_pulls r; have dW := band.dW; have dD := (Pulls.of.comp r).div (Setup.tame_div h.sound.tame); have dE := (Pulls.of.comp r).div (Setup.tame_div (h.fine i).inner)
  have v := (h.good i).valid.pull (Pulls.of.comp r); have v' := (h.good i).valid.pull (Pulls.of.comp s)
  let E := ((patch π i).pull (Inert.of ∘ ρ)).inner (W ∘ Prod.fst ∘ ρ) (point (V ∘ down) coord ∘ Inert.of ∘ ρ)
  have pE : 0 ≤ E := le_inf (fun _ => le_max_right ..) le_sup_right
  obtain ⟨⟨H, dH, f⟩, H', dH', f'⟩ := And.intro (h.patch_label_constant r i (E := E) dE pE) (h.patch_label_constant s i (E := E) dE pE)
  rw [ez, eW] at f'
  have fine (k : ℕ) : (k + 64 : ℝ)⁻¹ ∈ Set.Ioc 0 64⁻¹ := ⟨by positivity, inv_anti₀ (by simp) (by simp)⟩
  have half {k j y} (p : 0 < A k j y) : 2 * point (V ∘ down) coord (.of (ρ y)) ≤ W (ρ y).1 := (h.frames.half _).trans_eq (max_eq_left (p.le.trans ((grid k j).2.1 y)))
  have piece k j := eventually_imp_distrib_left.2 fun (some : ∃ y, 0 < A k j y ∧ 0 < V (ρ y).1) => eventually_piece v v' dW dD (Space.inf_div (grid k j).1 (band.deep L))
    (fun _ => le_max_right ..) pθ.le (fine k) (fun _ => ⟨(h.good i).weight _, (h.good i).weight _⟩) (fun y p => by
      obtain ⟨⟨p, (lt : 0 < W (ρ y).1 - L * F.z (.of (ρ y)))⟩, o, po, pV⟩ := And.intro (lt_min_iff.1 p) some
      have pW : 0 < W (ρ y).1 := p.trans_le ((grid k j).2.1 y)
      have low : -64⁻¹ * W (ρ y).1 < max (V (ρ y).1) (-W (ρ y).1) := (lt_div_iff₀ pW).1 <|
        (neg_le_neg (fine k).2).trans_lt ((abs_lt.1 ((grid k j).2.2.1 p po)).1.trans_le (sub_le_self _ (div_nonneg (le_max_of_le_left pV.le) (po.le.trans ((grid k j).2.1 o)))))
      replace low := (lt_max_iff.1 low).resolve_right (by linarith)
      refine ⟨min_le_of_left_le ((grid k j).2.1 y), half p, fun ne => show |π.e i (.of (ρ y)) - π.e i (.of (σ y))| ≤ W (ρ y).1 / 8 from ?_⟩
      have := mul_le_mul_of_nonneg_right large (F.nonneg (.of (ρ y))); have x : 0 ≤ π.e i (.of (ρ y)) := v.1 y; have x' : 0 ≤ π.e i (.of (σ y)) := v'.1 y
      refine abs_sub_le_iff.2 ⟨x.eq_or_lt.elim (fun _ => by linarith) fun q => ?_, x'.eq_or_lt.elim (fun _ => by linarith) fun q => ?_⟩
      · linarith [show _ ≤ _ + b (ρ y).1 from tube (.of (ρ y)) (.of (σ y)) (.inl (takes y)) ne q, deep (ρ y).1]
      linarith [(show F.z (.of (σ y)) = F.z (.of (ρ y)) from congrFun ez y) ▸ show _ ≤ _ + b (σ y).1 from tube (.of (σ y)) (.of (ρ y)) (.inr (takes y)) ne.symm q, deep (σ y).1, (same y).2.1, (same y).2.2])
    (fun y => (drift mem).weight (takes y)) (fun b => ((grid k j).2.2.2 b).imp (fun n _ _ p q => n (lt_min_iff.1 p).1 (lt_min_iff.1 q).1) fun n _ _ p q => n (lt_min_iff.1 p).1 (lt_min_iff.1 q).1) f f'
  have zero k j {t : Term Y} (v : t.IsValid (m + 1)) Θ := eventually_imp_distrib_left.2 fun (no : ∀ y, 0 < A k j y → V (ρ y).1 ≤ 0) =>
    (Times.of (Θ := Θ) (v.first (D := E) dE pE)).op_eq ((Times.of dD).smul 0) (grid k j).1 fun y p => by
      simp [Term.first, show E y = 0 from (pE y).antisymm' (min_le_of_left_le (max_le (min_le_of_right_le (no y p)) le_rfl)), show 0 ≤ t.e y from v.1 y]
  have inside k j (φ : Y → P × ℝ) (e : W ∘ Prod.fst ∘ φ = W ∘ Prod.fst ∘ ρ) := eventually_imp_distrib_left.2
    fun (on : ∀ y, 0 < (A k j ⊓ (W ∘ Prod.fst ∘ ρ - (L : ℝ) • F.z ∘ Inert.of ∘ ρ)) y → π.w i (.of (φ y)) ≠ 0 ∧ W (ρ y).1 / 16 ≤ min (π.e i (.of (φ y))) (W (ρ y).1 - π.e i (.of (φ y)))) =>
    eventually_inside (E := E) (G := π.G i ∘ Inert.of ∘ φ) (c := c * R⁻¹) dE (Space.inf_div (grid k j).1 (band.deep L)) pE pδ fun y p => by
      have : W (ρ y).1 / 16 ≤ π.G i (.of (φ y)) := (on y p).2.trans ((show W (φ y).1 = W (ρ y).1 from congrFun e y) ▸ (h.good i).cover (.of (φ y)) (on y p).1)
      have : E y / 8 ≤ π.G i (.of (φ y)) := by linarith [half (lt_min_iff.1 p).1, show E y ≤ point (V ∘ down) coord (.of (ρ y)) from min_le_left ..]
      have _ : 0 ≤ E y := pE y
      dsimp only [Function.comp]; grw [← this, δ₂]; linarith
  filter_upwards [eventually_fit_paired, paired_left one ((edged r).and ((normOn_back h.frames r (h.sound.bounded i)).and (h.frames.unit r ((price_eventually_theory_constants_eq F).and (Near.Arch.eventually_dom (F := F) tame pU))))),
    paired_right one ((edged s).and (normOn_back h.frames s (h.sound.bounded i))), paired_both one (form (r := fun p q => Takes (pr ∘ down) g p q ∧ 0 < min (π.e i p) (π.e i q)) θ pθ
      (fun _ v => ((drift mem).form v).imp fun _ => .imp_right fun k p q r => k p q r.1 (lt_min_iff.1 r.2).1 (lt_min_iff.1 r.2).2) Y r s (Space.inf_div v.3.1 v'.3.1) fun y p => ⟨takes y, p⟩),
    paired_le_whole_rich ((h.dom r (u := F.z) (by simp)).and ((h.dom r (u := point (V ∘ down) coord) (by simp)).and ((eventually_div dH).and (eventually_div dH')))),
    paired_le_whole_rich (eventually_countable_forall.2 fun k => eventually_all.2 fun j => (piece k j).and <| ((zero k j v (back R ρ (π.Θ i))).and (zero k j v' (back R σ (π.Θ i)))).and <|
      (inside k j ρ rfl).and (inside k j σ eW))] with T fit ⟨e₁, n₁, ⟨price, dom⟩, _⟩ ⟨e₂, n₂⟩ form ⟨fibre, point, dH, dH'⟩ all N big x y
  replace price : T.price 1 = fee F := price.1
  replace dom : T.Dom δ⁻¹ E := by
    have := (Push.dom.1 dom).smul (abs_of_pos (inv_pos.1 pR)).le
    rw [Slope.map_eq tame.div, smul_inv_smul₀ (inv_pos.1 pR).ne'] at this
    exact this.mono ((lt_add_one _).le.trans (le_inv_of_le_inv₀ pδ δ₁))
  have pN := inv_pos.2 (one_pos.trans_le big)
  obtain ⟨K, d₁, d₂⟩ := ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually ((Sheaves.eventually_dom dH).and (Sheaves.eventually_dom dH'))).exists
  rw [ez, eW] at e₂
  filter_upwards [((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (64 : ℝ)))).const_div_atTop (4 * (K + 1) * (i + 2) ^ q : ℝ)).eventually_le_const (mul_pos (half_pos pη) pN)] with k late j
  obtain ⟨piece, zero, i₁, i₂⟩ := all k j
  by_cases! some : ∃ y, 0 < A k j y ∧ 0 < V (ρ y).1
  swap
  · refine .of_forall fun l => .of_forall fun θ χ M t on => ?_
    grw [zero.1 some t (on.mono fun _ _ => min_le_left ..), zero.2 some t (on.mono fun _ _ => min_le_left ..), ← slope_nonneg, ← T.mass_nonneg M]; simp
  filter_upwards [piece some K fit.rules ((fibre big x).mono (inv_le_one_of_one_le₀ big)) d₁ d₂, e₁ N big x 0 1 one_pos, e₂ N big y 0 1 one_pos, eventually_ge_atTop L] with l piece e₁ e₂ le
  filter_upwards [piece, eventually_scale (inv_pos.1 pR) form, self_mem_nhdsWithin] with d piece form (pd : 0 < d) χ M t on
  have := T.mass_nonneg M; have := slope_nonneg (T := T) (δ := d) (M := M) (z := F.z ∘ Inert.of ∘ ρ)
  have test {Θ} (n : NormOn T (fun _ => True) Θ ((i + 2) ^ q)) : T.IsTest (fun _ => True) ((i + 2) ^ q * 1) (T.op Θ χ) := ⟨thick_top.additive_op t.1 Θ, by positivity, fun m => n t m⟩
  have lies := on.mono (D' := A k j ⊓ (W ∘ Prod.fst ∘ ρ - (L : ℝ) • F.z ∘ Inert.of ∘ ρ) ⊓ (W ∘ Prod.fst ∘ ρ - (l : ℝ) • F.z ∘ Inert.of ∘ ρ)) fun y _ =>
    le_min (min_le_min_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (band.nonneg y)) _)) (min_le_right ..)
  have edge : a * N⁻¹ * T.price 1 ^ 2 / δ * T.mass M ≤ B * (N⁻¹ * T.mass M) := by grw [price, ← B₂]; apply le_of_eq; ring
  simp only [op_mul] at i₁ i₂ ⊢
  refine (piece (B := B * (N⁻¹ * T.mass M)) (s := η / 2 * Near.slope T d M (F.z ∘ Inert.of ∘ ρ)) (test n₁) (test n₂) lies (by positivity)
    (((isTest_of_dom thick_top (test n₁) pN (point big x)).le trivial).trans (by grw [price, ← B₁]; apply le_of_eq; ring))
    (fun c => (i₁ c e₁.1 (by positivity) dom t lies).trans edge) (fun c => (i₂ c e₂.1 (by positivity) dom t lies).trans edge) fun c => ?_).trans
    (by rw [← mul_assoc θ, mul_comm θ]; grw [small]; linear_combination (T.mass M + Near.slope T d M (F.z ∘ Inert.of ∘ ρ)) * late +
      η / 2 * Near.slope T d M (F.z ∘ Inert.of ∘ ρ) * inv_le_one_of_one_le₀ big)
  replace form := form (isTest_of_dom thick_top t (inv_pos.2 pδ) dom) ((lies.mono fun _ _ => min_le_left ..).of_le 16 fun y p => (div_le_iff₀' (by simp)).1 (c y p))
  rw [back_eq (h.sound.bounded i).mem, back_eq (h.sound.bounded i).mem, ← op_mul, mul_comm (_ - _), mul_sub, map_sub, map_mul, map_mul, Slope.map_eq F.dom.div] at form
  refine form.trans ?_
  dsimp only
  grw [← small, ← B₃, price, Near.slope, smul_smul, mul_inv_cancel_right₀ (inv_pos.1 pR).ne', mass_cone_eq pd, abs_of_pos (by positivity)]; apply le_of_eq; field_simp

end FormsAsCovers.Summit.Exact
