import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SlopeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.CommonCutoff

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
open Slope (IsBoundedBySlope)
variable {P : Type} {T : Sheaves P} {z W D E G A v : P → ℝ} {Θ : Tests.Poly P} {a c δ : ℝ} {κ : TheoryConstantsCost}

theorem abs_mul_le_mass {Q χ M} (h : NormOn T Q Θ a) (pa : 0 ≤ a) (pos : 0 ≤ E) (p : 0 < δ) (d : T.Dom δ⁻¹ E) (t : T.IsTest (fun _ => True) 1 χ) (q : T.Eff (δ • E) → Q (T.cone (δ • E) M)) :
    |T.op (X E * Θ) χ M| ≤ a * T.price 1 ^ 2 / δ * T.mass M := by
  have one := (d.smul (abs_of_pos p).le).mono mul_inv_le_one; have e := eff_smul ⟨d.div, pos⟩ p.le
  have : 0 ≤ T.price 1 := pow_nonneg (T.cost_cut_constant_pos le_rfl).le _
  refine le_of_mul_le_mul_left ((abs_mul_le_cone h ⟨d.div, pos⟩ p one t (q e)).trans ?_) p
  grw [mass_cone_le e le_rfl one]; apply le_of_eq; field_simp

variable (z W E) in
def far (l : ℕ) : P → ℝ := E ⊓ (l + 1 : ℝ) • ((W - (l : ℝ) • z) ⊔ 0)

variable [Divisors P]

theorem exists_far (dz : z ∈ (whole P).Div) (dW : W ∈ (whole P).Div) (d : E ∈ (whole P).Div) : ∃ q : ℕ, ∀ᶠ T in (whole P).rich, ∀ᶠ l : ℕ in atTop, T.Dom ((l + 2) ^ q) (far z W E l) := by
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  obtain ⟨M, pM, w, y⟩ := ((eventually_ge_atTop 0).and ((Copy.eventually_domLE (isWhole.div.1 dW)).and (Copy.eventually_domLE (isWhole.div.1 dz)))).exists
  have line : Infinity.True.Grows (fun l : ℕ => l + 2) fun l p => (l + 1) * (l * z p - W p) :=
    Infinity.True.grows_of two (Infinity.Polar.convex_divisor_aux_of_bounded fun R => R * (R * M + M)) fun l =>
      (((y.const_mul l).sub w).const_mul (l + 1)).mono (by rw [abs_of_nonneg (by positivity), Nat.abs_cast]; gcongr <;> simp)
  have all : Infinity.True.Grows (fun l : ℕ => l + 2) (far z W E) := Infinity.True.grows_inf two (Infinity.True.grows_const two (isWhole.div.1 d)) <|
    Eventually.mono (Infinity.True.grows_inf two line (Infinity.True.grows_const two .zero)) fun _ h l => by
      convert (h l).neg using 1; ext; simp [← max_neg_neg, ← mul_neg, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ l + 1 by positivity)]
  obtain ⟨H, h, c⟩ := ((all.eventually two Infinity.Polar.summable_squares).and Infinity.Polar.eventually_convex).exists
  obtain ⟨q, h⟩ := h.exists
  refine ⟨q + 1, ?_⟩
  filter_upwards [eventually_nef (Y := whole P) c, eventually_countable_forall.2 fun l => Space.Dominates.eventually (Y := whole P) ⟨(h l).1, (h l).2⟩] with T nef dom
  obtain ⟨R, big⟩ := T.absorbs nef
  refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop R).mono fun l le => dom l _ ?_
  convert T.Nef.smul_mem (show (0 : ℝ) ≤ (l + 2) ^ q by positivity) (add_mem big (T.Nef.smul_mem (show 0 ≤ l + 2 - R by linarith) T.nef)) using 1
  module

variable (T z W G Θ a c) in
def Edged : Prop := ∀ q : ℕ, ∀ ε > 0, ∀ᶠ l : ℕ in atTop, letI Q M := T.Kills (c • G) M ∧ T.LiesOn (W - (l : ℝ) • z) M;
  NormOn T Q Θ a ∧ NormOn T (fun M => Q M ∧ T.LiesOn z M) Θ (ε / (l + 2) ^ q)

variable (T z D a) in
def Mild (μ : ℕ → Tests.Poly P) : Prop := ∀ ε > 0, ∀ᶠ l in atTop, NormOn T (T.LiesOn z) (μ l) ε ∧ ∀ Z, T.Eff Z → D ≤ Z → IsBoundedBySlope T Z (μ l) a

omit [Divisors P] in
theorem Mild.sub {μ ν b} (h : Mild T z D a μ) (k : Mild T z D b ν) : Mild T z D (a + b) (μ - ν) := fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h =>
  ⟨by simpa using normOn_sub h.1.1 h.2.1 zero_le_one, fun Z e l => (h.1.2 Z e l).sub (h.2.2 Z e l)⟩

theorem eventually_mild (dz : z ∈ (whole P).Div) (dW : W ∈ (whole P).Div) (d : E ∈ (whole P).Div) (pos : 0 ≤ E) (le : ∀ p, E p ≤ 4 * G p) (low : E ≤ D) :
    ∀ᶠ T in (whole P).rich, ∀ {Θ a c}, Fit κ T → 0 ≤ a → 0 < c → Edged T z W G Θ a c → Mild T z D (1 * a / 2) fun l => X (far z W E l) * Θ := by
  obtain ⟨q, dom⟩ := exists_far dz dW d
  filter_upwards [dom] with T dom Θ a c fit pa pc h ε pε
  obtain ⟨δ, pδ, one, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ c / 8 := ⟨_, lt_min one_pos (by positivity), min_le_left _ (c / 8), min_le_right ..⟩
  have : 0 < T.price 1 := pow_pos (T.cost_cut_constant_pos le_rfl) _
  filter_upwards [dom, h q (ε * δ / T.price 1 ^ 2) (by positivity)] with l dom ⟨deep, tiny⟩
  have nonneg : 0 ≤ far z W E l := le_inf pos (smul_nonneg (by positivity) le_sup_right)
  have big : (1 : ℝ) ≤ (l + 2) ^ q := one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)])
  have kills {r M} (p : 0 < r) (less : r ≤ δ) (k : T.Kills ((2 : ℝ) • r • far z W E l) M) : T.Kills (c • G) M ∧ T.LiesOn (W - (l : ℝ) • z) M :=
    ⟨T.kills_mono k fun y _ => by
      have : 0 ≤ far z W E l y := nonneg y
      dsimp; grw [less, small, show far z W E l y ≤ _ from min_le_of_left_le (le y)]; linarith,
    liesOn_sup_zero ▸ (k.liesOn.of_smul.of_smul.mono fun _ _ => min_le_right ..).of_smul (c := l + 1)⟩
  exact ⟨normOn_of_one fun χ t M on => (abs_mul_le_mass (δ := δ / (l + 2) ^ q) tiny (by positivity) nonneg (by positivity) (dom.mono (by rw [inv_div]; exact le_div_self (by positivity) pδ one)) t
      fun e => ⟨kills (by positivity) (div_le_self pδ.le big) (T.kills_cone e M), (thick_liesOn _).cone e on⟩).trans_eq (by field_simp),
    fun Z e top => Slope.NormThin.isBoundedBySlope_of_normThin ⟨2 * δ, by positivity, fun _ _ t _ k => deep t (kills pδ le_rfl (by rwa [smul_smul]))⟩ fit ⟨dom.div, nonneg⟩ e pa one_pos
      fun y => min_le_of_left_le ((low.trans top y).trans (one_mul _).ge)⟩

theorem exists_mild (band : IsBand (whole P) z W) (d : v ∈ (whole P).Div) (dG : G ∈ (whole P).Div) (pG : 0 ≤ G) (le : ∀ p, |v p| ≤ D p) (top : D ≤ W ⊔ 0) (Θ) : ∃ μ : ℕ → _,
    (∀ l : ℕ, ∃ u, Times Θ (μ l) u ∧ ∀ p, (l + 1) * z p < W p → |v p| ≤ 4 * G p → u p = v p) ∧
    ∀ᶠ T in (whole P).rich, ∀ {a c}, Fit κ T → 0 ≤ a → 0 < c → Edged T z W G Θ a c → Mild T z D a μ := by
  have dz := band.dz; have dW := band.dW
  have part {v} (d : v ∈ (whole P).Div) (le : ∀ p, |v p| ≤ D p) := eventually_mild (κ := κ) (G := G) (D := D) (E := (v ⊔ 0) ⊓ (4 : ℝ) • G) dz dW (by divisor)
    (le_inf le_sup_right (smul_nonneg zero_le_four pG)) (fun _ => min_le_right ..) fun p => min_le_of_left_le ((max_le (le_abs_self _) (abs_nonneg _)).trans (le p))
  have eq {v : P → ℝ} {l : ℕ} {p} (deep : (l + 1) * z p < W p) (a : |v p| ≤ 4 * G p) (b : |v p| ≤ D p) : far z W ((v ⊔ 0) ⊓ (4 : ℝ) • G) l p = max (v p) 0 := by
    have low := max_le (le_abs_self (v p)) (abs_nonneg _); have : 0 ≤ z p := band.nonneg p
    refine (min_eq_left (min_le_of_left_le (low.trans (b.trans ((top p).trans (max_le ?_ ?_)))))).trans (min_eq_left (low.trans a)) <;> dsimp
    · grw [← le_max_left]; nlinarith [l.cast_nonneg (α := ℝ)]
    · positivity
  refine ⟨fun l => X (far z W ((v ⊔ 0) ⊓ (4 : ℝ) • G) l) * Θ - X (far z W ((-v ⊔ 0) ⊓ (4 : ℝ) • G) l) * Θ, fun l => ⟨_, .sub (.of (by unfold far; divisor)) (.of (by unfold far; divisor)), fun p deep a => ?_⟩,
    ((part d le).and (part (neg_mem d) (by simpa))).mono fun T h a c fit pa pc e => by simpa using! (h.1 fit pa pc e).sub (h.2 fit pa pc e)⟩
  rw [Pi.sub_apply, eq deep a (le p), eq deep (by simpa) (by simpa using le p)]; exact max_zero_sub_max_neg_zero_eq_self _

theorem eventually_inside (dE : E ∈ (whole P).Div) (dA : A ∈ (whole P).Div) (pos : 0 ≤ E) (pδ : 0 < δ) (on : ∀ p, 0 < A p → 4 * δ * E p ≤ c * G p) :
    ∀ᶠ T in (whole P).rich, ∀ {Θ a F χ M}, NormOn T (fun M => T.Kills (c • G) M ∧ T.LiesOn F M) Θ a → 0 ≤ a → T.Dom δ⁻¹ E → T.IsTest (fun _ => True) 1 χ → T.LiesOn (A ⊓ F) M →
      |T.op (X E * Θ) χ M| ≤ a * T.price 1 ^ 2 / δ * T.mass M := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => (eventually_eff (Submodule.smul_mem _ (n : ℝ) dA)).and
    (eventually_div (show (2 : ℝ) • δ • E ⊓ ((n : ℝ) • A ⊔ 0) ∈ (whole P).Div by divisor))] with T div Θ a F χ M h pa dom t lies
  refine abs_mul_le_mass h pa pos pδ dom t fun e => ?_
  replace lies := (thick_liesOn _).cone e lies
  obtain ⟨n, k⟩ : T.LiesOn A _ := lies.mono fun _ _ => min_le_left ..
  refine ⟨T.kills_mono (T.kills_inf (eff_smul e zero_le_two) (div n).1 (div n).2 (T.kills_cone e M) (T.kills_mono k fun _ _ => by simp)) fun p q => ?_, lies.mono fun _ _ => min_le_right ..⟩
  dsimp at q ⊢
  grw [min_le_left, ← on p (pos_of_mul_pos_right ((lt_max_iff.1 (lt_min_iff.1 (pos_of_mul_pos_right q zero_le_two)).2).resolve_right (lt_irrefl _)) n.cast_nonneg)]; linarith

theorem Stock.exists_edged {m q V ζ t l F Z τ Z' V' π} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (i) : ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {Y : Type} [Divisors Y] {σ : Y → P × ℝ}, Pulls σ →
    ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ N ≥ (1 : ℝ), x.T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ x.T.Nef →
      Edged x.T (F.z ∘ Inert.of ∘ σ) (W ∘ Prod.fst ∘ σ) (π.G i ∘ Inert.of ∘ σ) (Steady.back x.R σ (π.Θ i)) (b * N⁻¹) (c * x.R⁻¹) := by
  have edge := (h.good i).edge
  obtain ⟨⟨b, pb, c, pc, deep⟩, θ, pθ, -, firm⟩ := And.intro edge.deep ((h.frames.data h.sound).exists_eventually_kills_and_firm edge.tame edge.nonneg one_pos)
  refine ⟨b, pb, _, lt_min pc pθ, fun {Y _ σ} s => ?_⟩
  filter_upwards [Slope.isLong h s, eventually_countable_forall.2 fun q => eventually_countable_forall.2 fun n : ℕ =>
    h.frames.late h.sound s (Eventually.and deep (firm.and (edge.infinity q _ (Nat.one_div_pos_of_nat (n := n)))))] with x long all N big nef q ε pε
  obtain ⟨n, small⟩ := exists_nat_one_div_lt pε
  refine (all q n (long N big nef)).mono fun l ⟨deep, firm, tiny⟩ => ?_
  have lies {u M} (d : u ∈ (whole (Up P)).Div) (on : x.T.LiesOn (u ∘ Inert.of ∘ σ) M) : (x.push σ).sheaves.LiesOn u M := by rw [← inert_div d, Push.liesOn_comp]; exact on
  have kills {M r} (k : x.T.Kills ((min c θ * x.R⁻¹) • π.G i ∘ Inert.of ∘ σ) M) (le : min c θ ≤ r) : (x.push σ).sheaves.Kills (r • π.G i) M :=
    True.Wall.kills_smul (show x.T.Kills ((x.push σ).map _) M by rwa [map_smul, Slope.map_eq (Setup.tame_div edge.tame), smul_smul]) edge.nonneg le
  rw [← back_eq (T := x.T) (p := inv_pos.2 (one_pos.trans_le x.one)) edge.mem]
  constructor <;> intro a χ t M on <;> rw [← Push.op_eq]
  · exact deep (Push.isTest.2 t) ⟨kills on.1 (min_le_left ..), lies (h.sound.band.deep l) on.2⟩
  exact NormOn.mono tiny (show _ ≤ ε / (l + 2) ^ q by grw [small.le, inv_le_one_of_one_le₀ big, mul_one]) (Push.isTest.2 t)
    ⟨⟨lies F.dom.div on.2, (firm (kills on.1.1 (min_le_right ..)) fun _ _ _ => id).2⟩, lies (h.sound.band.deep l) on.1.2⟩

end FormsAsCovers.Summit.Exact
