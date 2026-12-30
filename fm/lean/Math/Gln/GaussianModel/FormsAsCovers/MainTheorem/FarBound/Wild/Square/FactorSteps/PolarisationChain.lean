import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.PolarisationChange

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open RamanujanBound RamanujanBound.Axes Transport Filter Topology Set
open Long (HasModulus₂ Caps IsUnder)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Fibres.Polytope (smallRankExponent)
open Fibres.Polytope.Broad (Root root_nonneg)
open Robustness Robustness.Hodge Robustness.InteriorAlongRays Polytopes

theorem exists_concave {ω : ℝ → ℝ} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {B : ℝ} (B0 : 0 < B) : ∃ r : Root, ∃ k ≥ 1, ∀ θ ∈ Ioc (0 : ℝ) 1, min (ω θ) B ≤ k * r.f θ := by
  have : Nonempty (Ioc (0 : ℝ) 1) := ⟨1, one_pos, le_rfl⟩
  let g (x : ℝ) := ⨆ θ : Ioc (0 : ℝ) 1, min |ω θ| B * min 1 (x / θ)
  have low (x : ℝ) (θ : Ioc (0 : ℝ) 1) : min |ω θ| B * min 1 (x / θ) ≤ g x := le_ciSup (f := fun θ : Ioc (0 : ℝ) 1 => min |ω θ| B * min 1 (x / θ))
    ⟨B, forall_mem_range.2 fun _ => (mul_le_of_le_one_right (by positivity) (min_le_left ..)).trans (min_le_right ..)⟩ θ
  have g0 {x} (z : 0 ≤ x) : 0 ≤ g x := (low x ⟨1, one_pos, le_rfl⟩).trans' (by dsimp only; positivity)
  have mul {x K : ℝ} (one : 1 ≤ K) : g (K * x) ≤ K * g x := ciSup_le fun θ => by
    grw [← low x θ, mul_left_comm, mul_min_of_nonneg _ _ (zero_le_one.trans one), mul_div_assoc, mul_one]; gcongr
  have := g0 zero_le_one
  refine ⟨⟨fun x => (g x + x) / (g 1 + 1), div_self (by positivity), fun {x} z l => (le_div_iff₀ (by positivity)).2 ?_, fun {x y} _ l => ?_,
    fun _ one => by grw [mul one]; apply le_of_eq; ring, ?_⟩, g 1 + 1, by linarith, fun θ m => ?_⟩
  · obtain rfl | z := z.eq_or_lt; · simpa using g0 le_rfl
    have := mul (x := x) ((one_le_inv₀ z).2 l)
    rw [inv_mul_cancel₀ z.ne', le_inv_mul_iff₀ z] at this; linarith
  · gcongr; exact ciSup_le fun θ => (low y θ).trans' (by have := θ.2.1; gcongr)
  · suffices Tendsto g (𝓝[>] 0) (𝓝 0) by simpa using (this.add (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const (g 1 + 1)
    refine tendsto_order.2 ⟨fun a l => eventually_nhdsWithin_of_forall fun _ z => l.trans_le (g0 (le_of_lt z)), fun ε z => ?_⟩
    obtain ⟨δ, p : 0 < δ, small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (lim.abs.eventually_le_const (u := ε / 2) (by simpa))
    filter_upwards [Ioc_mem_nhdsGT (show 0 < ε / 2 / B * δ by positivity)] with x ⟨x0, le⟩
    refine (half_lt_self z).trans_le' (ciSup_le fun ⟨θ, θ0, _⟩ => ?_)
    obtain l | l := le_total θ δ
    · exact (mul_le_of_le_one_right (by positivity) (min_le_left ..)).trans (min_le_of_left_le (small ⟨θ0, l⟩))
    dsimp only
    grw [min_le_right _ B, min_le_right, ← l, le]; apply le_of_eq; field_simp
  rw [mul_div_cancel₀ _ (by positivity)]
  grw [← low θ ⟨θ, m⟩, div_self m.1.ne', ← le_abs_self]; simpa using m.1.le

variable {P P₀ : Type} [Divisors P] {d r d₀ : ℕ} {X : Summit.Model P d}

theorem BoundOn.mono {H} {t D u u' ρ Q} {h : Deg H} {k M a : ℝ} (b : BoundOn X t D h u ρ (M * k) a Q) (k0 : 0 ≤ k) (M1 : 1 ≤ M) (le : u ≤ M • u') :
    BoundOn X t D h u' ρ k a Q :=
  fun v under l _ _ _ fine firm => b v under (le.trans ((smul_le_smul_of_nonneg_left l (zero_le_one.trans M1)).trans (mul_smul ..).ge)) fine
    (firm.mono fun _ i => mul_le_mul_of_nonneg_right (le_mul_of_one_le_left k0 M1) (root_nonneg ρ i.1.le))

variable [NeZero d] [Grand.HasField r] [NeZero r] [Graph.Meets d₀ P₀] {X₁ : Summit.Model P d} {X₀ Y₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain r} {pr : P → P₀}

set_option maxHeartbeats 800000 in
theorem exists_chain (h : IsShtukas X₀ χ) (Θ : Thetas r) (f : X₀.Hom X (· ∘ pr)) (h₁ : IsShtukas Y₀ χ) (f₁ : Y₀.Hom X₁ (· ∘ pr)) {M G m K c : ℝ} (M0 : 0 < M) (low : Low χ M majorant)
    (wide : smallRankExponent d + 1 ≤ G) (m0 : 0 ≤ m) (K1 : 1 ≤ K) (c1 : 1 ≤ c) : ∃ C ≥ 1, ∀ δ > 0, ∃ l ∈ Ioc 0 δ, ∀ᶠ j in atTop,
    ∀ {H} {S : Fixed d H} (T : Sides S) {V : Deg H} {y β}, S.G = G → X₁ ∈ S.models → X ∈ S.models →
    T.A.1 = majorant ∘ pr → (∀ X : Summit.Model P d, X.Negligible S.B.1 (legs χ ∘ pr)) → (∀ k, Θ.div χ j k ∘ pr ⊔ 0 ∈ Deg H) → IsConvex (S.U.1 - majorant) → S.U.1 + T.R.1 ≤ m • majorant →
      y ∈ Ioc (0 : ℝ) 1 → V.1 = Θ.Q χ j ∘ pr + y • S.U.1 + T.R.1 → Implies S (fun _ => T.Holds X₁ ((2⁻¹ : ℝ) • V) (2⁻¹ * ⌈2 * S.N ·⌉₊) true β root)
        (T.HoldsOn X (IsEven (l • T.R.1) δ) (K • V) (K * ⌈2 * S.N ·⌉₊) false β) c →
        Implies S (fun _ => T.Holds X₁ S.U S.N true β root) (T.Holds X S.U S.N false β) C := by
  obtain ⟨L, L0, most⟩ : ∃ L ≥ (0 : ℝ), ∀ j, X.AtMost (legs χ ∘ pr) (Θ.Q χ j ∘ pr) (L • majorant) := by
    obtain ⟨j, late⟩ := (h.eventually_atMost_add_smul_div Θ one_pos).exists
    obtain ⟨L, size⟩ := (f.isPull.convex (Θ.isHull h.units j).convex).exists_size
    exact ⟨2 * L, mul_nonneg zero_le_two size.nonneg, fun i => ((late 0 i).pull f).trans (.of_le (fun _ => legs_nonneg χ _) fun p => by
      have : Θ.Q χ j (pr p) ≤ L * majorant p := le_of_abs_le (size p)
      change Θ.Q χ j (pr p) + 1 * Θ.Q χ j (pr p) ≤ 2 * L * majorant p; linarith)⟩
  obtain ⟨⟨c₁, o₁, first⟩, ⟨c₂, o₂, hodge⟩, ⟨c₃, o₃, short⟩, ⟨c₄, o₄, second⟩, c₅, o₅, half⟩ := And.intro (exists_omit X₁ m0 wide) <| And.intro (exists_polytope h₁ Θ f₁ M0 low (Summit.Near.isBig_majorant _) wide) <|
    And.intro (exists_shorter X K1) (And.intro (exists_omit X (add_nonneg L0 m0) wide) (exists_shorter X (K := 4) (by norm_num)))
  obtain ⟨c₆, o₆, halve⟩ := exists_shorter X₁ one_le_two
  obtain ⟨c₇, o₇, even⟩ := exists_even X (wide.trans_lt' (by positivity))
  have o := cost_one_le_constant d 1
  refine ⟨c₅ * c₄ * cost d 1 * c₃ * c₇ * c * c₆ * c₂ * c₁ * cost d 1, by repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le,
    fun δ δ0 => (even δ δ0).imp fun l => .imp_right fun even => hodge.mono fun j hodge H S T V y β eq slow fast own base deg round small ⟨y0, y1⟩ val step => ?_⟩
  have cQ : IsConvex (Θ.Q χ j ∘ pr) := f.isPull.convex (Θ.isHull h.units j).convex
  obtain ⟨aU, U0⟩ := S.ample X
  have cU : IsConvex S.U.1 := aU.nef
  have rest : IsAmple (X.self.all.rich H) (V - T.R) :=
    add_sub_cancel (y • S.U) (V - T.R) ▸ (aU.smul y0).add (convex_of (v := (V - T.R - y • S.U).1) cQ (by push_cast; rw [val]; module))
  have am : IsAmple (X.self.all.rich H) V := sub_add_cancel V T.R ▸ rest.add T.rest.1
  have V0 : 0 ≤ V.1 := val ▸ add_nonneg (add_nonneg (fun _ => Θ.Q_nonneg χ j _) (smul_nonneg y0.le U0)) T.rest.2
  have ceil : ∀ᶠ i in S.l, S.N i ≤ 2⁻¹ * ⌈2 * S.N i⌉₊ ∧ 2⁻¹ * ⌈2 * S.N i⌉₊ ≤ 2 * S.N i := (S.top.eventually_ge_atTop 1).mono fun i l =>
    ⟨by linarith only [Nat.le_ceil (2 * S.N i)], by linarith only [Nat.ceil_le_two_mul (a := 2 * S.N i) (by linarith only [l])]⟩
  replace halve := (halve T (V := (2⁻¹ : ℝ) • V) (α := true) (β := β) (am.smul (by norm_num)) (smul_nonneg (by norm_num) V0) ⟨_, ceil⟩).const root
  simp only [smul_inv_smul₀ (two_ne_zero' ℝ), mul_inv_cancel_left₀ (two_ne_zero' ℝ)] at halve
  replace ceil : ∀ᶠ i in S.l, S.N i ≤ ⌈2 * S.N i⌉₊ ∧ ⌈2 * S.N i⌉₊ ≤ 4 * S.N i := ceil.mono fun _ ⟨a, b⟩ => by constructor <;> linarith only [a, b]
  replace even := even T (V := K • V) (n := (K * ⌈2 * S.N ·⌉₊)) (α := false) (β := β) eq fast
    ((by module : V - T.R + (K - 1) • V = K • V - T.R) ▸ rest.add (convex_smul am.nef (sub_nonneg.2 K1))) (smul_nonneg (zero_le_one.trans K1) V0)
    ⟨K * 4, ceil.mono fun _ h => ⟨h.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) K1), by dsimp only; grw [h.2, mul_assoc]⟩⟩
  have self : S.Near S.N := ⟨1, by simp⟩
  exact (T.more (X := X₁) (V' := V + T.A + S.U) aU U0 self (convex_of (convex_add (u := V.1) am.nef T.own.1)) (ceil.mono fun _ => And.left) |>.const root).trans
    ((first T eq slow (am.add T.own.1) (add_nonneg V0 T.own.2) ⟨_, ceil⟩ (T.covers.imp fun _ => .imp_right fun k =>
      convex_of (convex_add k.1 (convex_add cQ (convex_smul cU y0.le))) (by push_cast; rw [val]; module)) cU U0 (.of_le S.base.2 (le_of_add_le_of_nonneg_left small T.rest.2)) |>.const root).trans
    ((hodge T eq slow own (base _) deg am V0 ⟨_, ceil⟩ (convex_of (convex_add (convex_smul cU y0.le) T.rest.1) (by rw [val]; module))).trans
    (halve.trans (step.trans (even.trans ((short T am V0 ⟨_, ceil⟩).trans
    ((T.more (V' := (4 : ℝ) • S.U + V) am V0 ⟨_, ceil⟩ (convex_of (convex_smul cU zero_le_four)) (ceil.mono fun _ => And.right)).trans
    ((second T eq fast (aU.smul four_pos) (smul_nonneg zero_le_four U0) ⟨4, ceil.mono fun _ h => ⟨h.1.trans h.2, le_rfl⟩⟩ ⟨0, le_rfl, convex_of (convex_add round (convex_smul cU zero_le_three))⟩ am.nef V0 (by
      rw [val, add_assoc, add_smul]
      exact ((most j).base (base _) (fun _ => legs_nonneg χ _) S.base.2).add (.of_le S.base.2 ((add_le_add (smul_le_of_le_one_left U0 y1) le_rfl).trans small)))).trans
    (half T aU U0 self) o₄) o) o₃) o₇) c1) o₆) o₂) o₁) o

end FormsAsCovers.Summit.Far.WingBlurStep
