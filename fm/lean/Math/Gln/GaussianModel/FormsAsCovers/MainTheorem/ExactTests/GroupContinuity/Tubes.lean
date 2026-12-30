import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.FinitePlaceTimes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.TubeEdges

namespace FormsAsCovers.Summit.Exact
open Grand Grand.Limit Real Set Filter Topology NumberField FormsAsCovers.Infinity
open FormsAsCovers.Graph hiding seen
open FormsAsCovers.Near.Copy hiding exists_tube exists_tubes eventually_periods
open FormsAsCovers.Infinity.True.Tubes (IsThin IsTrue)
open FormsAsCovers.Tests.Flat (IsUnits Label std seen)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds OnTube)
open Patch (rho)
open Pole (IsGood IsUnder cutOff eventually_unique legs_det isQuaternion_det)

variable {n j N d : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n} {i : 𝓞 (Fld n)}

def Timed.HasTimes {t l ε δ W D e} (T : TrueTube pr t l N ε δ W D e) : Prop := ∀ p, 0 < e p → (view (pr p).chain 1).z = 0 →
  Starts (view (pr p).chain 1) (T.g p) (T.ξ p) ∧ T.η p = -T.ξ p - Tube.duration (seen (view (pr p).chain 1) (T.g p))

structure HasExactFiniteSlotValues [NeZero n] (K : Patch.Complexify n (frank n)) {t l ε δ W D} (T : Tubes j N d pr W D ε δ t l) (u : Thom.Slot (frank n) → (whole (Many n P j)).Div) : Prop where
  times : Timed.HasTimes T.data
  small (a) : ∃ c, ∀ q, |(u (.inr a)).1 q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)
  edge (q) : 0 < T.e q → OnTube K t l (view (q.pair pr).chain 1) ε 1 (max (T.e q) (W q.2)) (W q.2) (0 < T.data.m q)

namespace Timed

section
variable [IsGauss (Fld n)] (hi : i * i = -1) (two : fdeg n = 2) (U : IsUnits fun p => view (pr p).chain 1)
include hi two U

set_option maxHeartbeats 600000 in
theorem exists_tube [NeZero n] {K t l} (bases : IsBases i K t l) {η : ℝ} (pη : 0 < η) (good : ∀ p, IsGood η (pr p)) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ N ≠ 0, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0, ∃ (C : ℝ) (F : P → ℝ), Finds N (fun p => view (pr p).chain 1) (ε / 2) δ C d F ∧
      ∀ W, IsDivisor W → IsQuarter pr N d M W → ∀ D, IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → ∃ T : TrueTube pr t l N ε δ W D (cutOff F W),
        HasTimes T ∧ IsThin pr ε W (cutOff F W) T.m ∧ ∀ p, 0 < cutOff F W p → OnTube K t l (view (pr p).chain 1) ε 1 (max (cutOff F W p) (W p)) (W p) (0 < T.m p) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨_, on⟩ := bases.onTube hi two pη
  obtain ⟨r, pos, leaf⟩ := Patch.exists_leaf K
  obtain ⟨G, L, dG, duration⟩ := exists_duration hi two U pη
  filter_upwards [on, duration, eventually_periods U bases.pair isWhole, eventually_unique U, Ioc_mem_nhdsGT pos] with ε on duration tube unique ⟨pε, lε⟩ N nN
  have half := half_le_self pε.le
  have : NeZero N := ⟨nN⟩
  obtain ⟨δ, pδ, d, nd, C, F, finds⟩ := Deep.exists_finds N U (half_pos pε)
  have : NeZero d := ⟨nd⟩
  obtain ⟨M, pM, lC, lδ⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (C + L)).and (eventually_ge_atTop (L - log δ)))).exists
  refine ⟨δ, pδ, d, nd, M, pM, C, F, finds, fun W dW under D dD pD le => ?_⟩
  have dF : IsDivisor F := finds.dominated
  obtain ⟨R, dR, eR⟩ : ∃ R : P → ℝ, IsDivisor R ∧ ∀ p, R p = M * (pr p).chain.z + (pr p).chain.zp N + (pr p).chain.zp d :=
    ⟨_, (((convex_view U).isDivisor.const_mul M).add (U.isConvex_zp₂ N).isDivisor).add (U.isConvex_zp₂ d).isDivisor, by simp [Tube.view_zParameter]⟩
  have pos p := And.intro ((pr p).chain.fibreWeight_nonneg N) ((pr p).chain.fibreWeight_nonneg d)
  have pR p : 0 ≤ R p := by linarith [eR p, pos p, mul_nonneg pM (pr p).chain.z_nonneg]
  replace under p : IsUnder (pr p).det (4 * W p + R p) := eR p ▸ under p
  have key p (q : 0 < cutOff F W p) : ∃ g A B E, Sits (view (pr p).chain 1) ε g A B E ∧ F p ≤ E ∧ Labelled (view (pr p).chain 1) N (ε / 2) (cutOff F W p) g ∧
      (n * dist g std ≤ δ → E + L * (pr p).chain.z - R p ≤ max (F p) 0) := by
    obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using q
    have low : cutOff F W p ≤ F p := by clear * - lt pW; grind [cutOff]
    obtain z | z := (view (pr p).chain 1).z_nonneg.eq_or_lt'
    · obtain ⟨g, d, s, acc, le⟩ := finds.sharp z (pW.trans lt)
      refine ⟨_, _, _, _, .sharp z (d.trans half) s, le.trans (sub_le_self _ (Chain.fibreWeight_nonneg ..)), .sharp z d s acc (low.trans le), fun l =>
        le_of_eq_of_le ?_ (finds.le_sharp z (l.trans' (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 NeZero.one_le))) s acc)⟩
      simp [eR, Tube.view_z.symm.trans z, sub_sub]
    obtain ⟨b, h, cells, le⟩ := finds.blurred z (by
      simp only [Tube.view_z, Patch.view_one_mirror_z] at z ⊢
      obtain z' | z' := le_or_gt (pr p).chain.mirror.z 0
      · linarith
      simpa only [legs_det] using ((under p).pole (isQuaternion_det hi two z z').1 (by linarith [pR p])).2) (pW.trans lt)
    refine ⟨_, _, _, _, .blurred (h.mono half), by rwa [mul_neg], .blurred h cells (low.trans le), fun l => ?_⟩
    simp only [Tube.view_z, eR] at z ⊢
    obtain big | small := le_total δ (Patch.rho b)
    · exact le_max_of_le_right (by nlinarith [pos p, log_le_log pδ big])
    have := finds.le_of_blurredBall (b := b) ⟨h.1, fun i => l.trans' ?_, small⟩ cells
    · simp only [Tube.view_z] at this; exact le_max_of_le_left (by nlinarith [pos p])
    have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 NeZero.one_le
    rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ (dist (Deep.labelOf b) std ^ 2) fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (by rw [Finset.card_fin, nsmul_eq_mul, mul_pow]; gcongr; nlinarith)
    refine le_of_eq_of_le ?_ ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist (Deep.labelOf b) std i))
    simp [Deep.labelOf, std, Real.dist_eq, BallForms.pos, Pi.single_apply]
  obtain ⟨m, dm, em⟩ : ∃ m, IsDivisor m ∧ ∀ p, m p = max (2 * W p + R p - G p) 0 := ⟨_, (((dW.const_mul 2).add dR).sub dG).max .zero, fun _ => rfl⟩
  have edge p (q : 0 < cutOff F W p) : OnTube K t l (view (pr p).chain 1) ε 1 (max (cutOff F W p) (W p)) (W p) (0 < m p) := by
    obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using q
    obtain ⟨_, _, _, E, s, le, -⟩ := key p q
    exact (on (good p) s).2 (under p) (by clear * - le lt pW; grind [cutOff]) pW.le fun pos => by
      linarith [(duration (good p) s).1, (lt_max_iff.1 (em p ▸ pos)).resolve_right (lt_irrefl _)]
  obtain ⟨g, ξ, η, a, b, A, tube, finite, starts, sits, infinite⟩ := tube
    1 one_pos W D (isWhole.div.2 dD) (cutOff F W) (isWhole.div.2 (by unfold cutOff; fun_prop)) m (isWhole.div.2 dm) pD (fun _ => le_max_right ..)
    (fun _ => by simp [em]) le ⟨3, by simp, fun p => by simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, em]; clear * -; grind [cutOff]⟩ edge
  obtain ⟨g', same, off⟩ : ∃ g' : P → Label n, (∀ p, 0 < cutOff F W p → g' p = g p) ∧ ∀ p, n * dist (g' p) std ≤ δ → 0 < cutOff F W p :=
    ⟨fun p => if 0 < cutOff F W p then g p else (fun _ _ => 2 * δ) + std, by simp +contextual, fun p l => by_contra fun no => by
      simp only [no, ite_false, dist_eq_norm, add_sub_cancel_right, pi_norm_const, norm_of_nonneg (mul_pos two_pos pδ).le] at l
      nlinarith [Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := n))]⟩
  have close p (q : 0 < cutOff F W p) (deep : A * (pr p).chain.z < W p) : |η p - (-ξ - G) p| ≤ |2 * A + L| * (pr p).chain.z := by
    obtain ⟨_, _, E, s, le⟩ := sits p q
    rw [Tube.view_z] at le
    replace le := abs_le.1 (le deep); have := duration (good p) s
    exact le_trans (abs_le.2 ⟨by dsimp; linarith, by dsimp; linarith⟩) (mul_le_mul_of_nonneg_right (le_abs_self _) (Chain.z_nonneg _))
  have flat {S T : Set P} {u v : P → ℝ} (h : (whole P).FlatOn S u) (e : ∀ p ∈ T, p ∈ S ∧ v p = u p) : (whole P).FlatOn T v :=
    ⟨h.1.imp fun _ => .imp_right fun h p m => (e p m).2.trans (h (e p m).1), h.2.imp fun _ => .imp_right fun h p m => (congrArg Neg.neg (e p m).2).trans (h (e p m).1)⟩
  simp only [Tube.view_z] at tube infinite
  have thin : IsThin pr ε W (cutOff F W) m := ⟨max L M, fun p b q h => by
    obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using q
    obtain ⟨_, _, _, E, s, le, -⟩ := key p q
    have z := h.1.z_pos; have := duration (good p) (.blurred h)
    rw [Tube.view_z] at z this
    refine ⟨pW, by grw [← le_max_left]; linarith [(duration (good p) s).1], fun pos => ?_⟩
    have pos := (lt_max_iff.1 (em p ▸ pos)).resolve_right (lt_irrefl _)
    rw [eR, Entry.atom_zp_eq_zero_of_z_pos z, Entry.atom_zp_eq_zero_of_z_pos z] at pos
    grw [← le_max_right]; linarith⟩
  refine ⟨⟨g', m, ξ, -ξ - G, a, b, isTube_congr (C := |2 * A + L|) tube tube.edge.left.div (sub_mem (neg_mem tube.edge.left.div) (isWhole.div.2 dG))
    (.of_forall fun _ p _ _ => by simpa using mul_nonneg (abs_nonneg _) (Chain.z_nonneg _)) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop A).mono fun _ l p q deep =>
      close p q (deep.trans_le' (mul_le_mul_of_nonneg_right l (Chain.z_nonneg _)))) same,
    fun p q => let ⟨_, _, _, _, s, _, label, _⟩ := key p q; let ⟨_, _, _, s', _⟩ := sits p q; (same p q).trans (unique s' s).1 ▸ label, fun p l => ⟨off p l, ?_⟩,
    ⟨fun i => flat (finite.left i) fun p m => ⟨m, by rw [same p m.1]⟩, fun i => flat (finite.right i) fun p ⟨m, l⟩ => ⟨⟨m, same p m.1 ▸ l⟩, by
      have := close p m.1
      simp only [Tube.view_z.symm.trans m.2, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [same p m.1, this (show W p < F p ∧ 0 < W p by simpa [cutOff] using m.1).2]⟩⟩, A + |L|, fun p b h => by
      obtain ⟨x, r⟩ := leaf (Boundary.Leaf.isComplex_view hi bases.rot (pr p).fixed (good p).planar (one_mem _)) (h.mono lε)
      have a := abs_le.1 (infinite p b x h r); have e := duration (good p) (.blurred h)
      obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 (Patch.rho_pos h.1).ne'
      rw [Tube.view_z, rho, log_mul z z'] at e
      have := mul_le_mul_of_nonneg_right (le_abs_self L) (pr p).chain.z_nonneg
      simp only [abs_le, Pi.sub_apply, Pi.neg_apply]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith⟩, fun p q z => by
      obtain ⟨_, _, E, s, -⟩ := sits p q
      have e := duration (good p) s
      rw [Tube.view_z.symm.trans z, (sits_sharp s z).2] at e
      dsimp; rw [same p q]
      exact ⟨starts p q z, by linarith⟩, thin, edge⟩
  obtain ⟨_, _, _, E, s, -, -, le⟩ := key p (off p l)
  obtain ⟨_, _, _, s', -⟩ := sits p (off p l)
  obtain rfl := (same p (off p l)).trans (unique s' s).1
  have := (duration (good p) s).2; have le := le l
  rw [em]
  generalize L * (pr p).chain.z = x at this le
  clear * - this le; grind [cutOff]

end

variable [NeZero n] {t l : Fin (frank n) → Fin n → ℤ} {K : Patch.Complexify n (frank n)} [IsGauss (Fld n)] (hi : i * i = -1) (two : fdeg n = 2) (bases : IsBases i K t l)
  (U : IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y) (good : ∀ p, pr p ∈ Pole.good n y)
include hi two bases U py good

theorem exists_tubes : ∃ N₀, ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ N > N₀, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0,
      ∀ W D, IsDivisor W → IsQuarter pr N d M W → IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → ∃ T : Tubes j N d pr W D ε δ t l,
        HasTimes T.data ∧ IsThin (Many.pair pr) ε (W ·.2) T.e T.data.m ∧
          ∀ q, 0 < T.e q → OnTube K t l (view (q.pair pr).chain 1) ε 1 (max (T.e q) (W q.2)) (W q.2) (0 < T.data.m q) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨η, pη, isGood⟩ := Pole.exists_isGood hi two py
  replace good {j} (q : Many n P j) : Pole.IsGood η (q.pair pr) := isGood _ (Pole.mapsTo_good _ _ _ (good q.2))
  refine (exists_weighs K).imp fun N₀ weighs => (Many.isUnits U).mono fun j V => ?_
  filter_upwards [weighs, exists_tube hi two V bases pη good, self_mem_nhdsWithin] with ε weighs tube pε N big
  obtain ⟨δ, pδ, d, nd, M, pM, C, F, finds, tube⟩ := tube N (by omega)
  refine ⟨δ, pδ, d, nd, M, pM, fun W D dW under dD pD le => ?_⟩
  obtain ⟨T, thin⟩ := tube _ (Many.divisor dW) (Many.isQuarter under) _ (Many.divisor dD) (fun _ => pD _) fun _ => le _
  have de := isWhole.div.1 T.tube.div.2
  exact ⟨⟨_, T, ⟨C, F, finds, rfl⟩,
    weighs (W := (W ·.2)) V (fun q => Boundary.Leaf.isComplex_view hi bases.rot (q.pair pr).fixed (good q).planar (one_mem _)) N big de ((Many.divisor dD).min de)
      (fun _ => le_min (pD _) (le_max_right ..)) (fun _ => min_le_right ..) (by simpa only [Tube.view_z] using T.tube.weighs)
      fun q p => ⟨by clear * - p; grind [cutOff], (T.labelled q p).mono (half_le_self (le_of_lt pε))⟩⟩, thin⟩

theorem exists_true : ∀ᶠ N in atTop, ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0,
    ∀ W D, IsConvex (-W) → IsQuarter pr N d M W → IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → ∃ (T : Tubes j N d pr W D ε δ t l) (u : _), IsTrue K T u ∧ HasExactFiniteSlotValues K T u := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨N₀, tubes⟩ := exists_tubes hi two bases U py good
  obtain ⟨N₁, r, pos, thom⟩ := exists_thom hi U bases.rot
  obtain ⟨N₂, r', pos', slots⟩ := exists_slots K hi bases.rot U
  filter_upwards [eventually_gt_atTop N₀, eventually_gt_atTop N₁, eventually_gt_atTop N₂] with N a b c
  filter_upwards [tubes, thom N b, eventually_all.2 (slots N c)] with j tubes thom slots
  filter_upwards [tubes, Ioc_mem_nhdsGT pos, Ioc_mem_nhdsGT pos'] with ε tubes small small'
  obtain ⟨δ, pδ, d, nd, M, pM, tubes⟩ := tubes N a
  refine ⟨δ, pδ, d, nd, M, pM, fun W D concavity under dD pD le => ?_⟩
  obtain ⟨T, times, thin, edge⟩ := tubes W D (concavity.isDivisor.neg.congr (by simp)) under dD pD le
  obtain ⟨u, values, close, -⟩ := thom ε small.2 T
  let v : Thom.Slot (frank n) → (whole (Many n P j)).Div := Sum.elim (u ∘ .inl) fun a =>
    ⟨_, isWhole.div.2 (isDivisor_clip ((Many.convex (n := n) (convex_z U) (le_refl j)).isDivisor.const_mul (2 ^ j)) (isWhole.div.1 (u (.inr a)).2))⟩
  have bound a : ∃ c, ∀ q, |(v (.inr a)).1 q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z) :=
    ⟨2 ^ j, fun q => have := q.1.one_le; have := (pr q.2).chain.z_nonneg; abs_clip_le (by positivity)⟩
  refine ⟨T, v, ⟨thin, fun s h p b x sees => ?_, close, Thom.isThom_thomPoly v bound⟩, times, bound, edge⟩
  obtain s | a := s
  · exact values _ h p b x sees
  have slow := ((slots (.inr a)).choose_spec.2 h p b x ⟨sees.1.mono small'.2, sees.2, sees.3⟩).2
  have z := (pr p).chain.z_nonneg
  have : |(u (.inr a)).1 (h, p)| ≤ 2 ^ j * (h.size ^ j * (pr p).chain.z) := by
    rw [Sum.elim_inr, Pi.zero_apply, sub_zero] at slow
    grw [values _ h p b x sees, abs_mul, slow, abs_of_nonneg z]; apply le_of_eq; ring
  dsimp only [v, Sum.elim_inr, clip]
  rw [min_eq_left (abs_le.1 this).2, max_eq_right (abs_le.1 this).1, values _ h p b x sees]

end FormsAsCovers.Summit.Exact.Timed
