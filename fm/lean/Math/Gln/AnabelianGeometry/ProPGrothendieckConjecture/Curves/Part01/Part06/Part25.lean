import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (lipschitz_norm_series_sub_linear_part_le exists_unique_zero_of_approximants)
open AbsoluteGrothendieck.L0 (Qb)
theorem val_deriv_disc_parameter_eq_one (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) : ProPGrothendieck.CurveTowers.A.P.AW fun _ _ _ T v D x _ _ => ∀ W s, IsUnbranchedDiscParameter T v x W s → v (D s) = 1 := by
  intro p _ Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  obtain ⟨-, p2, -, p4⟩ := pt p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  have le := co.1.1 s ((W.valuation_le_one_iff s).1 co.2.2.2.1.le)
  have vs : v s = 1 := le.eq_of_not_lt fun h => by
    have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have p1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
      exact Padic.norm_p_lt_one
    obtain ⟨n, a, b⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg s) h).eventually_lt_const (norm_pos_iff.2 p0)).and (eventually_gt_atTop 0)).exists
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) b
    rw [← e, norm_pow] at a p1
    obtain ⟨z, f, rfl⟩ := p2 c ((pow_lt_one_iff_of_nonneg (norm_nonneg _) b.ne').1 p1)
    exact a.not_ge (pow_le_pow_left₀ (norm_nonneg _) ((p4 z f).1 s ⟨1, one_ne_zero, by
      rw [one_smul]; exact isIntegral_algebraMap (x := (⟨s, Subring.subset_closure co.2.1⟩ : Subring.closure _))⟩) n)
  rw [(((s0_holds p _ v D _ Y.odd na hc x gd.1).2 s co.2.2.1).2.1 le).1 (residueNotPthPower_of_isParameterAt co.1 co.2.2 vs co.2.2), dx, map_one]
theorem formApproximation_exists_and_val_sub_le (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (mx : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (ky : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) : ProPGrothendieck.CurveTowers.A.P.AW fun p _ _ T v D x ζ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → (∀ (l : O →* Multiplicative ℤ_[p]) a r a' r', IsOrdinaryFormApproximation T v D x ζ W s l a r → IsOrdinaryFormApproximation T v D x ζ W s l a' r' → v (a - a') ≤ max r r') ∧
    ∃ C > (0 : ℝ), ∀ e : O →* Multiplicative ℤ_[p], Continuous e → (∀ r > 0, ∃ a, IsOrdinaryFormApproximation T v D x ζ W s e a r ∧ v a ≤ C) ∧
      ∀ l (k : ℕ) a r a' r', IsOrdinaryFormApproximation T v D x ζ W s l a r → IsOrdinaryFormApproximation T v D x ζ W s (l * e ^ p ^ k) a' r' → v (a' - a) ≤ max (max r' r) (C / p ^ k) := by
  intro p _ Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  have ds := val_deriv_disc_parameter_eq_one pt p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  obtain ⟨_, _, C, m1⟩ := mx p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  have k1 := fun m => (ky p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ m).1
  have pp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have u : ∀ a, v a = v (a * D s) := fun a => by rw [map_mul, ds, mul_one]
  refine ⟨fun l a r a' r' ⟨_, _, c, h⟩ ⟨_, _, _, h'⟩ => ?_, max C 1, by positivity, fun e ce => ?_⟩
  · obtain ⟨m, i, j⟩ := (h.and h').exists
    obtain ⟨y, w⟩ := k1 m l c
    rw [u, sub_mul, ← sub_sub_sub_cancel_left _ _ (p ^ m * D y / y), max_comm]
    exact (s0_sub na _ _).trans (max_le_max (j y w).le (i y w).le)
  have ap : ∀ r > 0, ∃ a, IsOrdinaryFormApproximation T v D x ζ W s e a r ∧ v a ≤ max C 1 := fun r r0 => by
    obtain ⟨m, i⟩ := (((tendsto_pow_atTop_atTop_of_one_lt pp).const_div_atTop C).eventually_lt_const r0).exists
    obtain ⟨y, w⟩ := k1 m e ce
    obtain ⟨a, ⟨a1, a2, a3, a4⟩, b, -⟩ := m1 e m y ce w
    exact ⟨a, ⟨a1, a2, a3, a4.mono fun _ h y w => (h y w).trans i⟩, b.trans (le_max_left _ _)⟩
  refine ⟨ap, fun l k a r a' r' ⟨_, _, c, h⟩ ⟨_, _, _, h'⟩ => ?_⟩
  obtain ⟨b, ⟨_, _, _, b1⟩, b2⟩ := ap (max C 1) (by positivity)
  obtain ⟨m, ⟨i, j⟩, o⟩ := ((h.and h').and b1).exists
  obtain ⟨y, w⟩ := k1 m l c
  obtain ⟨y', w'⟩ := k1 m e ce
  have q := j _ (isKummerRoot_mul hζ w (isKummerRoot_pow hζ w' (p ^ k)))
  rw [mul_div_assoc, derivation_mul_div_mul_eq_add D w.1 (pow_ne_zero _ w'.1), g2_dp D w'.1] at q
  have f := (na _ _).trans (max_le (o y' w').le ((u b).ge.trans b2))
  rw [u, show (a' - a) * D s = -(p ^ m * (D y / y + (p ^ k : ℕ) * (D y' / y')) - a' * D s) + (p ^ m * D y / y - a * D s) + p ^ k * (p ^ m * D y' / y' - b * D s + b * D s) by push_cast; ring]
  refine (na _ _).trans (max_le_max ((na _ _).trans (max_le_max (by rw [v.map_neg]; exact q.le) (i y w).le)) ?_)
  rw [map_mul, map_pow, s0_nat hc, Padic.norm_p, inv_pow, inv_mul_eq_div]
  gcongr
theorem ordinaryZerosMoveWithClass_of_kummerRootsExist (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (sh : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (mx : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (ky : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) : ProPGrothendieck.CurveTowers.A.P.OrdinaryZerosMoveWithClass := by
  intro p _ Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s l z cl ⟨co, pz, z1, δ, δ0, r, z2⟩
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  obtain ⟨ρ, ρ0, s1⟩ := sh p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  obtain ⟨sm, C, C0, ap⟩ := formApproximation_exists_and_val_sub_le pt mx ky p Y T v D x auxiliaryFullCondition na hc xm dx ζ O gd hi hζ W s co
  have pp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have sb : ∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ b ∈ OrdinaryDiscRegularFunctions T x W, a - b ∈ OrdinaryDiscRegularFunctions T x W := fun a i b j => (p3 _).2 fun V h => sub_mem ((p3 a).1 i V h) ((p3 b).1 j V h)
  have us : ∀ u, IsOrdinaryDiscPoint T x W u → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ b ∈ OrdinaryDiscRegularFunctions T x W, u a - u b = u (a - b) := fun u h a i b j => by
    rw [sub_eq_iff_eq_add, ← (h.2.1 _ (sb a i b j) b j).1, sub_add_cancel]
  have un : ∀ u, IsOrdinaryDiscPoint T x W u → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ b ∈ OrdinaryDiscRegularFunctions T x W, ‖u a - u b‖ ≤ v (a - b) := fun u h a i b j => by
    rw [us u h a i b j]; exact (p4 u h).1 _ (sb a i b j)
  have t1 : ∀ u a, ty T D s u a 1 = u (D a / D s) := fun u a => by simp [ty]
  have h0 : ∀ a, HasSum (fun n => ty T D s z a n * 0 ^ n) (z a) := fun a => by
    simpa [ty] using hasSum_single (f := fun n => ty T D s z a n * 0 ^ n) 0 fun n h => by simp [h]
  have dd : ∀ u, IsOrdinaryDiscPoint T x W u → ∀ l l' a r a' r', IsOrdinaryFormApproximation T v D x ζ W s (O := O) l a r → IsOrdinaryFormApproximation T v D x ζ W s (O := O) l' a' r' → v (a - a') ≤ δ * ρ / 4 → ‖u (D a / D s) - u (D a' / D s)‖ ≤ δ / 4 :=
    fun u h l l' a r a' r' i j o => by
      have := ((s1 u h).1 _ (sb a i.1 a' j.1) (sub_mem i.2.1 j.2.1) 1).trans o
      rw [t1, map_sub, sub_div, ← us u h _ (p1 a i.1) _ (p1 a' j.1)] at this
      nlinarith
  have mo : ∀ l a r r', r ≤ r' → IsOrdinaryFormApproximation T v D x ζ W s (O := O) l a r → IsOrdinaryFormApproximation T v D x ζ W s l a r' := fun l a r r' h ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, a4.mono fun _ i y w => (i y w).trans_le h⟩
  obtain ⟨a₀, a1, -⟩ := (ap l cl).1 (min r (δ * ρ / 4)) (lt_min (z2 0).1 (by positivity))
  have b1 := (z2 a₀).2 (mo _ _ _ _ (min_le_left _ _) a1)
  replace a1 := mo _ _ _ _ (min_le_right _ _) a1
  have de := derivation_act_comm T D fun a i => (gd.1.2.2.2.2 a i).1
  have df : D a₀ / D s ∈ fx (Qb p) T.af O.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d i => by rw [map_div₀, ← de, ← de, (tower_mem_fixedField_iff T _ _).1 a1.2.1 d i, (tower_mem_fixedField_top_iff T _).1 co.2.2.1]
  have ev : ∀ A B : ℝ, 0 < B → ∀ᶠ η in 𝓝[>] (0 : ℝ), A * η < B := fun A B h => ((continuous_const_mul A).tendsto' 0 0 (mul_zero _)).eventually_lt_const h |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨⟨e1, e2⟩, e3⟩, (e0 : 0 < η)⟩ := ((((ev 1 ρ ρ0).and (ev (C / ρ ^ 2) (δ / 4) (by positivity))).and (ev (v (D a₀ / D s) / ρ) (δ / 4) (by positivity))).and self_mem_nhdsWithin).exists
  rw [one_mul] at e1
  choose! Z nb zs using (s1 z pz).2
  have hs : ∀ c, ‖c‖ ≤ η → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O.toSubgroup → HasSum (fun n => ty T D s z a n * c ^ n) (Z c a) := fun c i a j o => by
    simpa [zs c (i.trans_lt e1)] using (nb c (i.trans_lt e1)).2.2 a j o
  have tk := fun A B (h : 0 < B) => ((tendsto_pow_atTop_atTop_of_one_lt pp).const_div_atTop A).eventually_lt_const h
  refine ⟨η, e0, 6 * C / δ, ((tk (6 * C / δ) η e0).and (tk C (δ * ρ / 4) (by positivity))).mono fun k ⟨k1, k2⟩ e ce => ?_⟩
  have cl' : Continuous (l * e ^ p ^ k :) := cl.mul (ce.pow (p ^ k))
  have cr := (ap e ce).2 l k
  have nr : ∀ u, IsOrdinaryDiscPoint T x W u → ∀ a, IsOrdinaryFormApproximation T v D x ζ W s (l * e ^ p ^ k) a (δ * ρ / 4) → ‖u (D a / D s) - u (D a₀ / D s)‖ ≤ δ / 4 := fun u h a i =>
    dd u h _ _ _ _ _ _ i a1 ((cr _ _ _ _ a1 i).trans (by simp [k2.le]))
  have q : 2 * (3 * (C / p ^ k) / δ) = 6 * C / δ / p ^ k := by ring
  obtain ⟨c, c1, c2, c3⟩ := exists_unique_zero_of_approximants (IsOrdinaryFormApproximation T v D x ζ W s (l * e ^ p ^ k)) Z (norm_pos_iff.1 (δ0.trans_le b1)) (q.trans_le k1.le) e0.le
    (fun c a r a' r' i j o => (un _ (nb c (i.trans_lt e1)).2.1 a j.1 a' o.1).trans (sm _ _ _ _ _ j o))
    (fun r r0 => by
      obtain ⟨a, i, j⟩ := (ap _ cl').1 (min r (δ * ρ / 4)) (lt_min r0 (by positivity))
      refine ⟨a, mo _ _ _ _ (min_le_left _ _) i, fun c d u w => ?_⟩
      have f := lipschitz_norm_series_sub_linear_part_le ρ0 e1.le (fun n => ((s1 z pz).1 a i.1 i.2.1 n).trans j) u w (hs c u a i.1 i.2.1) (hs d w a i.1 i.2.1)
      have g := mul_le_mul_of_nonneg_right (nr z pz a (mo _ _ _ _ (min_le_right _ _) i)) (norm_nonneg (c - d))
      rw [← norm_mul] at g
      have := (norm_add_le _ _).trans (add_le_add f g)
      rw [t1, sub_mul, sub_add_sub_cancel, mul_div_right_comm] at this
      nlinarith [norm_nonneg (c - d)])
    (by
      have o : 0 < C / p ^ k := by positivity
      obtain ⟨a, i, -⟩ := (ap _ cl').1 _ o
      obtain ⟨b, j, -⟩ := (ap _ cl).1 _ o
      refine ⟨a, _, i, ?_⟩
      have f := (un z pz a i.1 b j.1).trans (cr _ _ _ _ j i)
      rw [max_self, max_self] at f
      rw [(hs 0 (by simpa using e0.le) a i.1 i.2.1).unique (h0 a), ← mul_div_assoc, le_div_iff₀ δ0]
      have : ‖z a‖ + C / p ^ k ≤ 3 * (C / p ^ k) := by linarith [norm_le_norm_sub_add (z a) (z b), z1 b _ j]
      nlinarith)
  rw [q] at c1
  have c0 := c1.trans k1.le
  have n := nb c (c0.trans_lt e1)
  have sc := zs c (c0.trans_lt e1)
  refine ⟨Z c, n, by simpa [sc] using c1, ⟨co, n.2.1, c2, δ / 4, by positivity, δ * ρ / 4, fun a => ⟨by positivity, fun i => ?_⟩⟩, fun z' n' i j => ?_⟩
  · have b := (s1 z pz).1 _ (p1 _ a1.1) df
    have f := lipschitz_norm_series_sub_linear_part_le ρ0 le_rfl b (c0.trans e1.le) (by simpa using ρ0.le) (hs c c0 _ (p1 _ a1.1) df) (h0 _)
    have g := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (b 1)) (norm_nonneg c)
    rw [← norm_mul, pow_one] at g
    rw [sub_zero, sq, mul_div_mul_right _ _ ρ0.ne'] at f
    have h := (norm_add_le _ _).trans (add_le_add f g)
    rw [sub_add_cancel] at h
    have o := mul_le_mul_of_nonneg_left c0 (div_nonneg (v.nonneg (D a₀ / D s)) ρ0.le)
    linarith [nr _ n.2.1 a i, norm_le_norm_add_norm_sub (Z c (D a₀ / D s)) (z (D a₀ / D s)), norm_le_norm_add_norm_sub (Z c (D a / D s)) (Z c (D a₀ / D s))]
  · rw [sc, ← c3 _ i.le fun a r h => by rw [(hs _ i.le a h.1 h.2.1).unique (n'.2.2 a h.1 h.2.1)]; exact j.2.2.1 a r h, add_sub_cancel]
end ProPGrothendieck.CurveTowers.A.P
