import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.CurveTowers.O (eventually_not_pow_dvd_add_pow_mul exists_continuous_character_separating_finset exists_eq_mul_pow_of_pow_dvd_sub)
open ProPGrothendieck.CurveTowers.F (derivation_act_comm)
open AbsoluteGrothendieck.L0 (Qb)
theorem ordinaryDiscAuxiliaryLemma_of_zerosMoveWithClass (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (sh : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) (eq : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance) (hz : ProPGrothendieck.CurveTowers.A.P.OrdinaryZerosMoveWithClass) (n7 : ProPGrothendieck.CurveTowers.A.P.N7) : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscAuxiliaryLemma := by
  intro p _ Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3 N l ⟨lc, W, s, z, H⟩
  replace pt := pt p Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3
  replace eq := eq p Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3 N
  choose ρ ρ0 C hz using fun i => hz p Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3 _ _ l _ lc (H i).1
  choose r r0 sh using fun i => sh p Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3 _ _ (H i).1.1
  choose A n7 using fun i => n7 p Y T v D x a1 a2 a3 a4 a5 ζ O b1 b2 b3 _ _ (H i).1.1
  choose σ s1 s2 κ s3 s4 using fun q : {q : _ × _ // q.1 ≠ q.2} => ((H q.1.1).2 q.1.2).2 q.2
  obtain ⟨e₀, ec, e0⟩ := exists_continuous_character_separating_finset _ _ s4 Finset.univ
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have t := tendsto_pow_atTop_atTop_of_one_lt p1
  obtain ⟨c, hc⟩ := (eventually_all.2 fun i => t.eventually_ge_atTop (C i * p ^ A i)).exists
  obtain ⟨m, ⟨m1, m2, m3⟩, m4⟩ := (((tendsto_add_atTop_nat c).eventually ((eventually_all.2 hz).and ((eventually_all.2 fun i => eventually_all.2 fun j => (t.const_div_atTop (C i)).eventually_lt_const (ρ0 j)).and
    (eventually_all.2 fun i => (t.const_div_atTop (C i)).eventually_lt_const (r0 i))))).and
    (eventually_all.2 fun q => eventually_not_pow_dvd_add_pow_mul (A := toAdd (l (κ q q.1.1)) - toAdd (l (κ q q.1.2))) (.inr (e0 q (Finset.mem_univ q))) c)).exists
  refine ⟨l * e₀ ^ p ^ (m + c), 2 * (m + c), lc.mul (ec.pow _), fun e d h => ?_⟩
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at h
  obtain ⟨f, fc, ef⟩ := exists_eq_mul_pow_of_pow_dvd_sub d lc (k := m + c) fun y => by
    simpa [← sub_sub] using ((pow_dvd_pow _ (by omega)).trans (h y)).add (dvd_mul_right ((p : ℤ_[p]) ^ (m + c)) (toAdd (e₀ y)))
  choose u u1 u2 u3 u4 using fun i => m1 i f fc
  rw [← ef] at u3 u4
  have tr : ∀ i k, ∀ τ ∈ OrdinaryTowerAutomorphisms T v N, ∀ q : O.toSubgroup, τ '' OrdinaryDiscRegularFunctions T x (W i) = OrdinaryDiscRegularFunctions T x (W k) → MovesPointTo T x (W i) τ (z i) (z k ∘ T.af q) → ∃ q' : O.toSubgroup, MovesPointTo T x (W i) τ (u i) (u k ∘ T.af q') := by
    intro i k τ tz q tw tm
    obtain ⟨g, g1, -⟩ := id tm
    have E := fun y => (eq _ _ g τ tz (H i).1.1 g1).2 _ _ y (H k).1.1 tw
    obtain ⟨⟨w, w1, w2⟩, w3⟩ := E _ (u1 i).2.1
    obtain ⟨w4, w5⟩ := ((E _ (u1 i).1).2 _ tm fun c => (congrArg (z k) (T.lin.1 q c)).trans ((u1 k).1.1 c)).2.2 _ _ (u1 i).2.1 w2
    have sk : ∀ d, T.af d (s k) = s k := (tower_mem_fixedField_top_iff T _).1 (H k).1.1.2.2.1
    simp only [Function.comp, sk] at w4
    have nb : LiesOnSameSheet T D x (W k) (s k) O (z k) w := ⟨(u1 k).1, w1, fun a a6 a7 => by
      have := (w5 _ (sh i _ (u1 i).1).1 ((u2 i).trans_lt (m3 i)) (u1 i)).2.2 a a6 a7
      have j : ∀ n, T.af q ((fun b => D b / D (s k))^[n] a) = (fun b => D b / D (s k))^[n] a := fun n => by
        induction n with
        | zero => exact (tower_mem_fixedField_iff T _ _).1 a7 _ q.2
        | succ n i => rw [Function.iterate_succ_apply', map_div₀, ← derivation_act_comm T D fun a o => (b1.1.2.2.2.2 a o).1, ← derivation_act_comm T D fun a o => (b1.1.2.2.2.2 a o).1, i, sk]
      simpa only [ty, Function.comp, sk, j] using this⟩
    have := u4 k w nb (w4.trans_lt ((u2 i).trans_lt (m2 i k))) ((w3 _ w2 w1.1).2.1 e d (u3 i))
    obtain ⟨y, y1, y2⟩ := (((pt _ _ (H k).1.1).2.2.2 _ (u1 k).2.1).2.2 w w1).2 fun a a6 a7 => (this ▸ nb.2.2 a a6 a7).unique ((u1 k).2.2 a a6 a7)
    obtain ⟨g, g1, g2⟩ := w2
    exact ⟨⟨y, y1⟩, g, g1, fun a o => (y2 _ (tw.le ⟨a, o, rfl⟩)).symm.trans (g2 a o)⟩
  refine ⟨d, W, s, u, fun i => ⟨u3 i, fun k => ⟨?_, fun n => ?_⟩⟩⟩
  · obtain ⟨τ, tz, q, tw, tm⟩ := ((H i).2 k).1
    exact ⟨τ, tz, (tr i k τ tz q tw tm).imp fun _ o => ⟨tw, o⟩⟩
  let q : {q : _ × _ // q.1 ≠ q.2} := ⟨(i, k), n⟩
  choose μ hμ using fun j => tr j j _ (s1 q) _ (s3 q j).1 (s3 q j).2
  refine ⟨_, s1 q, s2 q, μ, fun j => ⟨(s3 q j).1, hμ j⟩, fun o => m4 q ?_⟩
  have K : ∀ j, (p : ℤ_[p]) ^ (2 * m) ∣ toAdd (e (μ j)) - (toAdd (l (κ q j)) + p ^ (m + c) * toAdd (e₀ (κ q j))) := fun j => by
    have b : ‖u j (s j) - z j (s j)‖ * p ^ (m + A j) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (u2 j) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_one (by positivity), pow_add, pow_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hc j) (by positivity)
    have g := fun l lc => n7 j N l _ _ m _ _ _ (s1 q) lc (u1 j) b (s3 q j).1 (s3 q j).2 (hμ j)
    convert (((pow_dvd_pow _ (by omega)).trans (h (μ j))).add ((g l lc).2 (H j).1)).add (two_mul m ▸ pow_add (p : ℤ_[p]) m m ▸ mul_dvd_mul (pow_dvd_pow _ (m.le_add_right c)) (g e₀ ec).1) using 1
    ring
  convert (K k).sub (K i) using 1
  rw [o]; ring
end ProPGrothendieck.CurveTowers.A.P
