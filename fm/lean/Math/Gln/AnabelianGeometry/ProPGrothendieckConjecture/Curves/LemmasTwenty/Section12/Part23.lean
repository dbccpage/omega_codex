import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.CurveTowers.O (eventually_not_pow_dvd_add_pow_mul exists_eq_mul_pow_of_pow_dvd_sub)
open ProPGrothendieck.CurveTowers.F (derivation_act_comm)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_continuous_separating_finset {p : ℕ} [Fact p.Prime] {G I : Type} [Group G] [TopologicalSpace G] (𝓛 : Subgroup (G →* Multiplicative ℤ_[p])) (a b : I → G) (h : ∀ i, ∃ e ∈ 𝓛, Continuous e ∧ e (a i) ≠ e (b i)) (s : Finset I) :
    ∃ e ∈ 𝓛, Continuous e ∧ ∀ i ∈ s, toAdd (e (a i)) - toAdd (e (b i)) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, continuous_const, by simp⟩
  | insert j s _ ih =>
    obtain ⟨e, me, c, u⟩ := ih
    obtain ⟨f, mf, d, w⟩ := h j
    obtain ⟨m, o⟩ := (((insert j s).eventually_all).2 fun i n => eventually_not_pow_dvd_add_pow_mul (A := toAdd (e (a i)) - toAdd (e (b i))) (B := toAdd (f (a i)) - toAdd (f (b i)))
      ((Finset.mem_insert.1 n).symm.imp (u i) fun r : i = j => by rw [r]; exact sub_ne_zero.2 w) 0).exists
    refine ⟨e * f ^ p ^ m, mul_mem me (pow_mem mf _), c.mul (d.pow _), fun i n z => o i n ?_⟩
    convert dvd_zero _
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at z
    linear_combination z
theorem localDiscAuxiliaryLemma_of (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) (sh : ProPGrothendieck.CurveTowers.T.L.LocalSheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.T.L.LocalPoleRemovalLemma) (_ : ProPGrothendieck.CurveTowers.T.L.LocalKummerRootsExist) (eq : ProPGrothendieck.CurveTowers.T.L.LocalDiscEquivariance) (hz : ProPGrothendieck.CurveTowers.T.L.LocalZerosMoveWithClass) (n7 : ProPGrothendieck.CurveTowers.T.L.N7) : ProPGrothendieck.CurveTowers.T.L.LocalDiscAuxiliaryLemma := by
  intro p _ Y T v D x ζ O a2 a3 b1 a5 b2 hin b3 N B 𝓛 l ml ⟨lc, W, s, z, H⟩
  replace pt := pt p Y T v D x ζ O a2 a3 b1 a5 b2 hin b3
  replace eq := eq p Y T v D x ζ O a2 a3 b1 a5 b2 hin b3 N
  choose ρ ρ0 C hz using fun i => hz p Y T v D x ζ O a2 a3 b1 a5 b2 hin b3 _ _ l _ lc (H i).1.2
  choose r r0 sh using fun i => sh p Y T v D x ζ O a2 a3 b1 a5 b2 hin b3 _ _ (H i).1.2.1
  choose A n7 using fun i => n7 p Y T v D x ζ O a2 a3 b1 a5 b2 hin b3 _ _ (H i).1.2.1
  choose σ s1 s2 κ s3 s4 using fun q : {q : _ × _ // q.1 ≠ q.2} => ((H q.1.1).2 q.1.2).2 q.2
  obtain ⟨e₀, m0, ec, e0⟩ := exists_continuous_separating_finset 𝓛 _ _ s4 Finset.univ
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have t := tendsto_pow_atTop_atTop_of_one_lt p1
  obtain ⟨c, hc⟩ := (eventually_all.2 fun i => t.eventually_ge_atTop (C i * p ^ A i)).exists
  obtain ⟨m, ⟨m1, m2, m3⟩, m4⟩ := (((tendsto_add_atTop_nat c).eventually ((eventually_all.2 hz).and ((eventually_all.2 fun i => eventually_all.2 fun j => (t.const_div_atTop (C i)).eventually_lt_const (ρ0 j)).and
    (eventually_all.2 fun i => (t.const_div_atTop (C i)).eventually_lt_const (r0 i))))).and
    (eventually_all.2 fun q => eventually_not_pow_dvd_add_pow_mul (A := toAdd (l (κ q q.1.1)) - toAdd (l (κ q q.1.2))) (.inr (e0 q (Finset.mem_univ q))) c)).exists
  refine ⟨l * e₀ ^ p ^ (m + c), mul_mem ml (pow_mem m0 _), 2 * (m + c), lc.mul (ec.pow _), fun e d h => ?_⟩
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at h
  obtain ⟨f, fc, ef⟩ := exists_eq_mul_pow_of_pow_dvd_sub d lc (k := m + c) fun y => by
    simpa [← sub_sub] using ((pow_dvd_pow _ (by omega)).trans (h y)).add (dvd_mul_right ((p : ℤ_[p]) ^ (m + c)) (toAdd (e₀ y)))
  choose u u1 u2 u3 u4 using fun i => m1 i f fc
  rw [← ef] at u3 u4
  have tr : ∀ i k, ∀ τ ∈ LocalTowerAutomorphisms T v N, ∀ q : O.toSubgroup, τ '' LocalDiscRegularFunctions T (W i) = LocalDiscRegularFunctions T (W k) → MovesLocalPointTo T (W i) τ (z i) (z k ∘ T.af q) → ∃ q' : O.toSubgroup, MovesLocalPointTo T (W i) τ (u i) (u k ∘ T.af q') := by
    intro i k τ tz q tw tm
    obtain ⟨g, g1, -⟩ := id tm
    have E := fun y => (eq _ _ g τ tz (H i).1.2.1 g1).2 _ _ y (H k).1.2.1 tw
    obtain ⟨⟨w, w1, w2⟩, w3⟩ := E _ (u1 i).2.1
    obtain ⟨w4, w5⟩ := ((E _ (u1 i).1).2 _ tm fun c => (congrArg (z k) (T.lin.1 q c)).trans ((u1 k).1.1 c)).2.2 _ _ (u1 i).2.1 w2
    have sk : ∀ d, T.af d (s k) = s k := (section12_lemma24 T _).1 (H k).1.2.1.1.2.1.1
    simp only [Function.comp, sk] at w4
    have nb : LiesOnSameLocalSheet T D (W k) (s k) O (z k) w := ⟨(u1 k).1, w1, fun a a6 a7 => by
      have := (w5 _ (sh i _ (u1 i).1).1 ((u2 i).trans_lt (m3 i)) (u1 i)).2.2 a a6 a7
      have j : ∀ n, T.af q ((fun b => D b / D (s k))^[n] a) = (fun b => D b / D (s k))^[n] a := fun n => by
        induction n with
        | zero => exact (section12_lemma19 T _ _).1 a7 _ q.2
        | succ n i => rw [Function.iterate_succ_apply', map_div₀, ← section12_lemma6 T D fun a o => (b1.2.2.2.2 a o).1, ← section12_lemma6 T D fun a o => (b1.2.2.2.2 a o).1, i, sk]
      simpa only [ty, Function.comp, sk, j] using this⟩
    have := u4 k w nb (w4.trans_lt ((u2 i).trans_lt (m2 i k))) ((w3 _ w2 w1.1).2.1 e d (u3 i))
    obtain ⟨y, y1, y2⟩ := (((pt _ _ (H k).1.2.1).2.2.2 _ (u1 k).2.1).2.2 w w1).2 fun a a6 a7 => (this ▸ nb.2.2 a a6 a7).unique ((u1 k).2.2 a a6 a7)
    obtain ⟨g, g1, g2⟩ := w2
    exact ⟨⟨y, y1⟩, g, g1, fun a o => (y2 _ (tw.le ⟨a, o, rfl⟩)).symm.trans (g2 a o)⟩
  refine ⟨d, W, s, u, fun i => ⟨⟨(H i).1.1, u3 i⟩, fun k => ⟨?_, fun n => ?_⟩⟩⟩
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
    convert (((pow_dvd_pow _ (by omega)).trans (h (μ j))).add ((g l lc).2 (H j).1.2)).add (two_mul m ▸ pow_add (p : ℤ_[p]) m m ▸ mul_dvd_mul (pow_dvd_pow _ (m.le_add_right c)) (g e₀ ec).1) using 1
    ring
  convert (K k).sub (K i) using 1
  rw [o]; ring
end ProPGrothendieck.CurveTowers.T.L
