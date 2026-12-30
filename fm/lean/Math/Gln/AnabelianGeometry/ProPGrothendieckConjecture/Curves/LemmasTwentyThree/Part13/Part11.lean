import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part09
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {D D' : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  (na : IsNonarchimedean w) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖)
include na in
theorem c1_e1 {y z : F} (h : w (y - z) < 1) (hy : w y = 1) : w z = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun l => ?_)
  · have := s0_sub na y (y - z)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hy.le h.le)
  · have := na (y - z) z
    rw [sub_add_cancel, hy] at this
    exact this.not_gt (max_lt h l)
include vc in
theorem c1_wp : w (p : F) < 1 := by
  rw [← map_natCast (algebraMap (Qb p) F), vc]
  exact M.norm_prime_lt_one_algClosure
include na vc
theorem normalized_derivation_abv_le {A : Subring F} {φ : A →+* (Qb p)⟦X⟧} {s x : F} {ϖ : Qb p} (e : ϖ • x = s) (d0 : D s ≠ 0) (DL : ∀ a ∈ L, D a ∈ L) (xL : x ∈ L) (fr : ∀ a ∈ L, ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A)
    (der : ∀ a : A, ∃ a' : A, a'.1 * D s = D a.1 ∧ φ a' = CompatibilityTheory.PowerSeries.derivative (Qb p) (φ a)) (gn : ∀ a : A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a))
    (hD : D' = (D x)⁻¹ • D) : D' x = 1 ∧ ∀ a ∈ L, D' a ∈ L ∧ w (D' a) ≤ w a := by
  have dx : D s = algebraMap _ F ϖ * D x := by rw [← e, D.map_smul, Algebra.smul_def]
  have x0 : D x ≠ 0 := fun o => d0 (by rw [dx, o, mul_zero])
  have ap : ∀ a, D' a = (D x)⁻¹ * D a := fun a => by rw [hD]; rfl
  have onA : ∀ a : A, w (D' a.1) ≤ w a.1 := fun a => by
    obtain ⟨a', h1, h2⟩ := der a
    have k : D' a.1 = algebraMap _ F ϖ * a'.1 := by rw [ap, ← h1, dx]; field_simp
    obtain ⟨n, hn⟩ := (gn a').1
    have n1 : ‖((n : Qb p) + 1)‖ ≤ 1 := by exact_mod_cast IsUltrametricDist.norm_natCast_le_one (Qb p) (n + 1)
    rw [k, map_mul, vc, ← hn]
    simp only [h2, coeff_derivative, norm_mul]
    calc ‖ϖ‖ * (‖coeff (n + 1) (φ a)‖ * ‖((n : Qb p) + 1)‖ * ‖ϖ‖ ^ n) = ‖coeff (n + 1) (φ a)‖ * ‖ϖ‖ ^ (n + 1) * ‖((n : Qb p) + 1)‖ := by ring
      _ ≤ ‖coeff (n + 1) (φ a)‖ * ‖ϖ‖ ^ (n + 1) := mul_le_of_le_one_right (by positivity) n1
      _ ≤ w a.1 := (gn a).2 ⟨n + 1, rfl⟩
  refine ⟨by rw [ap, inv_mul_cancel₀ x0], fun a h => ⟨by rw [ap]; exact L.mul_mem (L.inv_mem (DL x xL)) (DL a h), ?_⟩⟩
  obtain ⟨b, bA, b0, eA⟩ := fr a h
  have lb : b * D' a = D' (a * b) - a * D' b := by rw [D'.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have := (congrArg w lb).le.trans (s0_sub na _ _)
  rw [w.map_mul b, w.map_mul a (D' b)] at this
  refine le_of_mul_le_mul_left (this.trans (max_le ((onA ⟨_, eA⟩).trans (by rw [map_mul, mul_comm])) ?_)) (w.pos b0)
  rw [mul_comm (w b)]
  exact mul_le_mul_of_nonneg_left (onA ⟨b, bA⟩) (w.nonneg _)
theorem residueNotPthPower_of_derivation {x : F} (xL : x ∈ L) (wx : w x = 1) (dr : D' x = 1 ∧ ∀ a ∈ L, D' a ∈ L ∧ w (D' a) ≤ w a) : ResidueNotPthPower w L x := by
  refine ⟨xL, wx.le, fun b hb => not_lt.1 fun l => ?_⟩
  have wb : w b ≤ 1 := (pow_le_one_iff_of_nonneg (w.nonneg _) hp.out.ne_zero).1 (by
    have := s0_sub na x (x - b ^ p)
    rw [sub_sub_cancel, map_pow] at this
    exact this.trans (max_le wx.le l.le))
  have h1 := (dr.2 _ (sub_mem xL (pow_mem hb p))).2.trans_lt l
  rw [map_sub, dr.1, D'.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h2 : w ((p : F) * (b ^ (p - 1) * D' b)) < 1 := by
    rw [map_mul, map_mul, map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) (c1_wp vc) (mul_le_one₀ (pow_le_one₀ (w.nonneg _) wb) (w.nonneg _) ((dr.2 b hb).2.trans wb))
  have := na (1 - (p : F) * (b ^ (p - 1) * D' b)) ((p : F) * (b ^ (p - 1) * D' b))
  rw [sub_add_cancel, map_one] at this
  exact this.not_gt (max_lt h1 h2)
end ProPGrothendieck.CurveTowers.W
