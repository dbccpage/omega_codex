import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.RootIteration
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.condResLow
variable {x y z : LocalCorrespondence.LF}

theorem q_eq (x : LocalCorrespondence.LF) : ((x.q : ℕ) : ℝ) = SymplecticTransfer.qv x.v := rfl

theorem one_lt_q (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by rw [q_eq]; exact SymplecticTransfer.one_lt_residueCard₇ x.v

theorem unif_norm {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  rw [q_eq, SymplecticTransfer.norm_of_val x.v hu, zpow_neg_one]

theorem unif_lt {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ < 1 := by
  rw [unif_norm hu]; exact inv_lt_one_of_one_lt₀ (one_lt_q x)

theorem unif_pos {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : 0 < ‖(ϖ : x.K)‖ := by
  rw [unif_norm hu]; exact inv_pos.2 ((zero_lt_one).trans (one_lt_q x))

theorem le_unif {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {a : x.K} (h : ‖a‖ < 1) : ‖a‖ ≤ ‖(ϖ : x.K)‖ := by
  rw [unif_norm hu, q_eq]; exact (SymplecticTransfer.norm_lt_one_iff a).1 h

theorem transfer (f : y.K →+* z.K) (hf : Continuous f) {ϖ : y.Kˣ} {ϖ' : z.Kˣ} (hu : RamanujanSelberg.Unif y.v ϖ)
    (hu' : RamanujanSelberg.Unif z.v ϖ') (k : ℕ) {a : y.K} (ha : ‖a‖ ≤ ‖(ϖ : y.K)‖ ^ k) : ‖f a‖ ≤ ‖(ϖ' : z.K)‖ ^ k := by
  have hp := unif_pos hu
  set b := a / (ϖ : y.K) ^ k with hb
  have hb1 : ‖b‖ ≤ 1 := by
    rw [hb, norm_div, norm_pow, div_le_one (pow_pos hp k)]; exact ha
  have e : a = (ϖ : y.K) ^ k * b := by
    rw [hb, mul_div_cancel₀]; exact pow_ne_zero _ (Units.ne_zero ϖ)
  have f1 : ‖f b‖ ≤ 1 := ArtinGaloisProofs.UnramifiedTrace.le_one f hf hb1
  have f2 : ‖f (ϖ : y.K)‖ ≤ ‖(ϖ' : z.K)‖ := le_unif hu' (ArtinGaloisProofs.UnramifiedTrace.lt_one f hf (unif_lt hu))
  rw [e, map_mul, map_pow, norm_mul, norm_pow]
  calc ‖f (ϖ : y.K)‖ ^ k * ‖f b‖ ≤ ‖(ϖ' : z.K)‖ ^ k * 1 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) f2 k) f1 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem deep_root {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {d : ℕ} (hd : 0 < d) :
    ∃ c N : ℕ, ∀ n, N ≤ n → ∀ t : x.K, ‖t - 1‖ ≤ ‖(ϖ : x.K)‖ ^ n →
      ∃ s : x.K, s ^ d = t ∧ ‖s - 1‖ ≤ ‖(ϖ : x.K)‖ ^ (n - c) := by
  have hdK : (d : x.K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  set D := ‖(d : x.K)‖ with hD
  have D0 : 0 < D := norm_pos_iff.2 hdK
  have D1 : D ≤ 1 := nat_le_one d
  set p := ‖(ϖ : x.K)‖ with hp
  have p0 : 0 < p := unif_pos hu
  have p1 : p < 1 := unif_lt hu
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one D0 p1
  refine ⟨c, 2 * c + 1, fun n hn t ht => ?_⟩
  have pc0 : 0 < p ^ c := pow_pos p0 c
  have pn : p ^ n ≤ p ^ (2 * c + 1) := pow_le_pow_of_le_one p0.le p1.le hn
  have p2 : p ^ (2 * c + 1) < p ^ c * p ^ c := by
    rw [← pow_add]; exact pow_lt_pow_right_of_lt_one₀ p0 p1 (by omega)
  have pcD : p ^ c * p ^ c ≤ D ^ 2 := by rw [sq]; exact mul_le_mul hc.le hc.le pc0.le D0.le
  set ε := p ^ n with hε
  have ε0 : 0 ≤ ε := by positivity
  set q := ε / D ^ 2 with hq
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hq0 : 0 ≤ q := by positivity
  have hε' : ε ≤ q * D ^ 2 := by rw [hq, div_mul_cancel₀ _ (by positivity)]
  have hr : ε / D ≤ q := by
    rw [hq, div_le_div_iff₀ D0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left D1 (mul_nonneg ε0 D0.le)]
  obtain ⟨s, hs1, hs2⟩ := root_ex hd hdK hq0 hq1 hε' hr ht
  refine ⟨s, hs2, hs1.trans ?_⟩
  rw [div_le_iff₀ D0]
  have e : p ^ n = p ^ (n - c) * p ^ c := by rw [← pow_add]; congr 1; omega
  rw [hε, e]
  exact mul_le_mul_of_nonneg_left hc.le (pow_nonneg p0.le _)

end ArtinGaloisProofs.condResLow
