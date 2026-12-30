import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv
theorem sz_eq {a b : F} (h : v b < v (a + b)) : v a = v (a + b) :=
  le_antisymm (by simpa using st_le hv (le_refl (v (a + b))) ((v.map_neg b).trans_le h.le)) ((le_max_iff.1 (hv a b)).resolve_right h.not_ge)
theorem sz_tay {z h : F} (z1 : v z ≤ 1) (h1 : v h ≤ 1) (i : ℕ) : v ((z + h) ^ i - z ^ i - i * z ^ (i - 1) * h) ≤ v h ^ 2 := by
  obtain ⟨k, e⟩ := Polynomial.powAddExpansion (⟨z, z1⟩ : st_O hv) ⟨h, h1⟩ i
  have := congrArg Subtype.val e
  push_cast at this
  rw [this, show z ^ i + i * z ^ (i - 1) * h + k * h ^ 2 - z ^ i - i * z ^ (i - 1) * h = k * h ^ 2 by ring]
  exact st_mul k.2 (v.map_pow h 2).le
end
theorem sz_of (sl : T.K.SL) : W.SizesInStep := by
  rintro p _ F _ _ v D L p2 hv hc s ζ y w _ σ hσ sm hζ y0 yL hw rfl
  have hp : p.Prime := Fact.out
  have ai := (algebraMap (Qb p) F).injective
  have : CharZero F := charZero_of_injective_algebraMap ai
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have vp : v p = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  have P0 : 0 < v p := vp ▸ inv_pos.2 p0
  have wp : w * p ≤ 1 ↔ w ≤ v p := by rw [vp, ← le_div_iff₀ p0, one_div]
  obtain ⟨g, gL, G, Gm, η, e, G1, o⟩ := kummerNormalForm_of s0_holds p F v D L p2 hv hc s ζ sm hζ _ yL (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := by rintro rfl; simp [hp.ne_zero, y0] at e
  obtain ⟨y, rfl⟩ : ∃ y', y = g * y' := ⟨y / g, by field_simp⟩
  replace y0 := right_ne_zero_of_mul y0
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e
  rw [map_mul, show σ g = g from σ.commutes ⟨g, gL⟩, ← mul_smul_comm, mul_right_inj' g0] at hσ
  rw [show L⟮g * y⟯ = L⟮y⟯ from le_antisymm (adjoin_simple_le_iff.2 (mul_mem (L⟮y⟯.algebraMap_mem ⟨g, gL⟩) (mem_adjoin_simple_self L y)))
    (adjoin_simple_le_iff.2 (by simpa [g0] using mul_mem (inv_mem (L⟮g * y⟯.algebraMap_mem ⟨g, gL⟩)) (mem_adjoin_simple_self L (g * y))))]
  have S0 : 0 < v (D s) := v.pos sm.2.2.2.1
  have sD := sm.2.2.2.2
  have gS : v (D g / g) ≤ v (D s) := by rw [map_div₀, div_le_iff₀' (v.pos g0)]; exact (sD g gL).2
  rw [mul_div_assoc, v.map_mul] at hw
  rw [show D (g * y) / (g * y) = D y / y + D g / g by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp] at hw ⊢
  generalize D g / g = γ at *
  obtain ⟨c1, cp⟩ := abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective ai)
  have lc : v (algebraMap (Qb p) F ζ - 1) = ‖ζ - 1‖ := by rw [← hc, map_sub (algebraMap (Qb p) F), map_one (algebraMap (Qb p) F)]
  have l1 : v (algebraMap (Qb p) F ζ - 1) ≤ 1 := sub_mem (show _ ∈ st_O hv from c1.le) (one_mem _)
  rcases o with rfl | ⟨h1, h2, rd⟩
  · refine ⟨s, sl p F v D L p2 hv hc s ζ G y sm hζ Gm G1 e, fun _ => le_mul_of_one_le_left (by positivity) p1, fun o => (o.not_ge (wp.2 (le_of_mul_le_mul_right (hw ▸ mul_le_mul_of_nonneg_left (st_le hv ?_ gS) P0.le) S0))).elim⟩
    have a := st_bin (p := p) hv v.map_one.le l1
    rw [add_sub_cancel, (hζ.map_of_injective ai).pow_eq_one, one_pow, sub_add_cancel_left, v.map_neg, ← map_one (algebraMap (Qb p) F), ← map_sub, ← map_pow] at a
    replace a : v (algebraMap (Qb p) F ((ζ - 1) ^ p)) ≤ v p := a.trans (mul_le_of_le_one_right P0.le (by rwa [map_sub, map_one]))
    have b := congrArg D e
    rw [map_add, D.map_one_eq_zero, zero_add, D.map_smul, Derivation.leibniz_pow, Algebra.smul_def ((ζ - 1) ^ p), smul_eq_mul, nsmul_eq_mul] at b
    rw [Algebra.smul_def] at e
    generalize algebraMap (Qb p) F ((ζ - 1) ^ p) = t at *
    have d : v (y ^ p) = 1 := by
      have := sz_eq hv (a := y ^ p) (b := -(t * G)) (by
        rw [e, add_neg_cancel_right, v.map_neg, v.map_one, mul_comm]
        exact (st_mul G1 a).trans_lt (vp ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
      rwa [e, add_neg_cancel_right, v.map_one, ← e] at this
    refine le_of_mul_le_mul_left ?_ P0
    rw [← v.map_mul, show p * (D y / y) = t * D G / y ^ p by rw [← b, ← pow_sub_one_mul hp.ne_zero y]; field_simp, map_div₀, d, div_one, v.map_mul]
    exact mul_le_mul a ((sD G Gm).2.trans (mul_le_of_le_one_left S0.le G1)) (v.nonneg _) P0.le
  obtain ⟨-, dG, sG⟩ := (s0_holds p F v D L p2 hv hc s sm).2 G Gm
  have η0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  obtain ⟨z, yz⟩ : ∃ z, y = 1 + η • z := ⟨η⁻¹ • (y - 1), by simp [η0]⟩
  obtain ⟨sz, -, vD, ex⟩ := st_of s0_holds p F v D L p2 hv hc ζ η G y z σ _ _ ⟨hζ, h1, h2, sG rd, e, yz, hσ⟩ rfl rfl
  rw [(dG G1).1 rd] at vD
  have Dy : D y = η • D z := by rw [yz, map_add, D.map_one_eq_zero, zero_add, D.map_smul]
  have ση : σ (algebraMap (Qb p) F η) = algebraMap _ _ η := σ.commutes ⟨_, L.algebraMap_mem η⟩
  simp only [Algebra.smul_def, map_sub (algebraMap (Qb p) F), map_one, ← lc, ← hc η] at yz Dy hσ h1 h2 vD ⊢
  clear e lc η0
  generalize algebraMap (Qb p) F η = t at *
  generalize algebraMap (Qb p) F ζ = c at *
  have e0 : 0 < v t := (v.nonneg _).trans_lt h1
  have t0 := v.pos_iff.1 e0
  have Z0 : 0 < v (D z) := v.pos sz.2.2.2.1
  have z1 : v z ≤ 1 := sz.1.2.1
  have y1 : v y = 1 := by
    rcases h2.eq_or_lt with h | h
    · refine le_antisymm (yz ▸ st_le hv v.map_one.le (st_mul h2 z1)) (le_of_mul_le_mul_right ?_ Z0)
      have := (sz.2.2.2.2 y (mem_adjoin_simple_self L y)).2
      rwa [Dy, v.map_mul, h] at this
    · have := sz_eq hv (a := y) (b := -(t * z)) (by
        rw [yz, add_neg_cancel_right, v.map_neg, v.map_one, mul_comm]
        exact (st_mul z1 le_rfl).trans_lt h)
      rwa [yz, add_neg_cancel_right, v.map_one, ← yz] at this
  have T1 : v (D y / y) = v t * v (D z) := by rw [map_div₀, y1, div_one, Dy, v.map_mul]
  obtain ⟨n, en⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  have pn : p - 1 = n := by omega
  have pw : ∀ x : ℝ, x ^ p = x ^ n * x := fun x => by rw [← pow_succ, ← en]
  rw [pn] at vD cp
  have E0 : 0 < v t ^ n := pow_pos e0 n
  have E1 : v t ^ n ≤ 1 := pow_le_one₀ e0.le h2
  replace vD : v t ^ n * v (D s) = v p * v (D z) := by rw [vD]; field_simp
  replace cp : v p ≤ v (c - 1) := cp.trans (pow_le_of_le_one (v.nonneg _) l1 (by have := hp.two_le; omega))
  refine ⟨z, sz, fun o => ?_, fun o => ?_⟩
  · have a : v (D y / y + γ) ≤ v (D s) := le_of_mul_le_mul_left (hw ▸ mul_le_mul_of_nonneg_right (wp.1 o) S0.le) P0
    have b := st_le hv a ((v.map_neg γ).trans_le gS)
    rw [add_neg_cancel_right, T1] at b
    have d : (v t * v (D z)) ^ n * v (D s) ≤ v (D s) ^ n * v (D s) := by gcongr
    rw [mul_pow, mul_right_comm, vD, vp, mul_assoc, inv_mul_le_iff₀ p0] at d
    rwa [pw, pw, mul_comm]
  have a : v (D s) < v (D y / y + γ) := lt_of_mul_lt_mul_left (hw ▸ mul_lt_mul_of_pos_right (not_le.1 (mt wp.2 o.not_ge)) S0) P0.le
  have T2 := (sz_eq hv (gS.trans_lt a)).symm.trans T1
  obtain rfl : w = v t ^ n * v t := mul_right_cancel₀ S0.ne' (by rw [hw, T2]; linear_combination (-v t) * vD)
  refine ⟨by rw [T2, mul_pow, pw (v t)], fun a m => ?_⟩
  obtain ⟨⟨b, ea, hb⟩, -⟩ := ex a m
  have σz : σ z = z + (c - 1) * y / t := by
    have : 1 + t * σ z = c * y := by rw [← hσ, yz, map_add, map_one, map_mul, ση]
    field_simp
    linear_combination this + yz
  have vh : v ((c - 1) * y / t) = v (c - 1) / v t := by rw [map_div₀, v.map_mul, y1, mul_one]
  have A0 := v.nonneg a
  have k1 := st_sum hv Finset.univ (fun i => (b i).1 * ((z + (c - 1) * y / t) ^ i.1 - z ^ i.1 - i.1 * z ^ (i.1 - 1) * ((c - 1) * y / t))) (r := v a * (v (c - 1) / v t) ^ 2) (by positivity) fun i _ =>
    (v.map_mul _ _).trans_le (mul_le_mul (hb i) (vh ▸ sz_tay hv z1 (vh ▸ (div_le_one e0).2 h1.le) _) (v.nonneg _) A0)
  have k2 := st_sum hv Finset.univ (fun i => i.1 * z ^ (i.1 - 1) * (b i).1) A0 fun i _ => st_mul (st_mul (st_nat hv _) (st_p1 z1 _)) (hb i)
  have k3 := st_sum hv Finset.univ (fun i => z ^ i.1 * D (b i).1) (r := v a * v (D s)) (by positivity) fun i _ => st_mul (st_p1 z1 _) ((sD _ (b i).2).2.trans (mul_le_mul_of_nonneg_right (hb i) S0.le))
  have q1 : σ a - a = ∑ i, (b i).1 * ((z + (c - 1) * y / t) ^ i.1 - z ^ i.1 - i.1 * z ^ (i.1 - 1) * ((c - 1) * y / t)) + (∑ i, i.1 * z ^ (i.1 - 1) * (b i).1) * ((c - 1) * y / t) := by
    conv_lhs => rw [ea, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, show σ (b i) = b i from σ.commutes _, map_pow, σz]; ring
  have q2 : D a = (∑ i, i.1 * z ^ (i.1 - 1) * (b i).1) * D z + ∑ i, z ^ i.1 * D (b i).1 := by
    conv_lhs => rw [ea, map_sum]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Derivation.leibniz_pow, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul]; ring
  rw [q1, q2]
  generalize ∑ i, (b i).1 * ((z + (c - 1) * y / t) ^ i.1 - z ^ i.1 - i.1 * z ^ (i.1 - 1) * ((c - 1) * y / t)) = r₁, ∑ i, i.1 * z ^ (i.1 - 1) * (b i).1 = r₂, ∑ i, z ^ i.1 * D (b i).1 = r₃ at k1 k2 k3 ⊢
  have T0 : D y / y + γ ≠ 0 := v.pos_iff.1 (T2 ▸ mul_pos e0 Z0)
  rw [show r₁ + r₂ * ((c - 1) * y / t) - (c - 1) * (r₂ * D z + r₃) / (D y / y + γ) = r₁ + (c - 1) * (y * (r₂ * γ) + -t * r₃) / (t * (D y / y + γ)) by
    generalize hT : D y / y + γ = U at T0
    obtain rfl : γ = U - t * D z / y := by rw [← hT, Dy]; ring
    field_simp
    ring, ← le_div_iff₀ (by positivity)]
  have l0 := v.nonneg (c - 1)
  refine st_le hv (k1.trans ?_) ?_
  · rw [div_pow, ← mul_div_assoc, mul_comm]
    gcongr
    exact mul_le_of_le_one_left e0.le E1
  have k4 := st_le hv (st_mul y1.le ((v.map_mul _ _).trans_le (mul_le_mul k2 gS (v.nonneg _) A0))) (st_mul ((v.map_neg t).trans_le h2) k3)
  rw [map_div₀, v.map_mul, v.map_mul, T2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ v (c - 1) * (v a * v (D s)) * (v t ^ n * v t) ^ 2 := by gcongr
    _ = v (c - 1) * v a * (v t * (v t * v (D z))) * (v p * v t ^ n) := by linear_combination (v (c - 1) * v a * v t ^ n * v t ^ 2) * vD
    _ ≤ v (c - 1) * v a * (v t * (v t * v (D z))) * (v (c - 1) * 1) := by gcongr
    _ = _ := by ring
end ProPGrothendieck.CurveTowers.U
