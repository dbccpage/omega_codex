import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part35

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CurveTowers.A.P (norm_p_Qb_eq_inv)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
private theorem pw (hT : ∀ a, PadicElementCondition a → a ∈ K) (τ : Qb p ≃ₐ[K] Qb p) {c : Qb p} (c0 : c ≠ 0) (j : ℕ) : ‖(τ ^ j) c / c - (τ c / c) ^ j‖ < 1 := by
  have n1 : ∀ σ : Qb p ≃ₐ[K] Qb p, ‖σ c / c‖ = 1 := fun σ => by rw [norm_div, norm_algEquiv_apply_padicAlgCl, div_self (norm_ne_zero_iff.2 c0)]
  have t0 : τ c ≠ 0 := (map_ne_zero τ).2 c0
  induction j with
  | zero => simp [c0]
  | succ j ih =>
    have l := norm_add_lt_of_lt_of_lt (norm_galois_sub_lt_one_of_Te_mem hT τ (n1 (τ ^ j)).le) ih
    rw [show (τ ^ (j + 1)) c / c - (τ c / c) ^ (j + 1) = (τ ((τ ^ j) c / c) - (τ ^ j) c / c + ((τ ^ j) c / c - (τ c / c) ^ j)) * (τ c / c) by
      rw [pow_succ' τ, AlgEquiv.mul_apply, map_div₀, pow_succ (τ c / c)]
      generalize (τ c / c) ^ j = w
      field_simp
      ring, norm_mul, n1, mul_one]
    exact l
private theorem rt (hT : ∀ a, PadicElementCondition a → a ∈ K) (τ : Qb p ≃ₐ[K] Qb p) {c δ ω : Qb p} {g : ℕ} {x : ℤ} (c0 : c ≠ 0) (ω1 : ‖ω‖ = 1) (hδ : τ δ = ω * δ)
    (u1 : ‖c ^ g * δ ^ x‖ = 1) : ‖(τ ^ g) c / c - (ω ^ x)⁻¹‖ < 1 := by
  have ω0 : ω ^ x ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [ω1]; exact one_ne_zero))
  have l := norm_galois_sub_lt_one_of_Te_mem hT τ u1.le
  rw [show τ (c ^ g * δ ^ x) - c ^ g * δ ^ x = ((τ c / c) ^ g - (ω ^ x)⁻¹) * ω ^ x * (c ^ g * δ ^ x) by
    rw [map_mul, map_pow, map_zpow₀, hδ, mul_zpow, div_pow]
    have := pow_ne_zero g c0
    generalize ω ^ x = w at ω0
    generalize c ^ g = w' at this
    field_simp, norm_mul, norm_mul, u1, norm_zpow, ω1, one_zpow, mul_one, mul_one] at l
  have := norm_add_lt_of_lt_of_lt (pw hT τ c0 g) l
  rwa [sub_add_sub_cancel] at this
end
theorem inertiaFixedTameClass_of (c4 : C4) : TameMapLemma := by
  intro p hp Y T N md
  obtain ⟨K₁, -, e, h⟩ := c4 p Y T N md ∅ ⊥ inferInstance
  obtain ⟨K, ϖ, Z, r, ⟨-, ba, -⟩, zp, hZ, h⟩ := h 0
  generalize e * p ^ 0 = E at ba
  refine ⟨E, ba.2.1, fun n g x c cn g0 xn hc => ?_⟩
  have E1 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ba.2.1
  have cn' := Nat.Coprime.coprime_mul_right_right cn
  have pn : p.Coprime n := (Nat.Coprime.coprime_mul_right_right cn').symm
  have n0 : n ≠ 0 := by rintro rfl; exact hp.1.one_lt.ne' (by simpa using pn)
  have mn : E.Coprime n := (Nat.Coprime.coprime_mul_left_right cn').symm
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero n0)
  obtain ⟨χ, h1, -, _, ⟨σ, rfl⟩, h2⟩ := r2_char ba zp (K.natCast_mem p) (n := E) (d := n) (by rw [HasValuationEq, norm_p_Qb_eq_inv, div_self E1, Real.rpow_neg_one])
    (by rw [mn, mul_one]) (hp.1.coprime_iff_not_dvd.1 pn) hδ
  have p0 : (0 : ℝ) < p := by have := r2_p1 (p := p); linarith
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (mul_ne_zero n0 g0)] at hc
    exact absurd hc (ne_of_lt (by positivity))
  have hω := IsPrimitiveRoot.coe_units_iff.2 h2
  refine ⟨(σ ^ g : Z), by simpa using hZ (σ ^ g).2, _, _, h (σ ^ g) c,
    (hω.zpow_of_gcd_eq_one x (Int.isCoprime_iff_gcd_eq_one.1 xn)).inv, ?_⟩
  rw [map_pow]
  refine rt ba.2.2.1 (r σ) c0 (r2_n1 n0 hω.pow_eq_one) (h1 _) ?_
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_
  rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm g, hc, ← norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm x, zpow_mul, zpow_natCast, hδ,
    norm_zpow, norm_p_Qb_eq_inv, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ p0.ne')]
end ProPGrothendieck.CurveTowers.T.B
