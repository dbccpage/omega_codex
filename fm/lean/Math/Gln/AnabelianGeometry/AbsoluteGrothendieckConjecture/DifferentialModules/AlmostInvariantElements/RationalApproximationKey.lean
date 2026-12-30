import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.ApproximateDivision

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def subfieldCoeffPolynomials₂ (L : Subfield K) : Subring K[X] where
  carrier := {P | ∀ k, P.coeff k ∈ L}
  mul_mem' ha hb := inv_L_mul ha hb
  one_mem' := fun k => by rw [← C_1]; exact inv_L_C L.one_mem k
  add_mem' ha hb := fun k => by rw [coeff_add]; exact L.add_mem (ha k) (hb k)
  zero_mem' := fun k => by rw [coeff_zero]; exact L.zero_mem
  neg_mem' ha := fun k => by rw [coeff_neg]; exact L.neg_mem (ha k)

theorem inv_z0_c (t : T1 K) : z0 K t = inv_c t 0 := by
  simp [z0, inv_c]

theorem inv_z0_le (t : T1 K) : ‖z0 K t‖ ≤ nT t := by rw [inv_z0_c]; exact inv_c_le t 0

theorem evalZero_tateConst (c : K) : z0 K (cT K c) = c := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.C c : MvPowerSeries (Fin 1) K) = c
  simp

theorem inv_wd_pos {Z : T1 K} (h1 : nT Z = 1) (h0 : z0 K Z = 0) : ∃ Q, inv_wd Z Q ∧ 1 ≤ Q := by
  have hZ : Z ≠ 0 := fun h => by
    have := tateNorm_const (K := K) 0
    rw [map_zero, norm_zero, ← h, h1] at this
    exact one_ne_zero this
  obtain ⟨Q, hQ⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.hasWeierstrassDegree_exists (inv_mem Z) (fun h => hZ (Subtype.ext h))
  refine ⟨Q, hQ, Nat.one_le_iff_ne_zero.2 fun h => ?_⟩
  subst h
  have := ((inv_wd_iff Z 0).1 hQ).2.1
  rw [← inv_z0_c, h0, norm_zero, h1] at this
  exact zero_ne_one this

theorem inv_ev_C (Z : T1 K) (c : K) : inv_ev Z (C c) = cT K c := eval₂_C _ _
theorem inv_ev_X (Z : T1 K) : inv_ev Z X = Z := eval₂_X _ _

theorem inv_quot {Ψ : Type} [NormedField Ψ] {L : Subfield K} {Z : T1 K} {Q : ℕ} (hZ : inv_wd Z Q)
    (hZ1 : nT Z = 1) (hQ : 1 ≤ Q) (ι : T1 K →+* Ψ) (hι : ∀ t, ‖ι t‖ = nT t) {s : Set Ψ}
    (hs : ∀ y ∈ s, ∃ P ∈ subfieldCoeffPolynomials₂ L, ι (inv_ev Z P) = y) {g : Ψ} (hg : g ∈ Subfield.closure s) :
    ∃ g1 g2 : K[X], (∀ k, g1.coeff k ∈ L) ∧ (∀ k, g2.coeff k ∈ L) ∧ (∀ k, ‖g2.coeff k‖ ≤ 1) ∧
      (∃ k, ‖g2.coeff k‖ = 1) ∧ g * ι (inv_ev Z g2) = ι (inv_ev Z g1) := by
  have hle : Subring.closure s ≤ (subfieldCoeffPolynomials₂ L).map (ι.comp (eval₂RingHom (cT K) Z)) :=
    Subring.closure_le.2 fun y hy => hs y hy
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hg
  obtain ⟨P1, hP1, rfl⟩ := hle hy
  obtain ⟨P2, hP2, rfl⟩ := hle hw
  by_cases h0 : P2 = 0
  · refine ⟨0, 1, (subfieldCoeffPolynomials₂ L).zero_mem, (subfieldCoeffPolynomials₂ L).one_mem, fun k => ?_, ⟨0, by simp⟩, ?_⟩
    · rw [coeff_one]; split_ifs <;> simp
    · simp [h0, inv_ev]
  obtain ⟨j, B, hB, hj, hl, -⟩ := inv_top P2 h0
  have hc : P2.coeff j ≠ 0 := norm_pos_iff.1 (by rw [hj]; exact hB)
  have hC : C (P2.coeff j)⁻¹ ∈ subfieldCoeffPolynomials₂ L := inv_L_C (L.inv_mem (hP2 j))
  refine ⟨C (P2.coeff j)⁻¹ * P1, C (P2.coeff j)⁻¹ * P2, (subfieldCoeffPolynomials₂ L).mul_mem hC hP1,
    (subfieldCoeffPolynomials₂ L).mul_mem hC hP2, fun k => ?_, ⟨j, ?_⟩, ?_⟩
  · rw [coeff_C_mul, norm_mul, norm_inv, hj]; exact (inv_mul_le_one₀ hB).2 (hl k)
  · rw [coeff_C_mul, inv_mul_cancel₀ hc, norm_one]
  · have hne : ι (inv_ev Z P2) ≠ 0 := by
      refine norm_pos_iff.1 ?_
      rw [hι]
      exact lt_of_lt_of_le (norm_pos_iff.2 hc) (inv_coeff_le_ev hZ hZ1 hQ P2 j)
    change ι (inv_ev Z P1) / ι (inv_ev Z P2) * _ = _
    rw [inv_ev_mul, inv_ev_mul, map_mul, map_mul]
    field_simp

theorem inv_key {Ψ : Type} [NormedField Ψ] {L : Subfield K} {t0 : T1 K} {c : K} (hc : c ≠ 0)
    (hcL : c ∈ L) (hn : nT t0 = ‖c‖) (h0 : z0 K t0 = 0) (ι : T1 K →+* Ψ) (hι : ∀ t, ‖ι t‖ = nT t)
    {s : Set Ψ} (hs : ∀ y ∈ s, y = ι t0 ∨ ∃ l ∈ L, y = ι (cT K l)) {g : Ψ}
    (hg : g ∈ Subfield.closure s) {t : T1 K} (ht : nT t ≤ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (htg : ‖ι t - g‖ ≤ η) :
    (∃ l ∈ L, ‖z0 K t - l‖ ≤ η) ∧ ∀ (Ψ' : Type) [NormedField Ψ'] [IsUltrametricDist Ψ']
      (φ : T1 K →+* Ψ'), (∀ u, ‖φ u‖ ≤ nT u) → ‖φ t0‖ ≤ η * ‖c‖ → ‖φ t - φ (cT K (z0 K t))‖ ≤ η := by
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc
  set Z : T1 K := cT K c⁻¹ * t0 with hZd
  have hZ1 : nT Z = 1 := by rw [hZd, tateGaussNorm_mul_eq_mul, tateNorm_const, hn, norm_inv, inv_mul_cancel₀ hcp.ne']
  obtain ⟨Q, hZ, hQ⟩ := inv_wd_pos hZ1 (by rw [hZd, map_mul, h0, mul_zero])
  have hX : (X : K[X]) ∈ subfieldCoeffPolynomials₂ L := fun k => by
    rw [coeff_X]; split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  obtain ⟨g1, g2, h1, h2, h3, h4, h5⟩ := inv_quot (L := L) hZ hZ1 hQ ι hι (fun y hy => by
    rcases hs y hy with rfl | ⟨l, hl, rfl⟩
    · refine ⟨C c * X, (subfieldCoeffPolynomials₂ L).mul_mem (inv_L_C hcL) hX, ?_⟩
      rw [inv_ev_mul, inv_ev_C, inv_ev_X, hZd, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    · exact ⟨C l, inv_L_C hl, by rw [inv_ev_C]⟩) hg
  obtain ⟨h, hL, hb, hh⟩ := inv_W (t := t) hZ hZ1 hQ h1 h2 h3 h4 hη (by
    rw [← hι, map_sub, map_mul, ← h5, ← sub_mul, norm_mul, hι]
    calc _ ≤ η * 1 := mul_le_mul htg (inv_ev_le hZ1.le _ zero_le_one h3) (tateNorm_nonneg _) hη.le
      _ = η := mul_one _)
  have main : ∀ (Ψ' : Type) [NormedField Ψ'] [IsUltrametricDist Ψ'] (φ : T1 K →+* Ψ'),
      (∀ u, ‖φ u‖ ≤ nT u) → ‖φ t0‖ ≤ η * ‖c‖ → ‖φ t - φ (cT K (h.coeff 0))‖ ≤ η := by
    intro Ψ' _ _ φ hφ hφ0
    have e : t - cT K (h.coeff 0) = (t - inv_ev Z h) + inv_ev Z h.divX * Z := by
      have := congrArg (inv_ev Z) (divX_mul_X_add h)
      rw [inv_ev_add, inv_ev_mul, inv_ev_X, inv_ev_C] at this
      rw [← this]; ring
    rw [← map_sub, e, map_add]
    refine (inv_add_le _ _).trans (max_le ((hφ _).trans hh) ?_)
    have a1 : ‖φ (inv_ev Z h.divX)‖ ≤ 1 := (hφ _).trans (inv_ev_le hZ1.le _ zero_le_one fun k => by
      rw [coeff_divX]; exact (hb _).trans (max_le ht hη1))
    have a2 : ‖φ Z‖ ≤ η := by
      rw [hZd, map_mul, norm_mul]
      have : ‖φ (cT K c⁻¹)‖ ≤ ‖c‖⁻¹ := by
        have := hφ (cT K c⁻¹); rwa [tateNorm_const, norm_inv] at this
      calc _ ≤ ‖c‖⁻¹ * (η * ‖c‖) := mul_le_mul this hφ0 (norm_nonneg _) (by positivity)
        _ = η := by field_simp
    rw [map_mul, norm_mul]
    calc _ ≤ 1 * η := mul_le_mul a1 a2 (norm_nonneg _) zero_le_one
      _ = η := one_mul _
  have hz := main K (z0 K) inv_z0_le (by rw [h0, norm_zero]; positivity)
  rw [evalZero_tateConst] at hz
  refine ⟨⟨_, hL 0, hz⟩, fun Ψ' _ _ φ hφ hφ0 => ?_⟩
  have e : φ t - φ (cT K (z0 K t)) = (φ t - φ (cT K (h.coeff 0))) - φ (cT K (z0 K t - h.coeff 0)) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  refine (inv_sub_le _ _).trans (max_le (main Ψ' φ hφ hφ0) ((hφ _).trans ?_))
  rw [tateNorm_const]; exact hz

theorem inv_eps {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ ε' : ℝ, ε' < 1 ∧ ∀ x : ℝ, x ^ N ≤ η → x ≤ ε' := by
  refine ⟨η ^ (N⁻¹ : ℝ), Real.rpow_lt_one h0 h1 (by positivity), fun x hx => ?_⟩
  refine le_of_pow_le_pow_left₀ hN (Real.rpow_nonneg h0 _) ?_
  rw [Real.rpow_inv_natCast_pow h0 hN]; exact hx

end
end AbsoluteGrothendieck.DifferentialModuleFamily
