import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.T.L (LocalGaloisTower CyclicTowerLevel₂ Km admissibility_aux levelSubgroup_succ_le inv_mul_mul_mem_levelSubgroup conj_generator_pow_apply action_smul_scalar d2_mem d2_eq)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK}
theorem aut_pow_apply_eq_action_generator_pow {k : ℕ} {σ : T.KK ≃ₐ[fx (Qb p) T.af (CyclicTowerLevel₂ τ k)] T.KK} (hσ : ∀ a, σ a = T.af (T₀ ^ p ^ k) a) (i : ℕ) (a : T.KK) : (σ ^ i) a = T.af (T₀ ^ (i * p ^ k)) a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, ih, hσ, ← RingAut.mul_apply, ← map_mul, ← pow_add, add_mul, one_mul]
theorem f2_sz {L : IntermediateField (Qb p) T.KK} {s a : T.KK} (sm : CurveTowers.F.IsSmoothWithCoordinate v D L s) (m : a ∈ L) (a0 : a ≠ 0) : v (D a / a) ≤ v (D s) := by
  rw [map_div₀, div_le_iff₀ (v.pos a0), mul_comm]
  exact (sm.2.2.2.2 a m).2
theorem f2_lb (h : Lw T v D ζ) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {l : O →* Multiplicative ℤ_[p]} (cl : Continuous l) {s : T.KK} (sm : CurveTowers.F.IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) {θ : ℝ} (θp : v p ≤ θ)
    (n1 : ¬ hasRootPowNearOne T ζ v l (‖ζ 1 - 1‖ ^ p)) (n2 : ¬ hasRootPowNearOne T ζ v l θ) {H : T.KK} {r : ℝ} (ld : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ l H r) (hr : r ≤ θ * v (D s)) : θ * v (D s) < v H := by
  have hp := (Fact.out : p.Prime)
  have z := h.2.2.2.2
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have R0 : 0 < v (D s) := v.pos sm.2.2.2.1
  obtain ⟨Y1, hy⟩ := exists_kummer_root_of_isOpen h o cl 1
  have fL : Y1 ^ p ∈ fx (Qb p) T.af O := by simpa using kummer_generator_pow_mem_fixedField z hy
  obtain ⟨g, gL, G, Gm, η, ef, vG, alt⟩ := CurveTowers.F.kummerNormalForm_of CurveTowers.F.s0_holds p T.KK v D _ Y.odd h.1.1 h.1.2 s (ζ 1) sm z1 (Y1 ^ p) fL (pow_ne_zero _ hy.1)
  have g0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, zero_mul] at ef
    exact pow_ne_zero _ hy.1 ef
  have u0 : 1 + η ^ p • G ≠ 0 := by
    intro e
    rw [e, mul_zero] at ef
    exact pow_ne_zero _ hy.1 ef
  have dd : hasRootPowNearOne T ζ v l (‖η‖ ^ p) := ⟨Y1 / g, ⟨div_ne_zero hy.1 g0, fun d => by rw [map_div₀, hy.2, (d2_mem T _ _).1 gL d d.2, smul_div_assoc]⟩, by
    rw [div_pow, ef, mul_div_cancel_left₀ _ (pow_ne_zero _ g0), add_sub_cancel_left, Algebra.smul_def, map_mul, h.1.2, norm_pow]
    exact mul_le_of_le_one_right (by positivity) vG⟩
  rcases alt with rfl | ⟨-, l2, rd⟩
  · exact absurd dd n1
  have lt : θ < ‖η‖ ^ p := not_le.1 fun le => n2 (hasRootPowNearOne_mono dd le)
  have vDG : v (D G) = v (D s) := (((CurveTowers.F.s0_holds p T.KK v D _ Y.odd h.1.1 h.1.2 s sm).2 G Gm).2.1 vG).1 rd
  have vu : v (1 + η ^ p • G) ≤ 1 := CurveTowers.F.st_le h.1.1 (by rw [map_one]) (by
    rw [Algebra.smul_def, map_mul, h.1.2, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) l2) (v.nonneg _) vG)
  have eA : (p : T.KK) ^ 1 * D Y1 / Y1 = p * D g / g + D (1 + η ^ p • G) / (1 + η ^ p • G) := by
    rw [pow_one, ← f2_lp D hy.1 p, ef, f2_lm D (pow_ne_zero _ g0) u0, f2_lp D g0 p]
  have eD : D (1 + η ^ p • G) = η ^ p • D G := by rw [map_add, D.map_one_eq_zero, zero_add, D.map_smul]
  have b2 : θ * v (D s) < v (D (1 + η ^ p • G) / (1 + η ^ p • G)) := by
    rw [map_div₀, eD, Algebra.smul_def, map_mul, h.1.2, norm_pow, vDG, lt_div_iff₀ (v.pos u0)]
    calc θ * v (D s) * v (1 + η ^ p • G) ≤ θ * v (D s) * 1 := mul_le_mul_of_nonneg_left vu (mul_nonneg ((v.nonneg _).trans θp) R0.le)
      _ < ‖η‖ ^ p * v (D s) := by rw [mul_one]; exact mul_lt_mul_of_pos_right lt R0
  have b1 : v ((p : T.KK) * D g / g) ≤ θ * v (D s) := by
    rw [mul_div_assoc, map_mul]
    exact mul_le_mul θp (f2_sz sm gL g0) (v.nonneg _) ((v.nonneg _).trans θp)
  have vA : v ((p : T.KK) ^ 1 * D Y1 / Y1) = v (D (1 + η ^ p • G) / (1 + η ^ p • G)) := d2_eq h.1.1 (by rw [eA, add_sub_cancel_right]; exact b1.trans_lt b2)
  have kA := leafData_logDeriv_kummer_root h o cl sm hy (r := v ((p : T.KK) ^ 1 * D Y1 / Y1)) (by
    rw [vA, pow_one, map_mul]
    exact (mul_le_mul_of_nonneg_right θp R0.le).trans_lt b2)
  have := (val_sub_lt_max_of_leafData h o ld kA).2
  rw [max_eq_right (hr.trans (b2.le.trans_eq vA.symm))] at this
  rw [d2_eq h.1.1 this, vA]
  exact b2
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
