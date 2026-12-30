import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.IntegralPeriods
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G

variable {p : ℕ} [Fact p.Prime]

theorem sep (x : PadicHodge.Z.B0 p) (K : ℕ)
    (h : ∀ N : ℕ, ∃ Z : PadicHodge.AmaxWithCoefficients p ℤ_[p], (p : PadicHodge.Z.B0 p) ^ K * x = (p : PadicHodge.Z.B0 p) ^ N * PadicHodge.mB p _ Z) : x = 0 := by
  have hM := (PadicHodge.max (p := p)) ℤ_[p] PadicHodge.G.coef_padicInt₂
  obtain ⟨Z0, h0⟩ := h 0
  rw [pow_zero, one_mul] at h0
  have hZ : Z0 = 0 := by
    refine hM.complete.toIsHausdorff.haus Z0 fun N => ?_
    obtain ⟨ZN, hN⟩ := h N
    have e : Z0 = (p : PadicHodge.AmaxWithCoefficients p ℤ_[p]) ^ N * ZN := PadicHodge.amax_to_bmaxPlus_injective (by rw [← h0, hN, map_mul, map_pow, map_natCast])
    rw [SModEq.zero, e, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self _ |> fun h => Ideal.mul_mem_right _ _ h
  have hp : IsUnit (p : PadicHodge.Z.B0 p) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.BmaxPlusWithCoefficients p ℤ_[p]) (p : PadicHodge.AmaxWithCoefficients p ℤ_[p])
    rwa [map_natCast] at this
  rw [hZ, map_zero] at h0
  exact (hp.pow K).mul_right_eq_zero.1 h0


theorem small (l : PadicHodge.Qp p →ₗ[ℚ_[p]] ℚ_[p]) (β : PadicHodge.Qp p) (hβ : 1 < ‖β‖) {ι : Type} (s : Finset ι)
    (b : ι → PadicHodge.Qp p) (N : ℕ) : ∃ m, ∀ i ∈ s, ∃ u : ℤ_[p], l ((β ^ m)⁻¹ * b i) = (p : ℚ_[p]) ^ N * u := by
  classical
  let S : Set (PadicHodge.Qp p) := insert β (↑(s.image b))
  let E := IntermediateField.adjoin ℚ_[p] S
  haveI : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let Es : Submodule ℚ_[p] (PadicHodge.Qp p) := Subalgebra.toSubmodule E.toSubalgebra
  haveI : FiniteDimensional ℚ_[p] Es := ‹FiniteDimensional ℚ_[p] E›
  let l' : Es →ₗ[ℚ_[p]] ℚ_[p] := l ∘ₗ Es.subtype
  let L := LinearMap.toContinuousLinearMap l'
  have hb : ∀ x : Es, ‖l (x : PadicHodge.Qp p)‖ ≤ ‖L‖ * ‖(x : PadicHodge.Qp p)‖ := fun x => L.le_opNorm x
  have memE : ∀ m i, i ∈ s → (β ^ m)⁻¹ * b i ∈ Es := fun m i hi => by
    show _ ∈ E
    exact mul_mem (inv_mem (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩)))
  let B : ℝ := ∑ i ∈ s, ‖b i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : ∀ i ∈ s, ‖b i‖ ≤ B := fun i hi => Finset.single_le_sum (fun j _ => norm_nonneg (b j)) hi
  have hr : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hpos : 0 < ‖L‖ * B + 1 := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg L) hB0) one_pos
  have hp1 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) N
  have hε : 0 < ((p : ℝ) ^ N)⁻¹ / (‖L‖ * B + 1) := div_pos (inv_pos.2 hp1) hpos
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨m, fun i hi => ?_⟩
  have hrm : 0 ≤ ‖β‖⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (norm_nonneg β)) m
  have h1 : ‖l ((β ^ m)⁻¹ * b i)‖ ≤ ((p : ℝ) ^ N)⁻¹ := by
    have := hb ⟨_, memE m i hi⟩
    calc ‖l ((β ^ m)⁻¹ * b i)‖ ≤ ‖L‖ * ‖(β ^ m)⁻¹ * b i‖ := this
      _ = ‖L‖ * (‖β‖⁻¹ ^ m * ‖b i‖) := by rw [norm_mul, norm_inv, norm_pow, inv_pow]
      _ ≤ ‖L‖ * (‖β‖⁻¹ ^ m * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB i hi) hrm) (norm_nonneg L)
      _ ≤ (‖L‖ * B + 1) * ‖β‖⁻¹ ^ m := by
        have e : ‖L‖ * (‖β‖⁻¹ ^ m * B) = (‖L‖ * B) * ‖β‖⁻¹ ^ m := by ring
        rw [e, add_mul, one_mul]
        exact le_add_of_nonneg_right hrm
      _ ≤ (‖L‖ * B + 1) * (((p : ℝ) ^ N)⁻¹ / (‖L‖ * B + 1)) := mul_le_mul_of_nonneg_left hm.le hpos.le
      _ = ((p : ℝ) ^ N)⁻¹ := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
  have hpN : ‖(p : ℚ_[p]) ^ N‖ = ((p : ℝ) ^ N)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨⟨l ((β ^ m)⁻¹ * b i) / (p : ℚ_[p]) ^ N, ?_⟩, ?_⟩
  · rw [norm_div, hpN, div_le_one (inv_pos.2 hp1)]
    exact h1
  · change _ = (p : ℚ_[p]) ^ N * (l ((β ^ m)⁻¹ * b i) / (p : ℚ_[p]) ^ N)
    rw [mul_div_cancel₀ _ hp0]

theorem noNegativeSlopeEigenvectors₂ : NoNegativeSlopeEigenvectors := by
  intro p _ F β y hF hβ hplus hfr
  have hβ0 : β ≠ 0 := norm_pos_iff.1 (lt_trans one_pos hβ)
  have hcom : ∀ (k : ℕ) (a : PadicHodge.Qp p) (x : TT p),
      (algClosureTensorMap φT)^[k] (algebraMap _ _ a * x) = algebraMap _ _ a * (algClosureTensorMap φT)^[k] x := by
    intro k a x
    rw [← AlgHom.coe_pow, map_mul, AlgHom.commutes]
  have hit : ∀ m, (algClosureTensorMap φT)^[F * m] y = algebraMap _ _ (β ^ m) * y := by
    intro m
    induction m with
    | zero => rw [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, map_one, one_mul]
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hfr, hcom, ih, ← mul_assoc, ← map_mul, ← pow_succ']
  have hy : ∀ m, y = algebraMap _ _ (β ^ m)⁻¹ * (algClosureTensorMap φT)^[F * m] y := by
    intro m
    rw [hit, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hβ0), map_one, one_mul]
  apply co_ext q1
  intro l
  rw [map_zero]
  obtain ⟨ι, s, b, ls, e⟩ := co_rep q1 y
  choose w hw using hplus
  have hden : ∀ i, ∃ k : ℕ, ∃ z : PadicHodge.AmaxWithCoefficients p ℤ_[p], (p : B0 p) ^ k * w (ls i) = PadicHodge.mB p _ z := fun i => by
    obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (p : PadicHodge.AmaxWithCoefficients p ℤ_[p])) (w (ls i))
    refine ⟨k, z, ?_⟩
    rw [mul_comm]
    simpa [map_pow, map_natCast] using hz
  choose kf zf hkz using hden
  obtain ⟨K, hK⟩ : ∃ K, K = s.sup kf := ⟨_, rfl⟩
  have hden' : ∀ i ∈ s, ∃ z : PadicHodge.AmaxWithCoefficients p ℤ_[p], (p : B0 p) ^ K * w (ls i) = PadicHodge.mB p _ z := fun i hi => by
    have hle : kf i ≤ K := hK ▸ Finset.le_sup (f := kf) hi
    refine ⟨(p : PadicHodge.AmaxWithCoefficients p ℤ_[p]) ^ (K - kf i) * zf i, ?_⟩
    rw [map_mul, ← hkz, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [hw l]
  suffices w l = 0 by rw [this, map_zero]
  refine sep (w l) K fun N => ?_
  obtain ⟨m, hm⟩ := small l β hβ s b N
  have hm' : ∀ i, ∃ u : ℤ_[p], i ∈ s → l ((β ^ m)⁻¹ * b i) = (p : ℚ_[p]) ^ N * u := fun i => by
    by_cases h : i ∈ s
    · obtain ⟨u, hu⟩ := hm i h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose u hu using hm'
  have hz' : ∀ i, ∃ z : PadicHodge.AmaxWithCoefficients p ℤ_[p], i ∈ s → (p : B0 p) ^ K * w (ls i) = PadicHodge.mB p _ z := fun i => by
    by_cases h : i ∈ s
    · obtain ⟨z, hz⟩ := hden' i h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hz'
  let Φ := (PadicHodge.mφ p ℤ_[p]).B ^ (F * m)
  have hΦ : ∀ x, Φ x = (PadicHodge.mφ p ℤ_[p]).B^[F * m] x := fun x => by rw [RingHom.coe_pow]
  have hq : ∀ a, Φ (padicToBmaxPlus a) = padicToBmaxPlus a := fun a => by
    rw [hΦ]
    exact Function.iterate_fixed (PadicHodge.Z.mor_q (PadicHodge.mφ p ℤ_[p]) a) _
  have h1 : W.bT p _ (w l) = W.bT p _ (Φ (∑ i ∈ s, padicToBmaxPlus ((p : ℚ_[p]) ^ N * (u i : ℚ_[p])) * w (ls i))) := by
    rw [← hw l]
    have e1 : co q1 l y = co q1 l (algebraMap _ _ (β ^ m)⁻¹ * (algClosureTensorMap φT)^[F * m] y) := by rw [← hy m]
    rw [e1, co_alg, φm_co]
    have e2 : co q1 (l ∘ₗ LinearMap.mulLeft ℚ_[p] (β ^ m)⁻¹) y =
        W.bT p _ (∑ i ∈ s, padicToBmaxPlus ((p : ℚ_[p]) ^ N * (u i : ℚ_[p])) * w (ls i)) := by
      conv_lhs => rw [e]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [co_tmul, hw (ls i), map_mul]
      congr 1
      change W.bT p _ (padicToBmaxPlus (l ((β ^ m)⁻¹ * b i))) = _
      rw [hu i hi]
    rw [e2, φm_b, hΦ]
  have h2 := PadicHodge.W.bT_injective PadicHodge.G.coef_padicInt₂ h1
  refine ⟨∑ i ∈ s, (algebraMap (PadicHodge.AinfWithCoefficients p ℤ_[p]) (PadicHodge.AmaxWithCoefficients p ℤ_[p]) (PadicHodge.iR p ℤ_[p] (algebraMap ℤ_[p] _ (u i)))) *
    (((PadicHodge.mφ p ℤ_[p]).M ^ (F * m)) (z i)), ?_⟩
  rw [h2, map_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, hq, map_mul, map_pow, map_natCast, qB_coe_eq_zB]
  have e3 : (p : B0 p) ^ K * Φ (w (ls i)) = Φ (PadicHodge.mB p _ (z i)) := by
    rw [← hz i hi, map_mul, map_pow, map_natCast]
  have e4 : Φ (PadicHodge.mB p _ (z i)) = PadicHodge.mB p _ (((PadicHodge.mφ p ℤ_[p]).M ^ (F * m)) (z i)) := by
    rw [hΦ, PadicHodge.φB_m]
  calc (p : B0 p) ^ K * ((p : B0 p) ^ N * zB p ℤ_[p] (u i) * Φ (w (ls i)))
      = (p : B0 p) ^ N * zB p ℤ_[p] (u i) * ((p : B0 p) ^ K * Φ (w (ls i))) := by ring
    _ = _ := by rw [e3, e4, map_mul, ← mul_assoc]; rfl

end ArtinGaloisProofs.UnramifiedSlopeZero
