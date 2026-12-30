import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.UnipotentEquivariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealWhittakerFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth (Bn_mul_hgt_dg_mul entryBound_mul_succ one_le_torusHeight₂)

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → FunctionalCoefficientsSmooth → ArchimedeanModels.St_wt := by
  intro _ hrp 𝕜 _ _ _ μ n X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hS v hv
  have hR : SmoothVectorSpace R 𝒱 𝔑 := hS.toSmoothVectorSpace
  obtain ⟨hsm, r, N0, A, hb⟩ := hrp 𝕜 n X R 𝒱 𝔑 ℓ z hR hS.ct
  refine ⟨JacquetTaylorDividedDifference.continuous_of_smooth_generalLinearGroup (hsm v hv).1, fun y g hy => Wv_mul_left_eq_ek_mul z hR.tr hS.ty v hv y g hy, ?_⟩
  obtain ⟨K0, M0, h0⟩ := hR.ng N0
  choose Kf Mf hf using hR.ng
  choose Bf hBf using hR.nb v hv
  set S : Finset (Fin n) := Finset.univ.filter fun i => i.val + 1 < n with hSd
  refine ⟨r, fun N => 3 ^ (N * S.card) * (A * K0 * ((n : ℝ) + 1) ^ M0 * ((n : ℝ) + 1) ^ r * (Kf (N0 + N * S.card) * ((n : ℝ) + 1) ^ Mf (N0 + N * S.card) * Bf (N0 + N * S.card))),
    fun N => M0 + r + Mf (N0 + N * S.card), fun g C hC hg N y t o hy ho => ?_⟩
  set m := N * S.card with hm
  set h : GL (Fin n) 𝕜 := o * g with hh
  set C' : ℝ := ((n : ℝ) + 1) * C with hC'
  have hC1 : 1 ≤ C' := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hbh : HasEntriesBoundedBy C' h := entryBound_mul_succ (SmoothIwasawaBounds.bn1 ho) hg (by linarith)
  have hbi : HasEntriesBoundedBy C' h⁻¹ := fun a b => ⟨(hbh a b).2, (hbh a b).1⟩
  have hH := one_le_torusHeight₂ t
  set q : ℝ := ‖mp (dg t).val.det z‖ * ‖mp h.val.det z‖ with hq
  have base : ∀ u ∈ 𝒱, ∀ B, 𝔑 N0 u B → ‖ℓ (R (dg t) u)‖ * q ≤ (A * K0 * C' ^ M0 * (C' * hgt t) ^ r) * B := by
    intro u hu B hB
    have h1 := hb (R h⁻¹ u) (hR.tr u hu _) _ (h0 u hu B h⁻¹ C' hC1 hbi hB) (dg t * h) (C' * hgt t) (by nlinarith) (Bn_mul_hgt_dg_mul hbh (by linarith))
    rw [InfinitesimalCharacterLowerRank.whittakerFunction_apply_mul] at h1
    have e : R h (R h⁻¹ u) = u := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [e] at h1
    unfold TwistedWhittakerCoefficient at h1
    rw [norm_mul, norm_mul] at h1
    calc _ = ‖ℓ (R (dg t) u)‖ * ‖mp (dg t).val.det z‖ * ‖mp h.val.det z‖ := by rw [hq]; ring
      _ ≤ _ := h1
      _ = _ := by ring
  have key := (GG_prod_one_add_pow hR (L := fun u => ℓ (R (dg t) u)) (q := q) (by positivity) (fun i => ‖(rt t i).val‖) (fun i => norm_nonneg _) S
    (fun i hi => ⟨_, _, fun u hu => step ℓ hR hS.ct hS.ty t i (Finset.mem_filter.1 hi).2 u hu⟩) base N).2
    (R h v) (hR.tr v hv h) _ (hf (N0 + m) v hv _ h C' hC1 hbh (hBf (N0 + m)))
  have e1 : y * dg t * o * g = y * (dg t * h) := by rw [hh]; group
  show ‖TwistedWhittakerCoefficient R ℓ z v (y * dg t * o * g)‖ * _ ≤ _
  rw [e1, Wv_mul_left_eq_ek_mul z hR.tr hS.ty v hv y _ hy, norm_mul, norm_addChar₂, one_mul, InfinitesimalCharacterLowerRank.whittakerFunction_apply_mul, ← Finset.prod_filter]
  unfold TwistedWhittakerCoefficient
  rw [norm_mul, norm_mul]
  calc _ = ‖ℓ (R (dg t) (R h v))‖ * q * ∏ i ∈ S, (1 + ‖(rt t i).val‖) ^ N := by rw [hq]; ring
    _ ≤ _ := key
    _ = _ := by simp only [hC', hm, mul_pow, pow_add]; ring

end GeneralLinearForms.Proofs₂.RealWhittakerFunctions
