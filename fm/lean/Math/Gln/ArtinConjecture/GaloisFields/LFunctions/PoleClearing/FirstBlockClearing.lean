import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.ClearingTheorem
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem exists_threshold_normSq_shift_le_log {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) : ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i →
    3 ≤ W.T i ∧ W.ι i ≤ 1 ∧ ∀ x : B.P → ℂ, (x = W.φ ∨ ∃ π, B.rank π ≤ c.R ∧ B.cond π ≤ W.T i ^ c.C₁ ∧ x = W.dat π) →
      nsq (sh x ((W.ι i / 2 : ℝ) : ℂ)) ≤ Real.log (W.T i) := by
  obtain ⟨T₁, hT₁⟩ := hW.a4.b43 c.C₁ 1 one_pos
  refine ⟨max T₁ (Real.exp 2), fun i hi => ?_⟩
  have hT1 : T₁ ≤ W.T i := le_trans (le_max_left _ _) hi
  have hTe : Real.exp 2 ≤ W.T i := le_trans (le_max_right _ _) hi
  have hL2 : 2 ≤ Real.log (W.T i) := by
    have := Real.log_le_log (Real.exp_pos 2) hTe; rwa [Real.log_exp] at this
  have h3 : 3 ≤ W.T i := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hι : W.ι i = 1 / Real.log (W.T i) := rfl
  have hL0 : 0 < Real.log (W.T i) := by linarith
  have hx10 : Real.log (W.T i) ^ (-10 : ℝ) ≤ W.ι i / 2 := by
    rw [Real.rpow_neg hL0.le, show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, hι]
    have h9 : (2:ℝ) ^ 9 ≤ Real.log (W.T i) ^ 9 := pow_le_pow_left₀ (by norm_num) hL2 9
    have h10 : 2 * Real.log (W.T i) ≤ Real.log (W.T i) ^ 10 := by
      rw [pow_succ]; nlinarith
    rw [show 1 / Real.log (W.T i) / 2 = (2 * Real.log (W.T i))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) h10
  refine ⟨h3, by rw [hι, div_le_one hL0]; linarith, fun x hx => ?_⟩
  have hb := hT₁ (W.T i) hT1 (W.ι i / 2) hx10
  rcases hx with rfl | ⟨π, hr, hc, rfl⟩
  · linarith [hb.1]
  · linarith [hb.2 π hr hc]

theorem y_pos_and_le (c : Consts) : 0 < c.y ∧ c.y ≤ 1 / 20 := by
  unfold Consts.y Consts.ϑ
  have h1 : 1 / ((c.R : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c.R : ℝ)]
  exact ⟨by positivity, by linarith⟩

theorem clearingInBlock_t (hBP : ArtinGalois.BadPairingLineShift.BadPair) : ClearingInBlock true := by
  intro B c Y p hA hY hCl
  obtain ⟨hp0, γ, hγ, Cc, hS⟩ := hCl
  obtain ⟨hcy, hcy1⟩ := y_pos_and_le c
  refine ⟨min c.y (γ / 3), lt_min hcy (by linarith), min_le_left _ _, fun h => ?_⟩
  by_cases hC1 : 1 ≤ c.C₁
  swap
  · exact ⟨0, le_refl _, fun W hW => absurd hW.A1.2.1 hC1⟩
  refine ⟨PoleClearingExponent h c.R c.C₁ Cc, by linarith [one_le_Cf h c.R c.C₁ Cc (by linarith)], fun W hW => ?_⟩
  obtain ⟨Kb, hKb⟩ := hBP B c W Y p γ Cc hW hY hγ hS
  obtain ⟨T₀, hT₀⟩ := exists_threshold_normSq_shift_le_log hW
  refine ⟨Kf h c.R (p.map (starRingEnd ℂ)) Kb Cc, T₀,
    by linarith [Kf_one h c.R (p.map (starRingEnd ℂ)) Kb Cc], fun i hTi => ?_⟩
  intro ψ u y' cf υ α hstd
  obtain ⟨hψY, hur, hui, hy0, hyy, hcfl, hcf⟩ := hstd
  obtain ⟨hT3, hι1, hsrc⟩ := hT₀ i hTi
  have hrk : ∀ j : Fin cf.length, B.rank (cf.get j).1 ≤ c.R := fun j => (hcf _ (List.get_mem cf j)).1.1
  have hGex := fun (k : Fin h) (j : Fin cf.length) => hKb (ψ k) (hψY k).1 (cf.get j).1 (hrk j)
  choose G1 G2 hG using hGex
  have hψ : ∀ k, (ψ k = none ∨ ∃ π, ψ k = some π ∧ B.rank π ≤ c.R) ∧ cd B (ψ k) ≤ W.T i := fun k => by
    refine ⟨?_, (hψY k).2⟩
    rcases hY with rfl | rfl
    · obtain ⟨π, hπ, hr⟩ := (hψY k).1; exact Or.inr ⟨π, hπ, hr⟩
    · exact Or.inl (hψY k).1
  have hq : p.map (starRingEnd ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).2 hp0
  have hωi : |(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α)).im| ≤ 3 * W.T i + |υ| := by
    have : (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α)).im = u.im + υ := by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨P, hPm, hPd, hPc⟩ := block_clearing_main hW i ψ y' cf υ γ Kb Cc (p.map (starRingEnd ℂ)) hT3 hι1 hy0
    (by linarith [min_le_left c.y (γ / 3)]) (by linarith [min_le_right c.y (γ / 3)]) hγ hψ hcfl hcf hsrc
    (fun k => st (off W.S (dt B (ψ k)))) (fun k => Or.inr fun p => by simp [st])
    W.φ (Or.inl fun p => rfl)
    (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α)) (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (υ, fun _ : Fin h => (0:ℝ), α))
    (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ] <;> ring) hωi (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lα])
    (fun z => D (if true = true then aZ W i ψ y' u υ α z else starThetaCoefficients W i ψ y' u υ α z) (W.J cf))
    (fun z hz => by
      show Complex.exp (∑' p, aZ W i ψ y' u υ α z p * W.J cf (bar p)) = _
      congr 1
      exact tsum_congr fun p => by rw [first_block_on_lines W i ψ y' u υ α z hz p] <;> rfl)
    hq G2 (fun k j => (hG k j).2.1) (fun k j v h1 h2 => ((hG k j).2.2.1 v h1 h2).2)
    (fun k j v h1 h2 => ((hG k j).2.2.2 v h1 h2).2)
  exact ⟨P, hPm, by rw [hPd, Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective], hPc⟩

end ArtinGaloisProofs.BlockClearingProof
