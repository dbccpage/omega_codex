import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.FirstBlockClearing
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem clearingInBlock_f (hBP : ArtinGalois.BadPairingLineShift.BadPair) : ClearingInBlock false := by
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
  refine ⟨Kf h c.R p Kb Cc, T₀, by linarith [Kf_one h c.R p Kb Cc], fun i hTi => ?_⟩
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
  have hωi : |(conj (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α))).im| ≤ 3 * W.T i + |υ| := by
    have : (conj (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α))).im = -(u.im + υ) := by
      simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]; ring
    rw [this, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨P, hPm, hPd, hPc⟩ := block_clearing_main hW i ψ y' cf υ γ Kb Cc p hT3 hι1 hy0
    (by linarith [min_le_left c.y (γ / 3)]) (by linarith [min_le_right c.y (γ / 3)]) hγ hψ hcfl hcf hsrc
    (fun k => off W.S (dt B (ψ k))) (fun k => Or.inl fun p => rfl)
    (st W.φ) (Or.inr fun p => by simp [st])
    (conj (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (υ, fun _ : Fin h => (0:ℝ), α)))
    (conj (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (υ, fun _ : Fin h => (0:ℝ), α)))
    (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]) hωi (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lα])
    (fun z => D (if false = true then aZ W i ψ y' u υ α z else starThetaCoefficients W i ψ y' u υ α z) (W.J cf))
    (fun z hz => by
      show Complex.exp (∑' p, starThetaCoefficients W i ψ y' u υ α z p * W.J cf (bar p)) = _
      congr 1
      exact tsum_congr fun p => by rw [aZ'_line W i ψ y' u υ α z hz p] <;> rfl)
    hp0 G1 (fun k j => (hG k j).1) (fun k j v h1 h2 => ((hG k j).2.2.1 v h1 h2).1)
    (fun k j v h1 h2 => ((hG k j).2.2.2 v h1 h2).1)
  exact ⟨P, hPm, hPd, hPc⟩

end ArtinGaloisProofs.BlockClearingProof

theorem ArtinGalois.BlockClearingSplit.clearingInBothBlocks_holds : ArtinGalois.BlockClearingSplit.ClearingInBothBlocks := fun hyp =>
  ⟨ArtinGaloisProofs.BlockClearingProof.clearingInBlock_t hyp.2.2, ArtinGaloisProofs.BlockClearingProof.clearingInBlock_f hyp.2.2⟩
