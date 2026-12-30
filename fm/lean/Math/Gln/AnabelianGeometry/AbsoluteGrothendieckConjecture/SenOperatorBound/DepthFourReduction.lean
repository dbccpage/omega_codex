import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DerivativeStructure
namespace AbsoluteGrothendieck.SenOperatorTraceBound.St
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
open AbsoluteGrothendieck.TruncatedMagnusSeries.Top
variable (p : ℕ) [Fact p.Prime]

theorem st_nondeg {R n : ℕ} (ξ ζ : Fin n → W0 R 4 → ℂ_[p]) (γ : Fin n → Fin R → ℂ_[p])
    (h1 : ∀ c i, ξ c (s1 i) = ζ c (s1 i))
    (h2 : ∀ c i j, ξ c (s2 i j) = ζ c (s2 i j) + ξ c (s1 i) * γ c j - γ c i * ξ c (s1 j))
    (h : Nondeg p ζ) : Nondeg p ξ := by
  have e1 : ∀ c φ, ev1 p (ξ c) φ = ev1 p (ζ c) φ := fun c φ => by simp only [ev1, h1]
  have e2 : ∀ c φ ψ, ev2 p (ξ c) φ ψ = ev2 p (ζ c) φ ψ + ev1 p (ξ c) φ * (∑ j, γ c j * ψ j) -
      (∑ i, γ c i * φ i) * ev1 p (ξ c) ψ := by
    intro c φ ψ
    simp only [ev2, ev1, h2, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have es : ∀ (u : Fin n → W0 R 4 → ℂ_[p]) φ ψ, ev2 p (∑ c, u c) φ ψ = ∑ c, ev2 p (u c) φ ψ := by
    intro u φ ψ
    simp only [ev2, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  refine ⟨fun i => by simp only [h1]; exact h.1 i, fun φ hφ hh => h.2 φ (fun c => by rw [← e1, hφ]) ?_⟩
  intro ψ hψ
  have := hh ψ fun c => by rw [e1, hψ]
  rw [es] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [e2, hφ, e1, hψ]; ring

theorem st_d4_of (hP : PolynomialFunctionStatement p) (hL : CovectorEigenform p) (hGR : DerivationOnGradedPieces p) (hQL : FallingFactorialRaisesLength p)
    (hDEG : LengthFourPart p) (hALG : AlgebraicStep p) (hREL : RelationStatement p) (hCUS : CuspProperty p) (hPR : PrimitivityStatement p)
    (hSYM : InertiaSubgroupProperty p) (hEND : FinalStep p) (hS : SenOperatorBoundFirst p) : DepthFourStatement p := by
  intro H F _ _ _ _ _ _ ρ g n α β x hM hW c hc
  obtain ⟨R, b, hB, hN⟩ := hREL H F ρ g n α β x hM
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H F ρ _ _ hB
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ, hΘ⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H F ρ R b μ hB hμ 4 _ _ h1 h1
  have hGB := eigenvectorLinearPartsSpan_holds p H F ρ g n α β x hM hW c hc R b μ hB hμ
  have hWt := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.homSpannedByWeightsZeroOne_of_W01 p H F ρ hM.1.2.2.2.2.2 hW
  have hc' : ∀ c', ∃ (ξ β : W0 R 4 → ℂ_[p]) (γ : Fin R → ℂ_[p]), Low p 1 ξ ∧ Low p 3 β ∧
      tt p Θ ξ - ξ = truncMul ξ β - truncMul β ξ ∧
      (∀ i, ξ (s1 i) = lg p (mu0 p μ 4 (x c') - truncOne) (s1 i)) ∧
      ∀ i j, ξ (s2 i j) = lg p (mu0 p μ 4 (x c') - truncOne) (s2 i j) + ξ (s1 i) * γ j - γ i * ξ (s1 j) := by
    intro c'
    obtain ⟨f, -, -, -, -, -, hf, hat⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃.sectionAtConjugateCusp_holds p H F ρ n x hB.2.1 hB.2.2.1
      hB.2.2.2.2 hM.2.2 c' 1
    have hT := hGB.2 f c' 1 hf hat
    rw [one_mul, inv_one, mul_one] at hat
    exact hCUS H F ρ R b μ hB hμ Θ hΘ f (x c') hf hat hT
  choose ξ β' γ hξ hβ he l1 l2 using hc'
  refine hEND hP H F ρ R b μ hB hμ Θ hΘ ?_
  exact hALG hGR hQL hDEG R n Θ ξ β' (st_str p H F ρ g n α β x hM hW c hc R b μ hB hμ Θ hΘ)
    (hPR hP H F ρ R b μ hB hμ Θ hΘ)
    (hSYM hP hL H F ρ R b μ hB hμ hWt (hS H F ρ g n α β x hM hW c hc ⊤ inferInstance isOpen_univ 3) Θ hΘ)
    (fun c' => ⟨hξ c', hβ c', he c'⟩) (st_nondeg p ξ _ γ l1 l2 (hN μ hμ))

end
end AbsoluteGrothendieck.SenOperatorTraceBound.St
