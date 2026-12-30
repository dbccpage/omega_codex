import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence

namespace AbsoluteGrothendieck.UniformWeights.TwistedJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem semisimple_mono_of_le {R n j j' : ℕ} {T : (W0 R n → ℂ_[p]) → W0 R n → ℂ_[p]} (h : j' ≤ j)
    (hT : SSm p T j) : SSm p T j' := by
  obtain ⟨m, e, k, h1, h2⟩ := hT
  exact ⟨m, e, k, fun l w hw => h1 l w (hw.trans_le h), fun v =>
    (h2 v).imp fun t ht w hw => ht w (hw.trans_le h)⟩

section
variable {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {ρ : H →* MulAut V} {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem j2_der (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) (f : H → V) (hf : Coc p ρ f) (n : ℕ) :
    ∃ (Θ Θr Θc : W0 R n → W0 R n → ℂ_[p]) (ℓ : W0 R n → ℂ_[p]),
      Der p ρ μ n (fun _ => 1) (fun _ => 1) Θ ∧ Der p ρ μ n (fun _ => 1) f Θr ∧ Der p ρ μ n f f Θc ∧
      IsDerivationWithoutConstantTerm p Θ ∧ ℓ emptyWord = 0 ∧ (infiniteMatrixMulVec p Θr = fun y => infiniteMatrixMulVec p Θ y - truncMul y ℓ) ∧
      infiniteMatrixMulVec p Θc = fun y => infiniteMatrixMulVec p Θ y + truncMul ℓ y - truncMul y ℓ := by
  have h1 := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.cocycle_const_one p (ρ := ρ) hB.2.1
  have hEX := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H V ρ R b μ hB hμ n
  have hL := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.derivativeLeibnizRule_holds p H V ρ R b μ hμ n
  obtain ⟨-, hnil, hfix, -⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.cuspSections_basicProperties_holds p H V ρ R b μ hμ
  obtain ⟨Θ, d⟩ := hEX _ _ h1 h1
  obtain ⟨Θl, dl⟩ := hEX _ _ hf h1
  obtain ⟨Θr, dr⟩ := hEX _ _ h1 hf
  obtain ⟨Θc, dc⟩ := hEX _ _ hf hf
  have e0 : infiniteMatrixMulVec p Θc truncOne = 0 := by
    rw [← magnusTruncation_one p hμ n]
    exact hfix n f f Θc dc 1 ⟨H, hB.2.1, le_rfl, fun σ _ => by simp⟩
  have e1 := fun y => hL _ _ _ _ _ _ dl dr dc truncOne y
  have e2 := fun x => hL _ _ _ _ _ _ d dr dr x truncOne
  simp only [truncOne_truncMul, truncMul_truncOne] at e1 e2
  have e3 : infiniteMatrixMulVec p Θr truncOne = -infiniteMatrixMulVec p Θl truncOne := by
    have := e1 truncOne
    rw [e0, truncMul_truncOne] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have e4 : ∀ y, infiniteMatrixMulVec p Θr y = infiniteMatrixMulVec p Θ y - truncMul y (infiniteMatrixMulVec p Θl truncOne) := fun y => by
    rw [e2, e3, ← neg_one_smul ℂ_[p], truncMul_smul, neg_one_smul, sub_eq_add_neg]
  refine ⟨Θ, Θr, Θc, infiniteMatrixMulVec p Θl truncOne, d, dr, dc, ⟨hL _ _ _ _ _ _ d d d, hnil n _ _ Θ d⟩,
    hnil n _ _ Θl dl _, funext e4, funext fun y => ?_⟩
  rw [e1, e4]
  abel

theorem j2_c (hC : DiagonalizableOfWeightOneEigenvector p) (hK : Lnk_Cut p) (hG : Log_Cut p) (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ)
    (f : H → V) (hf : Coc p ρ f) (z : V) (hz : z ≠ 1) (hA : TwistActsByCharacterPower p ρ f z)
    (h : ∀ j, SpT p ρ (fun _ => 1) (fun _ => 1) j) (j : ℕ) : SpT p ρ f f j := by
  have h1 := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨d, hd, hξ⟩ := hG H V ρ R b μ hB hμ f z hz hA
  obtain ⟨Θ, Θr, Θc, ℓ, d0, -, dc, hD, hl, -, ec⟩ := j2_der p hB hμ f hf (j + d)
  obtain ⟨ξ, x1, x2, x3⟩ := hξ (j + d) Θc (by omega) dc
  have s0 := (hK H V ρ R b μ hB hμ (j + d) (j + d + 1) _ _ Θ h1 h1 d0 le_rfl).2 (h _)
  have s1 := hC R (j + d) d Θ ℓ ξ hD s0 hl hd x1 x2 (by rw [ec] at x3; exact x3)
  refine (hK H V ρ R b μ hB hμ (j + d) j f f Θc hf hf dc (by omega)).1 ?_
  rw [ec]
  exact semisimple_mono_of_le p (by omega) s1

theorem j2_d (hD : DiagonalizableSubRightMul p) (hK : Lnk_Cut p) (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) (hR : 2 ≤ R)
    (g : H → V) (hg : Coc p ρ g) (h : ∀ j, SpT p ρ (fun _ => 1) (fun _ => 1) j)
    (h' : ∀ j, SpT p ρ g g j) (j : ℕ) : SpT p ρ (fun _ => 1) g j := by
  have h1 := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ, Θr, Θc, ℓ, d0, dr, dc, hDn, hl, er, ec⟩ := j2_der p hB hμ g hg j
  have s0 := (hK H V ρ R b μ hB hμ j (j + 1) _ _ Θ h1 h1 d0 le_rfl).2 (h _)
  have s1 := (hK H V ρ R b μ hB hμ j (j + 1) _ _ Θc hg hg dc le_rfl).2 (h' _)
  rw [ec] at s1
  refine (hK H V ρ R b μ hB hμ j j _ _ Θr h1 hg dr (by omega)).1 ?_
  rw [er]
  exact hD R j Θ ℓ hR hDn s0 hl s1

end

end
end AbsoluteGrothendieck.UniformWeights.TwistedJets
