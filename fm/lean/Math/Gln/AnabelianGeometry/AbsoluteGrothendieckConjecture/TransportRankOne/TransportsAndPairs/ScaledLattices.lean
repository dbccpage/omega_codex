import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Basic

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem form_smul_left₃ {h : ℕ} (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem galois_smul_prime_pow_mul (σ : padicAbsGaloisGroup p) (n : ℕ) (b : ℂ_[p]) :
    σ • ((p : ℂ_[p]) ^ n * b) = (p : ℂ_[p]) ^ n * σ • b := by
  have h7 : σ • ((p : ℂ_[p]) ^ n * b) = σ • ((p : ℂ_[p]) ^ n) * σ • b := smul_mul' σ _ _
  have h6 : σ • ((p : ℂ_[p]) ^ n) = (p : ℂ_[p]) ^ n := (smul_pow' σ _ _).trans
    (congrArg (· ^ n) (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) p))
  rw [h7, h6]

open Classical in
theorem latticeMatrix_scaled_of_block {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1}
    {z1' : Pt M1'} (s : Step z z') (s1 : Step z1 z1') (y' : Sym M' M1')
    (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (n : ℕ)
    (hL : y'.Lat z' z1' N') (hB : s.Blk s1 N') : y'.Lat (s.pt n) (s1.pt n) N' := by
  refine ⟨hL.1, hL.2.1, fun l a => ?_⟩
  have h3 := hL.2.2 l a
  simp only [Step.pt, Pt.scale, form_smul_left₃]
  rw [h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : N' l j = 0
  · simp [h0]
  · have hb : (l ∈ Set.range s1.ι ↔ j ∈ Set.range s.ι) := by
      by_contra hc
      exact h0 (hB l j (by tauto))
    by_cases hj : j ∈ Set.range s.ι
    · rw [if_pos (hb.2 hj), if_pos hj, one_mul, one_mul]
    · have hl : l ∉ Set.range s1.ι := fun h => hj (hb.1 h)
      rw [if_neg hl, if_neg hj, galois_smul_prime_pow_mul]
      ring

end
end AbsoluteGrothendieck.TransportRankOne.Pair
