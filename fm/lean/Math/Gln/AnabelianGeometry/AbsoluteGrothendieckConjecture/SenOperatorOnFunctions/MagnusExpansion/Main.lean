import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Expansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem magnusExpansion_holds₂ : MagnusExpansion p := by
  intro V _ _ _ _ _ _ R b hP hF
  refine ⟨eq_univ_of_isClosed_of_mul_right_mem p hP hF, eq_univ_of_isClosed_of_mul_left_mem p hP hF, fun μ hμ j => ⟨?_, ?_, ?_⟩⟩
  · intro g hg h0 v
    have key := eq_zero_of_dif_eq_zero p (eq_univ_of_isClosed_of_mul_left_mem p hP hF) j
      (fun z => g z - ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) g * padicIntToComplexPadic p (μ z s.1))
      (hg.sub (continuous_finsetSum _ fun s _ => continuous_const.mul
        ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (hμ.1 s.1)))) ?_ ?_ v
    · exact sub_eq_zero.1 key
    · intro l hl
      rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sub, AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sum, h0 l hl, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul, dif_magnusCoeff_eq_zero_of_length_lt p hμ l s.1 (by have := s.2; omega), mul_zero]
    · intro s hs
      rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sub, AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sum, sub_eq_zero]
      simp only [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul, dif_generators_magnusCoeff p hμ]
      rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro t _ ht
        rw [if_neg (fun e => ht (Subtype.ext e)), mul_zero]
      · simp
  · intro s hs l hl y
    have e1 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.denseSubmonoid_low p hμ l s y (by omega)
    have e2 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_map (AddMonoidHom.mk' (padicIntToComplexPadic p) fun x y => by
      simp only [padicIntToComplexPadic, map_add]) l (fun z => μ (z * y) s)
    simp only [AddMonoidHom.mk'_apply] at e2
    rw [e2, e1]; simp [padicIntToComplexPadic]
  · exact AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span_m p (RingHom.id ℤ_[p]) hμ j

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
