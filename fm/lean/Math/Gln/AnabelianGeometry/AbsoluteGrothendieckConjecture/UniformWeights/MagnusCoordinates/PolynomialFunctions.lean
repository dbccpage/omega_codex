import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂

section
variable {V : Type} {R : ℕ}

def magnusCombination (μ : V → List (Fin R) → ℤ_[p]) (r : ℕ) : (W0 R r → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) where
  toFun d := fun v => ∑ w, d w * padicIntToComplexPadic p (μ v w.1)
  map_add' d d' := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c d := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem magnusCombination_apply (μ : V → List (Fin R) → ℤ_[p]) (r : ℕ) (d : W0 R r → ℂ_[p]) (v : V) :
    magnusCombination p μ r d v = ∑ w, d w * padicIntToComplexPadic p (μ v w.1) := rfl

theorem co_defect (μ : V → List (Fin R) → ℤ_[p]) (r : ℕ) (d : W0 R r → ℂ_[p])
    (B : padicInertiaSubgroup p → Matrix (W0 R r) (W0 R r) ℤ_[p]) (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (v v' : V)
    (h : ∀ w : W0 R r, μ v' w.1 = ∑ w', B σ w w' * μ v w'.1) :
    magnusCombination p μ r d v' - c * (σ • magnusCombination p μ r d v) =
      magnusCombination p μ r (fun w' => ∑ j, d j * repMatrixComplexPadic p B σ j w' - c * (σ • d w')) v := by
  have hs : σ • magnusCombination p μ r d v = ∑ w, σ • d w * padicIntToComplexPadic p (μ v w.1) := by
    show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ w, d w * padicIntToComplexPadic p (μ v w.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul]
    exact congrArg _ (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.inertia_smul_padicIntToComplexPadic p σ _)
  rw [hs]
  simp only [magnusCombination_apply, h, repMatrixComplexPadic, padicIntToComplexPadic, map_sum, map_mul, Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

variable [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem magnusCombination_injective (hμ : IsMagnusSeries₂ p b μ) (r : ℕ) : Function.Injective (magnusCombination p μ r) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro e he
  have hsp := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p V R b μ hμ r
  set L := Fintype.linearCombination ℂ_[p] e
  have hle : Submodule.span ℂ_[p] (Set.range (mu0 p μ r)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, Fintype.linearCombination_apply, mu0,
      smul_eq_mul]
    have h := congrFun he v
    rw [magnusCombination_apply, Pi.zero_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  rw [hsp] at hle
  funext w'
  have h1 := hle (Submodule.mem_top (x := Pi.single w' (1 : ℂ_[p])))
  simp only [LinearMap.mem_ker, L, Fintype.linearCombination_apply_single, one_smul] at h1
  exact h1

theorem magnusCombination_mem (hμ : IsMagnusSeries₂ p b μ) (r : ℕ) (d : W0 R r → ℂ_[p]) :
    magnusCombination p μ r d ∈ ContinuousKilledByDifferences p (V := V) (r + 1) := by
  have hio : Continuous fun z : ℤ_[p] => padicIntToComplexPadic p z := (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  refine ⟨continuous_finsetSum _ fun w _ => continuous_const.mul (hio.comp (hμ.1 w.1)), fun L hL y => ?_⟩
  have z : ∀ w : W0 R r, dif L (fun v => padicIntToComplexPadic p (μ (v * y) w.1)) = 0 := fun w => by
    have h0 := ((polynomialFunctionsSpan_holds p).1 V R b μ hμ).1 L w.1 y (by have := w.2; omega)
    have := dif_fun_map (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι.toAddMonoidHom L fun v => μ (v * y) w.1
    rw [h0, map_zero] at this
    exact this
  simp only [magnusCombination_apply, dif_fun_sum, dif_const_mul, z, mul_zero, Finset.sum_const_zero]

theorem exists_magnusCombination_eq [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (hP : ProP p V) (hF : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (r : ℕ) (φ : V → ℂ_[p])
    (hφ : φ ∈ ContinuousKilledByDifferences p (V := V) (r + 1)) : ∃ d, φ = magnusCombination p μ r d := by
  have hio : Continuous fun z : ℤ_[p] => padicIntToComplexPadic p z := (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  have hf := ((polynomialFunctionsSpan_holds p).2 V R b μ hP hF hμ).2 ℂ_[p] (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι hio r φ hφ.1
    fun w hw => dif_eq_zero_of_le_length (r + 1) φ hφ.2 _ (by simp only [bw, List.length_map]; omega)
  refine ⟨fun w => dif (bw b w.1) φ, funext fun v => ?_⟩
  rw [hf v, magnusCombination_apply]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

end
end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
