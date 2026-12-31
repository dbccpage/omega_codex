import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeProduct.FreeProPGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_hom_padicInt_eq_of_eq_on_basis {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    (hF : IsFreeProPBasis p ⊤ R b) (l1 l2 : V → ℤ_[p]) (c1 : Continuous l1) (c2 : Continuous l2)
    (a1 : ∀ u v, l1 (u * v) = l1 u + l1 v) (a2 : ∀ u v, l2 (u * v) = l2 u + l2 v)
    (he : ∀ i, l1 (b i) = l2 (b i)) (v : V) : l1 v = l2 v := by
  have := freeProP_hom_ext_of_basis p hF (Multiplicative ℤ_[p]) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p)
    (MonoidHom.mk' (fun v => Multiplicative.ofAdd (l1 v)) (fun u v => by rw [a1]; rfl))
    (MonoidHom.mk' (fun v => Multiplicative.ofAdd (l2 v)) (fun u v => by rw [a2]; rfl))
    (continuous_ofAdd.comp c1) (continuous_ofAdd.comp c2)
    (fun i => congrArg Multiplicative.ofAdd (he i))
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun this v)

section
variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem magnus_linear_coeff_mul (hμ : IsMagnusSeries₂ p b μ) (u v : V) (i : Fin R) :
    μ (u * v) [i] = μ u [i] + μ v [i] := by
  rw [hμ.2.2.1]
  simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]

theorem lin1_gen (hμ : IsMagnusSeries₂ p b μ) (i : Fin R) :
    seriesLinearPart (mu0 p μ 2 (b i : V)) = Pi.single i 1 := by
  funext k
  simp only [seriesLinearPart, mu0, hμ.2.2.2 i, wordSeriesOnePlusX, Pi.single_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

variable {V' : Type} [Group V'] [TopologicalSpace V'] {R' : ℕ} {b' : Fin R' → (⊤ : Subgroup V')}
  {μ' : V' → List (Fin R') → ℤ_[p]} {ι : V' →* V} {L : W0 R 2 → W0 R' 2 → ℤ_[p]}

theorem magnus_linear_coeff_map_eq_sum (hF : IsFreeProPBasis p ⊤ R' b') (hμ' : IsMagnusSeries₂ p b' μ') (hμ : IsMagnusSeries₂ p b μ)
    (hι : Continuous ι) (v : V') (i : Fin R) :
    μ (ι v) [i] = ∑ i', μ' v [i'] * μ (ι (b' i')) [i] := by
  refine continuous_hom_padicInt_eq_of_eq_on_basis p hF (fun v => μ (ι v) [i]) (fun v => ∑ i', μ' v [i'] * μ (ι (b' i')) [i])
    ((hμ.1 [i]).comp hι) (continuous_finsetSum _ fun i' _ => (hμ'.1 [i']).mul continuous_const)
    (fun u v => by simp only [map_mul, magnus_linear_coeff_mul p hμ])
    (fun u v => by simp only [magnus_linear_coeff_mul p hμ', add_mul, Finset.sum_add_distrib])
    (fun k => ?_) v
  simp only [hμ'.2.2.2 k, wordSeriesOnePlusX]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem linZ_apply_emptyWord (hS : SpanningStatement p) (hμ' : IsMagnusSeries₂ p b' μ') (hμ : IsMagnusSeries₂ p b μ)
    (hL : ∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1) (u : W0 R' 2 → ℂ_[p]) :
    linZ p L u emptyWord = u emptyWord := by
  have : (LinearMap.proj emptyWord : (W0 R 2 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ padicMatrixLinearMap p L =
      LinearMap.proj emptyWord := LinearMap.ext_on (hS V' R' b' μ' hμ' 2) (by
    rintro _ ⟨v, rfl⟩
    show linZ p L (mu0 p μ' 2 v) emptyWord = mu0 p μ' 2 v emptyWord
    rw [padicMatrix_apply_magnusTruncation p hL, magnusTruncation_emptyWord p hμ, magnusTruncation_emptyWord p hμ'])
  exact LinearMap.congr_fun this u

theorem exists_linearMap_linearPart_linZ (hS : SpanningStatement p) (hF : IsFreeProPBasis p ⊤ R' b') (hμ' : IsMagnusSeries₂ p b' μ')
    (hμ : IsMagnusSeries₂ p b μ) (hι : Continuous ι)
    (hL : ∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1) :
    ∃ Λ : (Fin R' → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]), ∀ u, seriesLinearPart (linZ p L u) = Λ (seriesLinearPart u) := by
  refine ⟨∑ i', (LinearMap.proj i').smulRight (seriesLinearPart (mu0 p μ 2 (ι (b' i')))), fun u => ?_⟩
  have : topLin1 p R ∘ₗ padicMatrixLinearMap p L =
      (∑ i', (LinearMap.proj i').smulRight (seriesLinearPart (mu0 p μ 2 (ι (b' i'))))) ∘ₗ topLin1 p R' :=
    LinearMap.ext_on (hS V' R' b' μ' hμ' 2) (by
      rintro _ ⟨v, rfl⟩
      show seriesLinearPart (linZ p L (mu0 p μ' 2 v)) = (∑ i', (LinearMap.proj i').smulRight
        (seriesLinearPart (mu0 p μ 2 (ι (b' i'))))) (seriesLinearPart (mu0 p μ' 2 v))
      rw [padicMatrix_apply_magnusTruncation p hL]
      funext i
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seriesLinearPart, mu0]
      rw [magnus_linear_coeff_map_eq_sum p hF hμ' hμ hι]
      exact (map_sum (rankOneBaseCp p).ι _ _).trans (Finset.sum_congr rfl fun _ _ => map_mul _ _ _))
  exact LinearMap.congr_fun this u
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
