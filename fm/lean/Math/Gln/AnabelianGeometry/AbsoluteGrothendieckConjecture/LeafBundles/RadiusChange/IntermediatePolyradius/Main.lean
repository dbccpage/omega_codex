import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.IntermediatePolyradius.SmallerPolyradius

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries

noncomputable section

theorem exists_intermediate_polyradius_data : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.intermediatePolyradiusData := by
  intro C' _ _ g r r' hr' hrr' n m _ d κ hd X hXD hκ ρ _ hρ
  have hρ0 : ∀ i, 0 < ρ i := fun i => hr'.trans_le (hρ i).1
  have hr : 0 < r := hr'.trans_le hrr'
  obtain ⟨hsub, hgle⟩ :=
    tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) ρ hρ0 (fun i => (hρ i).2)
  have hdm := derivationMixedRadiusBound_thm C' g r hr d hd ρ (fun i => ⟨hρ0 i, (hρ i).2⟩) r' hr' (fun i => (hρ i).1)
  have hdρ : ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ := fun f hf => (hdm f hf).1
  have hD : ∀ a, scaledTateDerivation ρ d κ hdρ (subringInclusionHom hsub a) = subringInclusionHom hsub (X.D a) := by
    intro a
    apply Subtype.ext
    rw [scaledTateDerivation_val, subringInclusionHom_val, subringInclusionHom_val]
    exact (hXD a).symm
  refine ⟨dataAtSmallerPolyradius X hsub (scaledTateDerivation ρ d κ hdρ) (scaledTateDerivation_leib ρ d κ hdρ)
      (scaledTateDerivation_le ρ hρ0 d κ hdρ (fun f hf => (hdm f hf).2) hκ) hgle hD,
    dataAtSmallerPolyradius_ε0 _ _ _ _ _ _ _, fun i j => dataAtSmallerPolyradius_e _ _ _ _ _ _ _ i j, fun f => ?_,
    fun j i => dataAtSmallerPolyradius_U_col _ _ _ _ _ _ _ j i⟩
  rw [dataAtSmallerPolyradius_D]
  exact scaledTateDerivation_val ρ d κ hdρ f

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
