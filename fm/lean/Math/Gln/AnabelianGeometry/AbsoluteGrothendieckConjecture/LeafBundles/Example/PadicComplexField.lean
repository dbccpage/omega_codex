import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.GaloisDataReduction

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexMinimalGaloisData (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G ℂ_[p]] : Type :=
  minimalGaloisData p ℂ_[p] G

def padicToPadicComplex : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]

theorem padicToPadicComplex_norm (a : ℚ_[p]) : ‖padicToPadicComplex p a‖ = ‖a‖ := norm_algebraMap' ℂ_[p] a

theorem complexPadic_norm_prime : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
