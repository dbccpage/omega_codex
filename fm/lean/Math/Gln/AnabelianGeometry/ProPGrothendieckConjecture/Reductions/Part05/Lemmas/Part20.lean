import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (ComplexAutomorphismsOver IntegersInComplex To AutomorphismCondition₂)
theorem tenthReduction_of_hypothesis (pe : PE) : RS := by
  rintro F F' p _ e r u hu hi ⟨E, g, A, ι, j, al, rm, ⟨c, c1, c2⟩, ⟨S, pg⟩, nl⟩
  have fx : ∀ S σ, HilbertEigenformVarieties.Fix S σ.toRingEquiv → HilbertEigenformVarieties.Fix S (u σ).toRingEquiv := fun S σ h x m => (hu σ x).trans (h x m)
  have ii : ∀ σ, AutomorphismCondition₂ e (u σ) ↔ AutomorphismCondition₂ e σ := fun σ => by simp only [AutomorphismCondition₂, hu]
  refine ⟨E, g, ⟨A.Λ, A.α.comp u, A.pol⟩, ι, j, fun σ => (funext (hu σ) : ⇑(u σ) = σ) ▸ al (u σ), ⟨rm.fin, rm.dim, rm.real, fun t => ⟨(rm.hom t).1, fun σ => (rm.hom t).2 _⟩,
    fun x o => (rm.op x o).imp fun S h σ f => h _ (fx S σ f)⟩, ⟨c, c1, fun x a => ⟨(c2 x a).1, (c2 x a).2.1, (c2 x a).2.2.1, fun σ => (c2 x a).2.2.2 _⟩⟩,
    ⟨S, fun σ i f => pg _ ((ii σ).2 i) (fx S σ f)⟩, ?_⟩
  rintro j₂ r₂ ⟨d, d1, d2⟩ v v0
  obtain ⟨s, hs⟩ := (pe F g A E ι 2 rm).2.1 j₂ d ⟨d1, fun x a => ⟨(d2 x a).1, (d2 x a).2.1, (d2 x a).2.2.1⟩⟩
  obtain ⟨σ, i, h⟩ := nl j₂ s ⟨d, d1, fun x a => ⟨(d2 x a).1, (d2 x a).2.1, (d2 x a).2.2.1, hs x a⟩⟩ v v0
  obtain ⟨τ, rfl⟩ := hi σ i
  have : (r₂ τ).mulVecLin = (s (u τ)).mulVecLin := LinearMap.ext_on d1 (by
    rintro _ ⟨x, a, rfl⟩
    exact ((d2 x a).2.2.2 τ).symm.trans (hs x a _))
  exact ⟨τ, (ii τ).1 i, fun k o => h k ((DFunLike.congr_fun this v).symm.trans o)⟩
end ProPGrothendieck.GrothendieckReductions.S
