import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain ArtinSoluble ArtinSoluble.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.SmoothPartLocalComponent

theorem loc_eq {K : Type} [Field K] [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (w : AdelicSymplecticBasics.Pl K)
    (x : (AdelicSymplecticBasics.Fv K w)ˣ) : η.loc w x = η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x) := by
  exact Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv K w)ˣ →* ℂˣ => ∀ y, c y = η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y))
    ⟨η.χ.comp (AutomorphicRepresentationsGL.jIH w), fun _ => rfl⟩ x

theorem smAtEq {p : ℕ} [Fact p.Prime] : ArtinAllFieldsProofs.Z.G.SmoothPartLocalEq (p := p) := by
  unfold ArtinAllFieldsProofs.Z.G.SmoothPartLocalEq
  intro ι K _ _ S χ k η h w x hx
  have e := ArtinAllFieldsLemmas.SmoothPartLocalNorm.smoothPartAt_eq_inv ι S χ k (w := w) (x := x)
    (y := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 x hx)).2) ?_ ?_
  · rw [e, h, loc_eq η w]
    apply ι.injective
    exact Classical.epsilon_spec (p := fun z : ℂ => ι z = ι (η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 x hx)) : ℂ)) ⟨_, rfl⟩
  · show Function.update (fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) v) w x w = x
    exact Function.update_self ..
  · intro w' hw'
    show Function.update (fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) v) w x w' = 1
    rw [Function.update_of_ne hw']
    rfl

end ArtinAllFieldsLemmas.SmoothPartLocalComponent

theorem ArtinAllFieldsProofs.Z.G.smoothPartLocalEqAllPrimes_holds : ArtinAllFieldsProofs.Z.G.SmoothPartLocalEqAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.SmoothPartLocalEqAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.SmoothPartLocalComponent.smAtEq
