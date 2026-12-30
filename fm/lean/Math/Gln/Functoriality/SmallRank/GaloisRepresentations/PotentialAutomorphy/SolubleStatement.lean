import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
def CyclicBaseChangeOfSelfTwist : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → π.tw η = π → ∃ (m : ℕ) (π' : Cusp k' (Fin m)), n = m * d ∧
    π'.Unitary ∧ π'.cj σ ≠ π' ∧ IsWeakLifting π fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm
def AutomorphySolubleDescentOdd : Prop := ∀ (n : ℕ) (F F' : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)), Odd n →
  TR F → TR F' → SolStep F F' →
  (∀ E₀, ImaginaryQuadratic E₀ → IsRep (Gal (F ⊔ E₀)) R → PolOdd (F ⊔ E₀) (gen R) → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (Aut (F ⊔ E₀) ι (gen R) ↔ Aut (F' ⊔ E₀) ι (gen R))) ∧
  ∀ e, IsRep (Gal F) R → PolOddE F e (gen R) → Irr (Gal F') (gen R) →
    (IsAutomorphicTotallyReal F e ι (gen R) ↔ IsAutomorphicTotallyReal F' e ι (gen R))
def AutomorphyInductionPrime : Prop := ∀ (n d : ℕ) (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (r : Rep n (Ol l))
  (R : Rep (n * d) (Ol l)), d.Prime → Odd n → Odd d → TR F → ImaginaryQuadratic E₀ → TensorProductLifting.Cyc d F F' E₀ σ →
  IsRep (Gal (F' ⊔ E₀)) r → Irr (Gal (F' ⊔ E₀)) (gen r) → IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R →
  Aut (F ⊔ E₀) ι (gen R) → Aut (F' ⊔ E₀) ι (twE (gen r) ((n * d - n) / 2 : ℕ))
structure SolubleAutomorphy : Prop where
  K : GaloisRepresentationFacts
  B : Bas
  W : WeilGroupTheorems
  G : GlobalGLTheorems
  p : PolarizedGaloisRepExistence
  art : T.ArtinFiniteOrderGaloisToHeckeCharacter
  cyc : T.CycOf
  cft : WeilDeligneTheory.CFT
  alg : WeilDeligneTheory.LocAlg
  aw : CyclicBaseChangeWeak
  a51 : WeakLiftingIsStrong
  ab : CyclicBaseChangeOfSelfTwist
end AutomorphicRepresentationsGL
