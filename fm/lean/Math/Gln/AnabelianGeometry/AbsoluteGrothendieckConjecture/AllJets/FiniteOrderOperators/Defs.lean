import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
noncomputable section
variable {G K : Type} [Group G] [Field K] {g : ℕ} (b : Fin g × Bool → G)

def rightTranslationEnd (u : G) : Module.End K (G → K) := LinearMap.funLeft K K fun w => w * u
def generatorDifference (r : Fin g × Bool) : Module.End K (G → K) := rightTranslationEnd (b r) - 1
def relatorCoordinate (r : Fin g × Bool) : Module.End K (G → K) := if r.2 then generatorDifference b (r.1, false) else -generatorDifference b (r.1, true)
def curlComponent (r s t : Fin g × Bool) : Module.End K (G → K) :=
  (if t = r then relatorCoordinate b s else 0) - if t = s then relatorCoordinate b r else 0
def commutatorValueOperator (r s i j : Fin g × Bool) : Module.End K (G → K) := generatorDifference b i * curlComponent b r s j - generatorDifference b j * curlComponent b r s i

structure CommutatorFunctionalRelations (U : Set (G → K))
    (ν : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (G → K) →ₗ[K] K) : Prop where
  a1 : ∀ P ∈ U, ∀ r s i j, ν s r i j P = -ν r s i j P
  a2 : ∀ P ∈ U, ∀ r s i j, ν r s j i P = -ν r s i j P
  c1 : ∀ P ∈ U, ∀ r s t i j, ν r s i j (relatorCoordinate b t P) + ν s t i j (relatorCoordinate b r P) + ν t r i j (relatorCoordinate b s P) = 0
  c2 : ∀ P ∈ U, ∀ r s i j k, ν r s i j (generatorDifference b k P) + ν r s j k (generatorDifference b i P) + ν r s k i (generatorDifference b j P) = 0
  dv : ∀ P ∈ U, ∀ s i j, ∑ r, ν r s i j (generatorDifference b r P) = 0

def FunctionalsProportionalToCommutator : Prop := ∀ (G K : Type) [Group G] [Field K] [CharZero K] (g : ℕ) (b : Fin g × Bool → G)
    (X : Fin g × Bool → G → K) (U : Subalgebra K (G → K))
    (ν : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (G → K) →ₗ[K] K), 2 ≤ g →
    (∀ r : Fin g × Bool, X r ∈ U ∧ (∀ u v : G, X r (u * v) = X r u + X r v) ∧
      ∀ s : Fin g × Bool, X r (b s) = if r = s then 1 else 0) → CommutatorFunctionalRelations b (U : Set (G → K)) ν →
    ∃ κ : K, ∀ (J : Type) (S : Finset J) (y : J → G → K), S.card ≤ 2 →
      (∀ a ∈ S, y a ∈ Submodule.span K (Set.range X)) → ∀ r s i j : Fin g × Bool,
        ν r s i j (∏ a ∈ S, y a) = κ * commutatorValueOperator b r s i j (∏ a ∈ S, y a) 1

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
