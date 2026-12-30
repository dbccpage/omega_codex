import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.ConeFan
import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.ProperOnRays
import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.PolyhedralFanStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.OrderedFanSubdivision
open ArtinGalois.OpenConeFanExistence
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Good {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)) (S : Set (Fin n → E)) : Prop :=
  (∀ γ, ∀ s ∈ S, (fun i => act γ (s i)) ∈ S) ∧
  (∀ s ∈ S, b0.det s ≠ 0 ∧ (∀ i, s i ∈ Ω) ∧ ∃ V ∈ 𝒱, ∀ i, s i ∈ V) ∧
  (∀ y ∈ Ω, ∃ s ∈ S, y ∈ closure (openConeOfTuple s)) ∧
  (∀ s ∈ S, ∀ s' ∈ S, (openConeOfTuple s ∩ openConeOfTuple s').Nonempty → s = s') ∧
  (∀ y ∈ Ω, ∃ V ∈ nhds y, {s | s ∈ S ∧ (closure (openConeOfTuple s) ∩ V).Nonempty}.Finite) ∧
  (∀ (e : n = n - 1 + 1), 0 < n - 1 → ∀ s ∈ S, ∀ k, ∃ s' ∈ S, s' ≠ s ∧ fc e s' k = fc e s k ∧
    b0.det s' * b0.det s < 0 ∧
    ∀ s'' ∈ S, ∀ k'', fc e s'' k'' = fc e s k → (s'' = s ∧ k'' = k) ∨ (s'' = s' ∧ k'' = k))
end

def OrdSub : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) (G : Type) [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)) (F : Set (List E)),
    ArtinGalois.TFan.OpenCone Ω → ArtinGalois.TFan.IsSimplicialFan Ω F → ArtinGalois.TFan.Inv act F → ArtinGalois.TFan.FanSubordinate F 𝒱 →
    ∃ S : Set (Fin n → E), Good b0 Ω act 𝒱 S

def OFanGenJ : Prop := ArtinGalois.TFan.PFanRays → OrdSub → ArtinGalois.OpenConeFanExistence.OFanGen
end ArtinGalois.OrderedFanSubdivision
