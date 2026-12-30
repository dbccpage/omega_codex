import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComponentFan
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.OpenConeFanExistence
open ArtinGalois.Z

def IsOpenPointedConvexCone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ (0 : E) ∉ Ω ∧ (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω) ∧
  ∀ x ∈ closure Ω, -x ∈ closure Ω → x = 0

def RaysProper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) : Prop :=
  (∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) ∧ ∀ C ⊆ Ω, IsCompact C →
    {γ | ∃ x ∈ C, ∃ y ∈ C, ∃ t : ℝ, 0 < t ∧ act γ x = t • y}.Finite

def Adm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) (𝒱 : Set (Set E)) : Prop :=
  (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ Ω ∧ ∀ x ∈ V, ∀ t : ℝ, 0 < t → t • x ∈ V) ∧ (∀ γ, ∀ V ∈ 𝒱, (act γ) '' V ∈ 𝒱) ∧
  Ω ⊆ ⋃₀ 𝒱

def openConeOfTuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (s : Fin n → E) : Set E :=
  {y | ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ y = ∑ i, t i • s i}

def fc {E : Type} {n : ℕ} (e : n = n - 1 + 1) (s : Fin n → E) (k : Fin (n - 1 + 1)) : Fin (n - 1) → E :=
  fun a => s (e ▸ k.succAbove a)

def OFanGen : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) (G : Type) [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)), IsOpenPointedConvexCone Ω → RaysProper act Ω → Adm act Ω 𝒱 →
    ∃ S : Set (Fin n → E),
      (∀ γ, ∀ s ∈ S, (fun i => act γ (s i)) ∈ S) ∧
      (∀ s ∈ S, b0.det s ≠ 0 ∧ (∀ i, s i ∈ Ω) ∧ ∃ V ∈ 𝒱, ∀ i, s i ∈ V) ∧
      (∀ y ∈ Ω, ∃ s ∈ S, y ∈ closure (openConeOfTuple s)) ∧
      (∀ s ∈ S, ∀ s' ∈ S, (openConeOfTuple s ∩ openConeOfTuple s').Nonempty → s = s') ∧
      (∀ y ∈ Ω, ∃ V ∈ nhds y, {s | s ∈ S ∧ (closure (openConeOfTuple s) ∩ V).Nonempty}.Finite) ∧
      (∀ (e : n = n - 1 + 1), 0 < n - 1 → ∀ s ∈ S, ∀ k, ∃ s' ∈ S, s' ≠ s ∧ fc e s' k = fc e s k ∧
        b0.det s' * b0.det s < 0 ∧
        ∀ s'' ∈ S, ∀ k'', fc e s'' k'' = fc e s k → (s'' = s ∧ k'' = k) ∨ (s'' = s' ∧ k'' = k))

def StabRaysProper : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), X.Std → ∀ (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (C : Set X.H),
    C ⊆ X.cone → IsCompact C →
    {g : GL (Fin N) K | iK K N g • q = q ∧ ∃ x ∈ C, ∃ y ∈ C, ∃ t : ℝ, 0 < t ∧ X.act g x = t • y}.Finite

def CFanJ2 : Prop := OFanGen → StabRaysProper → ArtinGalois.FineOrderedFan.CFanEx
end ArtinGalois.OpenConeFanExistence
