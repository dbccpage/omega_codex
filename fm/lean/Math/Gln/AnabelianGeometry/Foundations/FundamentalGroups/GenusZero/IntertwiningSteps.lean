import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.LastMarkedElement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2

def IntertwinesConjugation₂ {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] {E' : Type} [Group E']
    [TopologicalSpace E'] (π : E →* G) (π' : E' →* G) (be : π.ker ≃ₜ* π'.ker) (e : E) (e' : E') :
    Prop :=
  ∀ x y : π.ker, (y : E) = e * (x : E) * e⁻¹ → (be y : E') = e' * (be x : E') * e'⁻¹

def ConjugatePowerAutomorphismProperty : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 3 ≤ n) (D : Type) [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] (y : Fin n → D)
    (ch : Fin (n - 1) → D →* Multiplicative ℤ_[l]),
    GenusZeroNumberField.IsMarkedProLGroup l D (fun i : Fin (n - 1) => y (Fin.castLE (Nat.sub_le n 1) i)) ch →
    (∀ i, IsUnit (Multiplicative.toAdd (ch i (y ⟨n - 1, by omega⟩)))) →
  ∀ (φ : D ≃ₜ* D) (Q : ℕ), (∀ i : Fin n, ∃ f : D,
      (NrLE.ZpowersClosure y i).map φ.toMulEquiv.toMonoidHom ≤ MulAut.conj f • NrLE.ZpowersClosure y i) →
    (∃ g : D, φ (y ⟨0, by omega⟩) = g * y ⟨0, by omega⟩ ^ Q * g⁻¹) →
    ∀ i : Fin (n - 1), ∃ g : D,
      φ (y (Fin.castLE (Nat.sub_le n 1) i)) = g * y (Fin.castLE (Nat.sub_le n 1) i) ^ Q * g⁻¹

def TypeZeroKernelTrivialCentre : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (F : Subgroup E'), IsClosed (F : Set E') →
  ∀ c' : Fin n → F, GenusZeroNumberField.IsMarkedKernelTypeZero l F c' → ∀ z : F, (∀ y : F, z * y = y * z) → z = 1

def MatchesDifferByInnerAutomorphism : Prop :=
  MarkedProLActionRigidity → TypeZeroMarkedProperties → LastMarkedUnitValue → ConjugatePowerAutomorphismProperty →
  ∀ (l n : ℕ), l.Prime → 3 ≤ n →
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' → GenusZeroNumberField.IsMarkedKernelTypeZero l π'.ker c' →
  ∀ DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ), (∀ t ∈ DD, 2 ≤ t.2.2 ∧ GenusZeroNumberField.IsMatchWithExponent π π' c c' t.1 t.2.1 t.2.2) →
  ∀ G0 : Subgroup G, IsOpen (G0 : Set G) → G0.Normal → GenusZeroNumberField.Den π π' DD G0 → GenusZeroNumberField.Gen π π' DD →
  ∀ t0 ∈ DD, ∀ t ∈ DD, ∃ f : π'.ker, ∀ x, t.2.1 x = f * t0.2.1 x * f⁻¹

def Out : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ {n : ℕ} (c : Fin n → π.ker) (c' : Fin n → π'.ker) (DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ))
    (be0 : π.ker ≃ₜ* π'.ker), (∀ t ∈ DD, GenusZeroNumberField.IsMatchWithExponent π π' c c' t.1 t.2.1 t.2.2) →
    (∀ t ∈ DD, ∃ f : π'.ker, ∀ x, t.2.1 x = f * be0 x * f⁻¹) → GenusZeroNumberField.Gen π π' DD →
  ∀ e : E, ∃ e' : E', π' e' = π e ∧ IntertwinesConjugation₂ π π' be0 e e'

def Iso : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' → ∀ be0 : π.ker ≃ₜ* π'.ker,
    (∀ e : E, ∃ e' : E', π' e' = π e ∧ IntertwinesConjugation₂ π π' be0 e e') →
    (∀ z : π'.ker, (∀ y : π'.ker, z * y = y * z) → z = 1) →
    ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = be0 x

end Nf0SL2

theorem matchExtensionOfRigidityUnit_of_steps (hIn : Nf0SL2.MatchesDifferByInnerAutomorphism) (hOut : Nf0SL2.Out) (hIso : Nf0SL2.Iso)
    (hCt : Nf0SL2.TypeZeroKernelTrivialCentre) (hCu : Nf0SL2.ConjugatePowerAutomorphismProperty) : MatchExtensionOfRigidityUnit := by
  intro hW hT hT2 l n hl hn G _ _ _ _ _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' h1 h2 h3 h4 c c' hk hk'
    hty DD hDD G0 hG0 hG0n hD hG t ht
  have hin := hIn hW hT hT2 hCu l n hl hn G E E' π π' h1 h2 h3 h4 c c' hk hk' hty DD hDD G0 hG0
    hG0n hD hG t ht
  refine ⟨?_, hin⟩
  have hc : IsClosed (π'.ker : Set E') := by
    rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage h3
  have hz := hCt l n hl hn E' π'.ker hc c' hty
  exact hIso G E E' π π' h1 h2 h3 h4 t.2.1
    (hOut G E E' π π' h1 h2 h3 h4 c c' DD t.2.1 (fun t ht => (hDD t ht).2) hin hG) hz

end G
end PadicSections
