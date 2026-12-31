import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

section Cut

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]

def IsCurveGaloisAction {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L) : Prop :=
  (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
  (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
  (∀ g₁ i, ∃ j, (S i).1.comap (mA g₁).symm.toRingHom = (S j).1)

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def CuspInertiaSurjections {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (Si : Set ℕ) (S : Fin n → HPlace (HE.Cl K) L)
    (mA : HE.GK K → L ≃+* L) (N : Subgroup E) [N.Normal]
    (f : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* π.ker ⧸ N.subgroupOf π.ker) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
  (∀ i, ∃ W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S), twOverSet (HE.Cl K) L {S i} _ W.1) ∧
  (∀ i (W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S)), twOverSet (HE.Cl K) L {S i} _ W.1 →
    ∃ x : π.ker, (sigmaPlaceStabilizer W).map f =
      ((MulAut.conj x • (Subgroup.zpowers (c i)).topologicalClosure).map (QuotientGroup.mk' _))) ∧
  ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
    (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
    ∃ e : E, π e = g₁ ∧ ∀ σ σ', isSigmaConj gh σ σ' → ∀ x x' : π.ker,
      f σ = QuotientGroup.mk x → f σ' = QuotientGroup.mk x' → (x' : E) * (e * (x : E) * e⁻¹)⁻¹ ∈ N

def SolvesEveryFiniteLevel {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (Si : Set ℕ) (S : Fin n → HPlace (HE.Cl K) L)
    (mA : HE.GK K → L ≃+* L) : Prop :=
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
    ∃ f : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si S mA N f

def OpIdx (G : Type) [Group G] [TopologicalSpace G] (m : ℕ) : Set (Subgroup G) :=
  {H | IsOpen (H : Set G) ∧ H.index ≤ m}

end Cut

end ProSigmaTower
end G
end PadicSections
