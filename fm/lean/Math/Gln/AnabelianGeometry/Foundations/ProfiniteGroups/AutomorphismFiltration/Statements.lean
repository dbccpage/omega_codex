import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

def zA {H D : Type} [Group D] [TopologicalSpace D] (r r' : H → D ≃ₜ* D) (h : H) : D ≃ₜ* D :=
  (r h).symm.trans (r' h)

def AutomorphismsInFiltrationStep {H D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {I : Type} (x : I → D)
    (i0 : I) (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ)) (j : ℕ) : Prop :=
  (∀ h, ExistsConjugatorAtDepth x i0 j (zA r r' h)) ∧ ∀ t ∈ LD, ExistsConjugatorAtDepth x i0 j t.2.1

def Ctx (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H) : Prop :=
  (∃ i, i ≠ i0) ∧ IsMarkedProLGroup l D x ch ∧ IsMarkedContinuousAction x r ∧ IsMarkedContinuousAction x r' ∧
  (∀ t ∈ LD, 2 ≤ t.2.2 ∧ ExistsConjugatorAtDepth x i0 1 t.2.1 ∧ (∀ y, r' t.1 (t.2.1 y) = t.2.1 (r t.1 y)) ∧
      ∀ i, ∃ g : D, r' t.1 (x i) = g * x i ^ t.2.2 * g⁻¹) ∧
  (h0, ContinuousMulEquiv.refl D, q0) ∈ LD ∧
  (∀ j ∈ J, IsInnerContinuousAut (r j) ∧ IsInnerContinuousAut (r' j)) ∧
  closure {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j} = Set.univ

def NormOrNormalizerStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]), (∃ i, i ≠ i0) → IsMarkedProLGroup l D x ch →
  ∀ a : D ≃ₜ* D, (∀ i, ∃ f : D, (ZpowersClosure x i).map a.toMulEquiv.toMonoidHom = MulAut.conj f • ZpowersClosure x i) →
  ∀ j, 1 ≤ j → ∀ de : D ≃ₜ* D, ExistsConjugatorAtDepth x i0 j de → ExistsConjugatorAtDepth x i0 j (a.symm.trans (de.trans a))

def ClassStatement₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → ∀ j, 1 ≤ j →
    IsClosed {h : H | ExistsConjugatorAtDepth x i0 j (zA r r' h)} ∧
    ((∀ h (de : D ≃ₜ* D), ExistsConjugatorAtDepth x i0 j de → ExistsConjugatorAtDepth x i0 j ((r h).symm.trans (de.trans (r h)))) →
      ∃ S : Subgroup H, ∀ h, h ∈ S ↔ ExistsConjugatorAtDepth x i0 j (zA r r' h))

def AutFiltrationBaseCase : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → AutomorphismsInFiltrationStep x i0 r r' LD 1

def AuxiliaryKernelStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → ∀ j, 1 ≤ j → AutomorphismsInFiltrationStep x i0 r r' LD j →
    ∀ h : H, ExistsConjugatorAtDepth x i0 1 (r' h) → ExistsConjugatorAtDepth x i0 (j + 1) (zA r r' h)

def AuxiliaryClassStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → ∀ j, 1 ≤ j → AutomorphismsInFiltrationStep x i0 r r' LD j → ∀ h : H, ExistsConjugatorAtDepth x i0 (j + 1) (zA r r' h)

def AutMemNextLevel : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → ∀ j, 1 ≤ j → AutomorphismsInFiltrationStep x i0 r r' LD j →
    (∀ h : H, ExistsConjugatorAtDepth x i0 (j + 1) (zA r r' h)) → ∀ t ∈ LD, ExistsConjugatorAtDepth x i0 (j + 1) t.2.1

def AutFiltrationLimit : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]) (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (r r' : H → D ≃ₜ* D) (LD : Set (H × (D ≃ₜ* D) × ℕ))
    (h0 : H) (q0 : ℕ) (J : Subgroup H), Ctx l D I x i0 ch H r r' LD h0 q0 J → (∀ j, 1 ≤ j → AutomorphismsInFiltrationStep x i0 r r' LD j) →
    (∀ h : H, ∃ g : D, ∀ y, r' h y = g * r h y * g⁻¹) ∧ ∀ t ∈ LD, IsInnerContinuousAut t.2.1

theorem markedProLActionRigidity_of_steps (hP1 : AutFiltrationBaseCase) (hCm : AuxiliaryClassStatement) (hBu : AutMemNextLevel) (hFi : AutFiltrationLimit) :
    MarkedProLActionRigidity := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch hne hD H _ _ _ _ r r' hr hr' LD hLD h0 q0 h0m J hJ hden
  have ctx : Ctx l D I x i0 ch H r r' LD h0 q0 J := ⟨hne, hD, hr, hr', hLD, h0m, hJ, hden⟩
  refine hFi l D I x i0 ch H r r' LD h0 q0 J ctx ?_
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hP1 l D I x i0 ch H r r' LD h0 q0 J ctx
  | succ n hn ih =>
    have hz := hCm l D I x i0 ch H r r' LD h0 q0 J ctx n hn ih
    exact ⟨hz, hBu l D I x i0 ch H r r' LD h0 q0 J ctx n hn ih hz⟩

end AutFiltrationInduction
end G
end PadicSections
