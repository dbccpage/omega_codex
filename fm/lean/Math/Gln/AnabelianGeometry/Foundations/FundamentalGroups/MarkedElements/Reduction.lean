import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.GroupReduction

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B
open Pointwise

def IsAlgClosureFiniteField (p l : ℕ) (k : Type) [Field k] : Prop :=
  p.Prime ∧ p ≠ l ∧ CharP k p ∧ IsAlgClosed k ∧ ∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x

def MarksAreInertia (l : ℕ) {k : Type} [Field k] {n : ℕ} (a : Fin n → Option k) (x : Fin n → HR.MarkedLineGaloisGroup l a) : Prop :=
  ∀ i, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a),
    twOverSet k (RatFunc k) {V | HR.OverPt (a i) V} _ W.1 ∧
    ∃ f : HR.MarkedLineGaloisGroup l a, twStab W = MulAut.conj f • (Subgroup.zpowers (x i)).topologicalClosure

def MarkTransport : Prop :=
  ∀ (l : ℕ) {k : Type} [Field k] {n : ℕ} (a : Fin n → Option k)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (F : Subgroup E')
    (c' : Fin n → F) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* F), HR.Mark F c' l a al →
    MarksAreInertia l a (fun i => al.symm (c' i))

def HypothesesTransportAlongIso : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D D' : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] {I : Type} [DecidableEq I]
    (x : I → D) (ch : I → D →* Multiplicative ℤ_[l]) (e : D ≃ₜ* D'),
    GenusZeroNumberField.IsMarkedProLGroup l D x ch →
    GenusZeroNumberField.IsMarkedProLGroup l D' (fun i => e (x i)) (fun i => (ch i).comp e.symm.toMulEquiv.toMonoidHom)

def MarkedElementsSatisfyHypotheses : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ), 3 ≤ n → ∀ (p : ℕ) (k : Type) [Field k], IsAlgClosureFiniteField p l k →
  ∀ a : Fin n → Option k, HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a, MarksAreInertia l a x →
    ∃ ch : Fin (n - 1) → HR.MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l],
      GenusZeroNumberField.IsMarkedProLGroup l (HR.MarkedLineGaloisGroup l a) (fun i : Fin (n - 1) => x (Fin.castLE (Nat.sub_le n 1) i)) ch

theorem typeZeroMarkedProperties_of_transport (hM : MarkTransport) (hT : HypothesesTransportAlongIso) (hD : MarkedElementsSatisfyHypotheses) : TypeZeroMarkedProperties := by
  intro l _ n hn E' _ _ _ _ _ _ F _ c' hty
  obtain ⟨p, k, _, hp, hpl, hch, hac, hfin, a, ha, al, hmk⟩ := hty
  obtain ⟨ch, hch'⟩ := hD l n hn p k ⟨hp, hpl, hch, hac, hfin⟩ a ha _ (hM l a E' F c' al hmk)
  refine ⟨fun i => (ch i).comp al.symm.toMulEquiv.toMonoidHom, ?_⟩
  have := hT l (HR.MarkedLineGaloisGroup l a) F _ ch al hch'
  simpa using this

end TypeZeroMarkedElements
end G
end PadicSections
