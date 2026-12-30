import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def JacobsonLogDerivFormula : Prop :=
  ∀ (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A),
    (∀ a : A, (⇑D)^[p] a = 0) → ∀ g : Aˣ,
      (⇑D)^[p - 1] (D (g : A) * ((g⁻¹ : Aˣ) : A)) = -(D (g : A) * ((g⁻¹ : Aˣ) : A)) ^ p

def NilpotentIdealPowerVanishes : Prop :=
  ∀ (k S : Type) [Field k] [CommRing S] [Algebra k S] (p n : ℕ) (c : Fin n → S), 2 ≤ p →
    (∀ i, IsNilpotent (c i)) → (∀ j, c j ^ p ∈ Submodule.span k (Set.range c)) →
      Ideal.span (Set.range c) ^ (p ^ n) = ⊥

def WiebeDetNeZero : Prop :=
  ∀ (k : Type) [Field k] (n N : ℕ) (Φ : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) k)),
    (∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) k) ^ N ∈
      Ideal.span (Set.range (Φ.mulVec fun j => MvPowerSeries.X j))) → Φ.det ≠ 0

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HOrdGe (V : HPlace k F) (m : ℤ) (ω : KaehlerDifferential k F) : Prop :=
  ∀ t : F, IsUnif V t → ∃ h : F, ω = h • dd (k := k) t ∧ V.1.valuation h ≤ V.1.valuation t ^ m

def IsReducedNonspecial (g : ℕ) (B : HDiv k F) : Prop :=
  0 ≤ B ∧ (∀ V, B V = 0 ∨ B V = 1) ∧ (∀ V, B V ≠ 0 → V.deg = 1) ∧ B.deg = g ∧
    Module.finrank k (LSp B) = 1

def DivisorOfPlaces {n : ℕ} (z : Fin n → HPlace k F) : HDiv k F := ∑ j, Finsupp.single (z j) 1

end G

def ThetaSetProper : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, B.IsFunField k F → B.IsGenus k F (g : ℤ) → 1 ≤ g →
      ∃ D : B.HDiv k F, D.deg = 0 ∧
        ¬ G.WTh (k := k) p D

namespace G
open PadicSections.B PadicSections.O

def ExistsReducedNonspecial : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (g : ℕ),
    IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g → ∃ B : HDiv k F, IsReducedNonspecial g B

def ExactFormHasBoundedPrimitive : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ h : F, FormIn ((p : ℤ) • B) (dd (k := k) h) →
      ∃ f ∈ LSp ((p : ℤ) • B), dd (k := k) h = dd (k := k) f

def ExistsPointsOfNonspecial : Prop :=
  JacobsonLogDerivFormula → NilpotentIdealPowerVanishes → WiebeDetNeZero →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B →
      ∃ z : Fin g → HPlace k F, Function.Injective z ∧ (∀ j, (z j).deg = 1 ∧ B (z j) = 0) ∧
        ∀ f ∈ LSp ((p : ℤ) • B), (∀ j, HOrdGe (z j) (p : ℤ) (dd (k := k) f)) →
          dd (k := k) f = 0

def ThetaAvoidanceOfPoints : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) (g : ℕ) (B : HDiv k F), IsReducedNonspecial g B →
    (∀ h : F, FormIn ((p : ℤ) • B) (dd (k := k) h) →
      ∃ f ∈ LSp ((p : ℤ) • B), dd (k := k) h = dd (k := k) f) →
    ∀ z : Fin g → HPlace k F, Function.Injective z → (∀ j, (z j).deg = 1 ∧ B (z j) = 0) →
      (∀ f ∈ LSp ((p : ℤ) • B), (∀ j, HOrdGe (z j) (p : ℤ) (dd (k := k) f)) →
        dd (k := k) f = 0) →
      (DivisorOfPlaces z - B).deg = 0 ∧
        ¬ ∃ h : F, dd (k := k) h ≠ 0 ∧ FormIn (-((p : ℤ) • (DivisorOfPlaces z - B))) (dd (k := k) h)

structure HLeaves : Prop where
  jac : JacobsonLogDerivFormula
  nil : NilpotentIdealPowerVanishes
  wiebe : WiebeDetNeZero
  bex : ExistsReducedNonspecial
  exact : ExactFormHasBoundedPrimitive
  core : ExistsPointsOfNonspecial
  asm : ThetaAvoidanceOfPoints

theorem hOut_of_leaves (h : HLeaves) : ThetaSetProper := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1
  obtain ⟨B, hB⟩ := h.bex k F g hF hg hg1
  obtain ⟨z, hz, hzB, hzf⟩ := h.core h.jac h.nil h.wiebe k F p hp2 g hF hg hg1 B hB
  exact ⟨DivisorOfPlaces z - B, h.asm k F p g B hB (h.exact k F p hp2 g hF hg hg1 B hB) z hz hzB hzf⟩

end G
end PadicSections

end
