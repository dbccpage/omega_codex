import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def ValAt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (Y : L) (a : k) : Prop :=
  (Y ∈ V.1 → V.1.valuation (Y - algebraMap k L a) < 1) ∧ (Y ∉ V.1 → a = 0)

def DfAdd : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f g : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r → g ∈ dfFn F r →
  (fun o => f o + g o : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r

def DfMul : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f g : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r → g ∈ dfFn F r →
  (fun o => f o * g o : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r

def DfInv : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r →
  (fun o => (f o)⁻¹ : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r

def DfConst : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (ta : MarkedFamilyMember F → F.k), ta ∈ definableFunctionRing F r →
  (fun o => algebraMap F.k (F.L o.i) (ta o) : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r

def DfRoot : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (ta ta' : MarkedFamilyMember F → F.k), ta ∈ definableFunctionRing F r →
  (∀ o, ta' o ^ F.p = ta o) → ta' ∈ definableFunctionRing F r

def DfValP : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r →
  ∀ (j : Fin r) (ta : MarkedFamilyMember F → F.k), (∀ o (h : o.s = r), ValAt (o.P (Fin.cast h.symm j)) (f o) (ta o)) →
    ta ∈ definableFunctionRing F r

def DfValS : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r →
  ∀ (c : Fin F.n) (ta : MarkedFamilyMember F → F.k), (∀ o, o.s = r → ValAt (F.S o.i c) (f o) (ta o)) → ta ∈ definableFunctionRing F r

open Classical in
def DfZero : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r →
  (fun o => if f o = 0 then (1 : F.k) else 0) ∈ definableFunctionRing F r

def OrdIs {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (Y : L) (e : ℤ) : Prop :=
  ∃ t : L, V.1.valuation t < 1 ∧ (∀ y : L, V.1.valuation y < 1 → V.1.valuation y ≤ V.1.valuation t) ∧
    V.1.valuation Y = V.1.valuation t ^ e

open Classical in
def DfOrdP : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r → ∀ (j : Fin r) (e : ℤ),
  (fun o => if h : o.s = r then (if OrdIs (o.P (Fin.cast h.symm j)) (f o) e then (1 : F.k) else 0) else 0)
    ∈ definableFunctionRing F r

open Classical in
def DfOrdS : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r → ∀ (c : Fin F.n) (e : ℤ),
  (fun o => if OrdIs (F.S o.i c) (f o) e then (1 : F.k) else 0) ∈ definableFunctionRing F r

open Classical in
def DfCases : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (ch : MarkedFamilyMember F → F.k) (f g : (o : MarkedFamilyMember F) → F.L o.i), ch ∈ definableFunctionRing F r →
  (∀ o, o.s = r → ch o = 0 ∨ ch o = 1) → f ∈ dfFn F r → g ∈ dfFn F r →
  (fun o => if ch o = 1 then f o else g o : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r

def objectPullback {F : Fam} {r r' : ℕ} (σ : Fin r ↪ Fin r') (o : MarkedFamilyMember F) (h : o.s = r') : MarkedFamilyMember F where
  i := o.i
  s := r
  P := fun a => o.P (Fin.cast h.symm (σ a))
  inj := fun _ _ haa => σ.injective (Fin.cast_injective _ (o.inj haa))
  off := fun _ c => o.off _ c

open Classical in
def DefinableValuePullback : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r r' : ℕ) (σ : Fin r ↪ Fin r') (ta : MarkedFamilyMember F → F.k),
  ta ∈ definableFunctionRing F r → (fun o => if h : o.s = r' then ta (objectPullback σ o h) else 0) ∈ definableFunctionRing F r'

open Classical in
def DfPullFn : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r r' : ℕ) (σ : Fin r ↪ Fin r') (f : (o : MarkedFamilyMember F) → F.L o.i),
  f ∈ dfFn F r → (fun o => if h : o.s = r' then f (objectPullback σ o h) else 0 : (o : MarkedFamilyMember F) → F.L o.i) ∈ dfFn F r'

open Classical in
def DfDeg : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i), f ∈ dfFn F r → ∀ e : ℕ,
  (fun o => if UltralimitFunctionField.functionDegree₂ F.k (F.L o.i) (f o) = e then (1 : F.k) else 0) ∈ definableFunctionRing F r

def DfK : Prop := ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (r : ℕ) (f : (o : MarkedFamilyMember F) → F.L o.i) (ta : MarkedFamilyMember F → F.k), f ∈ dfFn F r →
  (∀ o, o.s = r → f o = algebraMap F.k (F.L o.i) (ta o)) → ta ∈ definableFunctionRing F r

end HR
end G
end PadicSections
