import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.IntegralBasisStatements

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def ReducedCurveHypotheses (q : ℕ) {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] (tab : ConstantPreservingAut₃ k Fb)
    (l : ℕ) (JJ : Finset (ZMod l)) (ζb : k)
    (CC : KaehlerDifferential k Fb →+ KaehlerDifferential k Fb) (h : ℕ) : Prop :=
  q.Prime ∧ IsAlgClosed k ∧ CharP k q ∧ IsFunField k Fb ∧ Nat.Coprime l q ∧ 1 < l ∧
    (∀ c : k, tab.σ (algebraMap k Fb c) = algebraMap k Fb c) ∧ tab.σ ^ l = 1 ∧
    IsPrimitiveRoot ζb l ∧ (∀ j ∈ JJ, (q : ZMod l) * j ∈ JJ) ∧ PadicSections.O.IsCartier q CC ∧
    (∀ ω, PadicSections.O.FormIn 0 ω → FormInIsotypicPart tab l JJ ζb ω → CC ω = 0 → ω = 0) ∧
    Module.finrank k (Submodule.span k {ω | PadicSections.O.FormIn 0 ω ∧ FormInIsotypicPart tab l JJ ζb ω}) = h

def NewTorsionDlogReduction : Prop :=
  ∀ (q : ℕ) (k Fb : Type) [Field k] [Field Fb] [Algebra k Fb] (tab : ConstantPreservingAut₃ k Fb) (l : ℕ)
    (JJ : Finset (ZMod l)) (ζb : k) (CC : KaehlerDifferential k Fb →+ KaehlerDifferential k Fb)
    (h : ℕ), ReducedCurveHypotheses q tab l JJ ζb CC h →
    ∃ (f : Fin h → Fb) (D : Fin h → HDiv k Fb),
      (∀ i, f i ≠ 0 ∧ IsDivOf k Fb (f i) ((q : ℤ) • D i) ∧
        PadicSections.O.FormIn 0 (PadicSections.O.dlog (k := k) (f i)) ∧ FormInIsotypicPart tab l JJ ζb (PadicSections.O.dlog (k := k) (f i))) ∧
      LinearIndependent k (fun i => PadicSections.O.dlog (k := k) (f i)) ∧
      ∀ (f' : Fb) (D' : HDiv k Fb), f' ≠ 0 → IsDivOf k Fb f' ((q : ℤ) • D') →
        FormInIsotypicPart tab l JJ ζb (PadicSections.O.dlog (k := k) f') →
        ∃ n : Fin h → ℤ, D' - ∑ i, n i • D i ∈ Prin k Fb

def LangSemilinearFixedBasis : Prop :=
  ∀ (q : ℕ) (k W : Type) [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ph : W →+ W), q.Prime → IsAlgClosed k → CharP k q → Function.Bijective ph →
    (∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v) →
    ∃ b : Module.Basis (Fin (Module.finrank k W)) k W, (∀ i, ph (b i) = b i) ∧
      ∀ v, ph v = v → ∀ i, b.repr v i ^ q = b.repr v i

def CartierFixedIsDlog : Prop :=
  ∀ (q : ℕ) (k Fb : Type) [Field k] [Field Fb] [Algebra k Fb]
    (CC : KaehlerDifferential k Fb →+ KaehlerDifferential k Fb), q.Prime → IsAlgClosed k →
    CharP k q → IsFunField k Fb → PadicSections.O.IsCartier q CC →
    ∀ ω, PadicSections.O.FormIn 0 ω → CC ω = ω →
      ∃ (f : Fb) (D : HDiv k Fb), f ≠ 0 ∧ IsDivOf k Fb f ((q : ℤ) • D) ∧ ω = PadicSections.O.dlog (k := k) f

def DlogKernelPrincipal : Prop :=
  ∀ (q : ℕ) (k Fb : Type) [Field k] [Field Fb] [Algebra k Fb]
    (CC : KaehlerDifferential k Fb →+ KaehlerDifferential k Fb), q.Prime → IsAlgClosed k →
    CharP k q → IsFunField k Fb → PadicSections.O.IsCartier q CC →
    ∀ (f : Fb) (D : HDiv k Fb), f ≠ 0 → IsDivOf k Fb f ((q : ℤ) • D) →
      PadicSections.O.FormIn 0 (PadicSections.O.dlog (k := k) f) ∧ CC (PadicSections.O.dlog (k := k) f) = PadicSections.O.dlog (k := k) f ∧
      (PadicSections.O.dlog (k := k) f = 0 → D ∈ Prin k Fb)

def CartierPreservesIsotypicForms : Prop :=
  ∀ (q : ℕ) (k Fb : Type) [Field k] [Field Fb] [Algebra k Fb] (tab : ConstantPreservingAut₃ k Fb) (l : ℕ)
    (JJ : Finset (ZMod l)) (ζb : k) (CC : KaehlerDifferential k Fb →+ KaehlerDifferential k Fb)
    (h : ℕ), ReducedCurveHypotheses q tab l JJ ζb CC h →
    ∀ ω, PadicSections.O.FormIn 0 ω → FormInIsotypicPart tab l JJ ζb ω →
      PadicSections.O.FormIn 0 (CC ω) ∧ FormInIsotypicPart tab l JJ ζb (CC ω)

def NewTorsionDlogOfStages : Prop :=
  LangSemilinearFixedBasis → CartierFixedIsDlog → DlogKernelPrincipal → CartierPreservesIsotypicForms → NewTorsionDlogReduction

theorem newTorsionDlogReduction_of_cartier_dlog (h1 : LangSemilinearFixedBasis) (h2 : CartierFixedIsDlog) (h3 : DlogKernelPrincipal)
    (h4 : CartierPreservesIsotypicForms) (h5 : NewTorsionDlogOfStages) : NewTorsionDlogReduction :=
  h5 h1 h2 h3 h4

end K
end PadicSections
