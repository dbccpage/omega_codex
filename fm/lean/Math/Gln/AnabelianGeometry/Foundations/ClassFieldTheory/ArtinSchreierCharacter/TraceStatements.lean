import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Reciprocity
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def traceToAdjoinSimple (a f : K) : K :=
  ((Algebra.trace (IntermediateField.adjoin ka ({a} : Set K)) K f :
    IntermediateField.adjoin ka ({a} : Set K)) : K)

def residueTraceAtPlace (x : B.HPlace ka K) (f : K) : ka :=
  if h : f ∈ x.1 then
    @Algebra.trace ka (IsLocalRing.ResidueField x.1) _ _ (PlaceResidueAlgebra x) (IsLocalRing.residue x.1 ⟨f, h⟩)
  else 0

def TraceIntegralAtPlace : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (f : K) (x : B.HPlace ka K),
    (∀ x' : B.HPlace ka K, (∀ z ∈ IntermediateField.adjoin ka ({a} : Set K), z ∈ x.1 ↔ z ∈ x'.1) →
      f ∈ x'.1) →
    traceToAdjoinSimple (ka := ka) a f ∈ x.1

def TraceValueAtRationalPlace : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (c : ka) (D : B.HDiv ka K), B.IsDivOf ka K (a - algebraMap ka K c) D →
  ∀ (f : K), (∀ x, 0 < D x → f ∈ x.1) → ∀ x0, 0 < D x0 →
    ∃ hh : traceToAdjoinSimple (ka := ka) a f ∈ x0.1, IsLocalRing.residue x0.1 ⟨traceToAdjoinSimple (ka := ka) a f, hh⟩ =
      @algebraMap ka _ _ _ (PlaceResidueAlgebra x0)
        (∑ x ∈ D.support.filter (fun x => 0 < D x), (D x : ka) * residueTraceAtPlace x f)

def EverywhereIntegralIsConstant : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ h : K, (∀ x : B.HPlace ka K, h ∈ x.1) → h ∈ Set.range (algebraMap ka K)

def AbsoluteTraceTower : Prop := ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x : B.HPlace ka K) (f : K), f ∈ x.1 → ∀ n : ℕ, (n : IsLocalRing.ResidueField x.1) = asTr p x f →
    (n : ka) = ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), (residueTraceAtPlace x f) ^ (p ^ i)
