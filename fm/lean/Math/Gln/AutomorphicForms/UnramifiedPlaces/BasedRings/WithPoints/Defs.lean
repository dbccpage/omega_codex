import Mathlib
set_option autoImplicit false
open Filter Topology MeasureTheory MonoidAlgebra
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
abbrev PointCoefficients := MonoidAlgebra ℤ Circle
def tr : PointCoefficients →+* ℂ := (lift ℤ ℂ Circle Circle.coeHom).toRingHom
def ad (k : ℤ) : PointCoefficients →+* PointCoefficients := mapDomainRingHom ℤ (zpowGroupHom k)
def ms {n : ℕ} (y : Fin n → Circle) : PointCoefficients := ∑ j, of ℤ Circle (y j)
structure Pre where
  (E I : Type) [mI : MeasurableSpace I] [cI : Countable I] [sI : MeasurableSingletonClass I]
  (d : E → ℕ) (y : I → ∀ u, Fin (d u) → Circle) (o : E) (m : ℕ → ProbabilityMeasure I)
  one : ∀ i, ms (y i o) = 1
  mul : ∀ u v, ∃ W : Multiset E, ∀ i, ms (y i u) * ms (y i v) = (W.map fun w => ms (y i w)).sum
  dual : ∀ u, ∃ v, ∀ i, ms (y i v) = ad (-1) (ms (y i u))
  orth : ∀ u v, Tendsto (fun k => ∫ i, tr (ms (y i u)) * conj (tr (ms (y i v))) ∂m k) atTop (𝓝 (if u = v then 1 else 0))
attribute [instance] Pre.mI Pre.cI Pre.sI
namespace Pre
variable (P : Pre)
def p (u : P.E) (i : P.I) : PointCoefficients := ms (P.y i u)
def A : Subring (P.I → PointCoefficients) := Subring.closure (Set.range P.p)
def φ (i : P.I) : P.A →+* PointCoefficients := (Pi.evalRingHom _ i).comp P.A.subtype
def χ (i : P.I) : P.A →+* ℂ := tr.comp (P.φ i)
def IsNullSet (S : Set P.I) : Prop := Tendsto (fun k => (P.m k : Measure P.I).real S) atTop (𝓝 0)
structure Bas (b : Module.Basis P.E ℤ P.A) (s : P.A →+* P.A) (σ : P.E → P.E) : Prop where
  val : ∀ u i, P.φ i (b u) = ms (P.y i u)
  one : b P.o = 1
  pos : ∀ u v w, 0 ≤ b.repr (b u * b v) w
  st : ∀ a i, P.φ i (s a) = ad (-1) (P.φ i a)
  du : ∀ u, s (b u) = b (σ u)
  ip : ∀ a u, b.repr (a * s (b u)) P.o = b.repr a u
  bd : ∀ a, ∃ B, ∀ i, ‖P.χ i a‖ ≤ B
  mean : ∀ a, Tendsto (fun k => ∫ i, P.χ i a ∂P.m k) atTop (𝓝 (b.repr a P.o))
  tf : ∀ a S, P.IsNullSet S → (∀ i ∉ S, P.χ i a = 0) → a = 0
end Pre
end UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
