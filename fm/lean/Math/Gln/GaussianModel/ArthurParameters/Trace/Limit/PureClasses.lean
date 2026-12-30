import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SpecialisationDegree
import Gln.GaussianModel.ArthurParameters.Chow.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Cut Chow
open scoped Classical
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] {Γ : Type} [Group Γ] (C : X.Covering Γ) (T : Cone k)

def whole : T.B.Covering Unit := .trivial T.B Unit ⊥

variable [Fact (ringChar k).Prime]

def pure : Chow.Cycle T.B →ₗ[ℂ] (whole T).Test (.trivial ℂ Unit ℂ) := test _ _ 1

variable {T} (ψ : Chart X T)

def special (x : X.Point) : Chow.Cycle T.B :=
  ∑ᶠ (y : T.B.Point) (_ : T.unitForm.val ∉ y.ideal ∧ y.dim = x.dim), .single y (y.mult (T.B.A ⧸ ψ.initial x))

structure Transports : Prop where
  special_apply (x y) : special ψ x y = if T.unitForm.val ∉ y.ideal ∧ y.dim = x.dim then y.mult (T.B.A ⧸ ψ.initial x) else 0
  push_single {y} (a : ℂ) : y ∈ T.B.zeros T.core → push ψ.pt (.single y a) = .single (ψ.pt y) a
  against {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ Γ H) {c : X.Point → H} {m x} {y : T.stack.Point} : (∀ l, T.π l ∈ y.ideal) →
    (∀ z : T.B.Point, T.unitForm.val ∉ z.ideal → ψ.initial x ≤ z.ideal → z.dim ≤ x.dim) →
    x ∈ C.dom ρ c → (∀ z ≥ x, ψ.pt (T.point y) ≤ z → ρ (C.move (ψ.pt (T.point y)) z) (c z) = m) →
      C.against ρ (ψ.pt (T.point y)) (C.cyc ρ x (c x)) = (whole T).against _ (T.point y) (pure T (special ψ x)) • m
  gen {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ Γ H) {c : X.Point → H} {a z} : ψ.core ⊆ C.dom ρ c →
    (∀ z ∈ on (T.B.zeros T.core), degree z = 0 → z ∈ rat (T.B.zeros T.core)) → a ∈ on (T.B.zeros T.core) → z ∈ on (T.B.zeros T.core) →
      (a.sum fun y n => n • (whole T).gen (.trivial ℂ Unit ℂ) y 1) = pure T z → (a.sum fun y n => n • C.gen ρ (ψ.pt y) (c (ψ.pt y))) = test C ρ c (push ψ.pt z)

end ArthurParameters.Limit
