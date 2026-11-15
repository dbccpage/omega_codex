import «21_carrier_kernel_quotient»
import WitnessedDifference.EvaluatorGluingDefect
import WitnessedDifference.FiberMinimaxAcceptor
import ZeroEquivalence

namespace LggrCarrierRecovery
universe u v w z

def toOmega {A : Type u} {B : Type v} (c : PaperAE004.Composed A B) : WitnessedDifference.EvaluatorGluingDefect.Composed A B := ⟨c.g1, c.g2⟩
def fromOmega {A : Type u} {B : Type v} (c : WitnessedDifference.EvaluatorGluingDefect.Composed A B) : PaperAE004.Composed A B := ⟨c.g1, c.g2⟩
theorem from_to {A : Type u} {B : Type v} (c : PaperAE004.Composed A B) : fromOmega (toOmega c) = c := rfl
theorem to_from {A : Type u} {B : Type v} (c : WitnessedDifference.EvaluatorGluingDefect.Composed A B) : toOmega (fromOmega c) = c := rfl

theorem bool_int_transport (v : Bool) :
    PaperAE004.b2i v = WitnessedDifference.EvaluatorGluingDefect.b2i v := by cases v <;> rfl

theorem local_product_transport {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool) (c : PaperAE004.Composed A B) :
    PaperAE004.localProductComposed p q a b c = WitnessedDifference.EvaluatorGluingDefect.localC p q a b (toOmega c) := by
  change PaperAE004.localProduct (a (p c.g1)) (b (q c.g2)) = WitnessedDifference.EvaluatorGluingDefect.b2i (a (p c.g1) && b (q c.g2))
  cases a (p c.g1) <;> cases b (q c.g2) <;> rfl

theorem delta_transport {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool)
    (g : PaperAE004.Composed A B → Bool) (c : PaperAE004.Composed A B) :
    PaperAE004.deltaComposed p q a b g c = WitnessedDifference.EvaluatorGluingDefect.deltaC p q a b (fun d => g (fromOmega d)) (toOmega c) := by
  change PaperAE004.deltaEval (a (p c.g1)) (b (q c.g2)) (g c) = WitnessedDifference.EvaluatorGluingDefect.dl (a (p c.g1)) (b (q c.g2)) (g c)
  cases a (p c.g1) <;> cases b (q c.g2) <;> cases g c <;> rfl

-- Exact source statement, recovered by applying DER-162 rather than its source proof.
theorem recover_I4 {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool)
    (g : PaperAE004.Composed A B → Bool) {c c' : PaperAE004.Composed A B}
    (same : PaperAE004.jointCarrier p q c = PaperAE004.jointCarrier p q c')
    (green : PaperAE004.LocallyGreen p q a b c) (mixed : g c ≠ g c') :
    ∃ d : PaperAE004.Composed A B, (d = c ∨ d = c') ∧
      PaperAE004.jointCarrier p q d = PaperAE004.jointCarrier p q c ∧ PaperAE004.deltaComposed p q a b g d = -1 := by
  obtain ⟨d, member, carrier, defect⟩ := WitnessedDifference.EvaluatorGluingDefect.green_mixed_forces_negative_defect
    p q a b (fun d => g (fromOmega d)) (c := toOmega c) (c' := toOmega c') same green mixed
  refine ⟨fromOmega d, ?_, carrier, ?_⟩
  · rcases member with h | h
    · exact Or.inl (congrArg fromOmega h)
    · exact Or.inr (congrArg fromOmega h)
  · rw [delta_transport]
    exact defect

theorem recover_I5 {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool)
    (g : PaperAE004.Composed A B → Bool) {c c' : PaperAE004.Composed A B}
    (same : PaperAE004.jointCarrier p q c = PaperAE004.jointCarrier p q c')
    (green : PaperAE004.LocallyGreen p q a b c) (mixed : g c ≠ g c') :
    PaperAE004.b2i (g c) + PaperAE004.b2i (g c') <
      PaperAE004.localProductComposed p q a b c + PaperAE004.localProductComposed p q a b c' := by
  rw [local_product_transport, local_product_transport, bool_int_transport, bool_int_transport]
  exact WitnessedDifference.EvaluatorGluingDefect.green_mixed_strict_pass_gap p q a b (fun d => g (fromOmega d))
    (c := toOmega c) (c' := toOmega c') same green mixed

#print recover_I4
#print recover_I5
#print axioms from_to
#print axioms to_from
#print axioms bool_int_transport
#print axioms local_product_transport
#print axioms delta_transport
#print axioms recover_I4
#print axioms recover_I5

theorem recover_I1 {A : Type u} {P : Type v} (p : A → P) (e : P → Bool) (t : A → Bool)
    {x y : A} (same : p x = p y) (different : t x ≠ t y) :
    ∃ s : A, PaperAE004.inducedEvaluator p e s ≠ t s := by
  rcases WitnessedDifference.FiberMinimaxAcceptor.verdict_ceiling_comp p t e x y same different with h | h
  · exact ⟨x, h⟩
  · exact ⟨y, h⟩

-- These source claims are applications of equality congruence in the admitted Lean core.
theorem recover_I2 {A : Type u} {P : Type v} (p : A → P) (e : P → Bool)
    {x y : A} (same : p x = p y) :
    PaperAE004.inducedEvaluator p e x = PaperAE004.inducedEvaluator p e y := congrArg e same

theorem recover_I3 {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool) :
    (PaperAE004.jointCarrierPD p q).InvariantCongruent (PaperAE004.localProductComposed p q a b) := by
  intro x y same
  exact congrArg (fun pair : P × Q => PaperAE004.localProduct (a pair.1) (b pair.2)) same

theorem recover_I6 {A : Type u} {P : Type v} {R : Type w} (p : A → P) (f : P → R)
    {x y : A} (same : p x = p y) : f (p x) = f (p y) := congrArg f same

def diagnosticFactor {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool)
    (g : PaperAE004.Composed A B → Bool)
    (invariant : (PaperAE004.jointCarrierPD p q).InvariantCongruent g) :
    (PaperAE004.jointCarrierPD p q).ResidualQuotient → Int × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor (PaperAE004.jointCarrierPD p q).zeroSetoid
    (fun c => (PaperAE004.localProductComposed p q a b c, g c))
    (fun x y same => Prod.ext (recover_I3 p q a b x y same) (invariant x y same))

theorem recover_I7a {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool)
    (g : PaperAE004.Composed A B → Bool)
    (invariant : (PaperAE004.jointCarrierPD p q).InvariantCongruent g) :
    ∃ f : (PaperAE004.jointCarrierPD p q).ResidualQuotient → Int × Bool,
      ∀ c, f ((PaperAE004.jointCarrierPD p q).classOf c) = (PaperAE004.localProductComposed p q a b c, g c) :=
  ⟨diagnosticFactor p q a b g invariant,
    OmegaCodex.ZeroEquivalence.unaryFactor_mk (PaperAE004.jointCarrierPD p q).zeroSetoid _ _⟩

theorem recover_I7b {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (g : PaperAE004.Composed A B → Bool)
    {x y : PaperAE004.Composed A B}
    (same : PaperAE004.jointCarrier p q x = PaperAE004.jointCarrier p q y) (different : g x ≠ g y) :
    ¬ (∃ f : (PaperAE004.jointCarrierPD p q).ResidualQuotient → Bool,
      ∀ c, f ((PaperAE004.jointCarrierPD p q).classOf c) = g c) :=
  OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness (PaperAE004.jointCarrierPD p q).zeroSetoid g same different

#print recover_I1
#print recover_I2
#print recover_I3
#print recover_I6
#print recover_I7a
#print recover_I7b
#print axioms recover_I1
#print axioms recover_I2
#print axioms recover_I3
#print axioms recover_I6
#print axioms recover_I7a
#print axioms recover_I7b

end LggrCarrierRecovery
