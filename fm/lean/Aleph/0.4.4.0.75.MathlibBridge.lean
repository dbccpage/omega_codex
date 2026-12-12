/-!
# Aleph.«0.4.4.0.75.MathlibBridge»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/MathlibBridge.lean`.
The source imports `Mathlib.Computability.Halting` and `AuthIncompleteness.GlobalLift`.
This package has no Mathlib build, and a new proof here may use only `propext` and `Quot.sound`.
The source statements below are not proved in this module.
They do not support a computable-decider inference on Aleph's terms,
and they do not support transport of that refusal along a `Computable` reduction.
The finite pair in `Aleph.«0.0.0.0.5.AuthIncompleteness»` is a different statement.

* `theorem halting_has_no_computable_decider (n : Nat) : NoTotalDecider (fun d : Code → Bool => Computable d) (fun c : Code => (Code.eval c n).Dom)`
* `theorem computable_closed_under_computable_reduction {H P : Type} [Primcodable H] [Primcodable P] {hard : H → Prop} {valid : P → Prop} (reduction : ValidityReduction hard valid) (hmap : Computable reduction.map) : ClosedUnderReduction (fun d : H → Bool => Computable d) (fun a : P → Bool => Computable a) reduction`
* `theorem no_computable_authorizer_of_computable_reduction {H P : Type} [Primcodable H] [Primcodable P] {hard : H → Prop} {valid : P → Prop} (reduction : ValidityReduction hard valid) (hmap : Computable reduction.map) (noSourceDecider : NoTotalDecider (fun d : H → Bool => Computable d) hard) : NoTotalDecider (fun a : P → Bool => Computable a) valid`
* `def haltingIdentityReduction (n : Nat) : ValidityReduction (fun c : Code => (Code.eval c n).Dom) (fun c : Code => (Code.eval c n).Dom) where map := id; preserves := fun _ => Iff.rfl`
* `theorem halting_transport_instance (n : Nat) : NoTotalDecider (fun d : Code → Bool => Computable d) (fun c : Code => (Code.eval c n).Dom)`
-/
