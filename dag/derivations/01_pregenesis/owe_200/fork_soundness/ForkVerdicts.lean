import LogicalBasis

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean Owe200.CoreModel Owe200.DeclarationBridge ConLeche
universe u
variable {V : Type u} [SetTheory V]

/-- Only the two defining equations and the meanings of False and Or are used. -/
theorem no_proof_of_equations {F : VEnv} (ordered : F.Ordered)
    {C : Symbols (Value V)} (model : Satisfies operations C F)
    (falsity : C ``False [] = bottom) (disj : C ``Or [] = disjunction)
    (weak : Bool) (U : Nat)
    (unfoldNot : F.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)))
    (unfoldFormula : F.defeqs (equation (name weak) (.forallE (.sort .zero) (instanceBody weak)) (.sort .zero))) :
    ¬ ∃ t, F.HasType U [] t (.const (name weak) []) := by
  let ρ : Values (Value V) := fun _ => sort 0
  have notEq : C ``Not [] = operations.lam (sort 0) (fun p => arrow p (C ``False [])) :=
    model.equation unfoldNot [] rfl
  rw [falsity] at notEq
  have negated (p : Value V) (hp : Member p (sort 0)) : applyFn (C ``Not []) p = neg p := by
    rw [notEq]
    exact beta (capture neg) hp
  have hAtom : Member atom (sort (V := V) 0) := prop_small True False False
  have smallNeg (p : Value V) (hp : Member p (sort 0)) : Member (neg p) (sort 0) :=
    arrow_small hp (prop_small False False False)
  have hN := smallNeg _ hAtom
  have hNN := smallNeg _ hN
  rintro ⟨t, proof⟩
  have named := typing_sound (Γ := []) ordered model trivial proof [] (ρ := ρ) trivial
  have unfoldName : C (name weak) [] = eval operations C [] ρ (.forallE (.sort .zero) (instanceBody weak)) :=
    model.equation unfoldFormula [] rfl
  change Member _ (C (name weak) []) at named
  rw [unfoldName] at named
  have test := apply_member (B := body C [] ρ (instanceBody weak)) named hAtom
  rw [body_value] at test
  cases weak with
  | false =>
    change Member _ (applyFn (applyFn (C ``Or []) atom) (applyFn (C ``Not []) atom)) at test
    rw [disj, negated _ hAtom, or_apply hAtom hN] at test
    exact ((or_truth _ _).mp (proof_point (prop_small _ _ _) test ▸ test)).elim atom_unforced neg_atom_unforced
  | true =>
    change Member _ (applyFn (applyFn (C ``Or []) (applyFn (C ``Not []) atom))
      (applyFn (C ``Not []) (applyFn (C ``Not []) atom))) at test
    rw [disj, negated _ hAtom, negated _ hN, or_apply hN hNN] at test
    exact ((or_truth _ _).mp (proof_point (prop_small _ _ _) test ▸ test)).elim
      neg_atom_unforced double_neg_atom_unforced

/-- Every realized ordered extension retaining the logical declarations. -/
theorem no_proof_in_model {F : VEnv} (ordered : F.Ordered) (includesBase : namedEnv ≤ F)
    {C : Symbols (Value V)} (model : Satisfies operations C F)
    (falsity : C ``False [] = bottom) (disj : C ``Or [] = disjunction)
    (weak : Bool) (U : Nat) : ¬ ∃ t, F.HasType U [] t (.const (name weak) []) :=
  no_proof_of_equations ordered model falsity disj weak U
    (includesBase.defeqs negation_equation) (includesBase.defeqs (named_equation weak))

/-- Relative to any supplied set universe, neither exact published name
    has a reference proof in any finite checked ordinary extension of the
    displayed source basis. This quantifies over every IsDefEq derivation. -/
theorem no_proof (V : Type u) [SetTheory V] {F ds} (s : Stream namedEnv ds F) (weak : Bool) (U : Nat) :
    ¬ ∃ t, F.HasType U [] t (.const (name weak) []) := by
  obtain ⟨C, model, bot, disj⟩ := extended_meaning V s
  exact no_proof_in_model (s.ordered named_ordered) s.extends model bot disj weak U

theorem no_em (V : Type u) [SetTheory V] {F ds} (s : Stream namedEnv ds F) (U : Nat) :
    ¬ ∃ t, F.HasType U [] t (.const ``WitnessedDifference.LocatedCellPrices.EM []) := no_proof V s false U

theorem no_wlem (V : Type u) [SetTheory V] {F ds} (s : Stream namedEnv ds F) (U : Nat) :
    ¬ ∃ t, F.HasType U [] t (.const ``WitnessedDifference.ApartnessSchemaPrices.WLEM []) := no_proof V s true U

#print axioms no_proof_in_model
#print axioms no_em
#print axioms no_wlem

end Owe200.ForkSets.Logic
