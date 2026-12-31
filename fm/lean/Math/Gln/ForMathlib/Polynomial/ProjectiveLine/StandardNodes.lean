import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open OnePoint

namespace ParabolicBundle

variable (A : Type) [CommRing A] [Nontrivial A]

def zeroOneInfty : Fin 3 ↪ OnePoint A :=
  ⟨![(0 : A), (1 : A), ∞], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem coe_zeroOneInfty : ⇑(zeroOneInfty A) = ![((0 : A) : OnePoint A), (1 : A), ∞] := rfl

variable {A}

theorem map_zeroOneInfty {B : Type} [CommRing B] [Nontrivial B] (f : A →+* B) (v : Fin 3) :
    (zeroOneInfty A v).map f = zeroOneInfty B v := by
  rw [coe_zeroOneInfty, coe_zeroOneInfty]
  fin_cases v <;> simp

variable [CharZero A]

variable (A) in
def fourMarkedPoints : Fin 4 ↪ OnePoint A :=
  ⟨![(0 : A), (1 : A), (-1 : A), ∞], by norm_num [Function.Injective, Fin.forall_fin_succ]⟩

omit [Nontrivial A] in
theorem coe_fourMarkedPoints :
    ⇑(fourMarkedPoints A) = ![((0 : A) : OnePoint A), (1 : A), (-1 : A), ∞] := rfl

omit [Nontrivial A] in
theorem map_fourMarkedPoints {B : Type} [CommRing B] [Nontrivial B] [CharZero B]
    (f : A →+* B) (v : Fin 4) :
    (fourMarkedPoints A v).map f = fourMarkedPoints B v := by
  fin_cases v <;> simp [coe_fourMarkedPoints]

omit [Nontrivial A] in
theorem coe_notMem_range_fourMarkedPoints {I : A} (sq_eq : I ^ 2 = -1) :
    (I : OnePoint A) ∉ Set.range (fourMarkedPoints A) := by
  rintro ⟨v, eq⟩
  fin_cases v <;> cases eq <;> norm_num at sq_eq

section FourthRoots

abbrev fourthRoot (I : A) : Fin 4 → A := ![-1, -I, I, 1]

variable {I : A} (sq_eq : I ^ 2 = -1)
include sq_eq

omit [Nontrivial A] in
theorem fourthRoot_injective : (fourthRoot I).Injective := fun v w => by
  fin_cases v <;> fin_cases w <;> simp <;> grind

omit [Nontrivial A] [CharZero A] in
theorem fourthRoot_pow_four (v) : fourthRoot I v ^ 4 = 1 := by fin_cases v <;> simp <;> grind

def fourthRoots : Fin 4 ↪ OnePoint A :=
  ⟨(↑) ∘ fourthRoot I, coe_injective.comp (fourthRoot_injective sq_eq)⟩

omit [Nontrivial A] in
theorem zero_notMem_range_fourthRoots : ↑(0 : A) ∉ Set.range (fourthRoots sq_eq) :=
  fun ⟨v, eq⟩ => by simpa [coe_injective eq] using fourthRoot_pow_four sq_eq v

end FourthRoots

theorem exists_smul_fourthRoots {K : Type} [Field K] [CharZero K] [DecidableEq K] {I : K}
    (sq_eq : I ^ 2 = -1) : ∃ γ : GL (Fin 2) K,
      (∀ v, γ • fourthRoots sq_eq v = fourMarkedPoints K v) ∧ γ • ((0 : K) : OnePoint K) = I := by
  refine ⟨.mkOfDetNeZero !![I, I; -1, 1] (by simp; grind), fun v => ?_, by simp [smul_some_eq_ite]⟩
  fin_cases v <;> simp [fourthRoots, coe_fourMarkedPoints, smul_some_eq_ite] <;> grind

variable (A) in
def natMarkedPoints (N : ℕ) : Option (Fin N) ↪ OnePoint A :=
  (Fin.valEmbedding.trans Nat.castEmbedding).optionMap

omit [Nontrivial A] in
theorem map_natMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) {N : ℕ} :
    ∀ v, (natMarkedPoints A N v).map f = natMarkedPoints B N v
  | none => rfl
  | .some i => congrArg OnePoint.some (map_natCast f i)

end ParabolicBundle
