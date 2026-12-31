import Mathlib

universe u

namespace PadicSections
namespace B

variable (K F : Type u) [Field K] [Field F] [Algebra K F]

def HPlace : Type u :=
  {V : ValuationSubring F // (∀ c : K, algebraMap K F c ∈ V) ∧ V ≠ ⊤}

variable {K F}

def HPlace.ring (V : HPlace K F) : Submodule K F where
  carrier := {a | a ∈ V.1}
  zero_mem' := V.1.zero_mem
  add_mem' := fun ha hb => V.1.add_mem _ _ ha hb
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def]
    exact V.1.mul_mem _ _ (V.2.1 c) ha

def HPlace.max (V : HPlace K F) : Submodule K F where
  carrier := {a | V.1.valuation a < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    exact lt_of_le_of_lt (V.1.valuation.map_add a b) (max_lt ha hb)
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans_lt ha

noncomputable def HPlace.deg (V : HPlace K F) : ℕ :=
  Module.finrank K (V.ring ⧸ (V.max).comap V.ring.subtype)

def IsUnif (V : HPlace K F) (t : F) : Prop :=
  V.1.valuation t < 1 ∧ ∀ a : F, V.1.valuation a < 1 → V.1.valuation a ≤ V.1.valuation t

variable (K F)

abbrev HDiv : Type u := HPlace K F →₀ ℤ

variable {K F}

noncomputable def HDiv.deg (D : HDiv K F) : ℤ := D.sum fun V n => n * (V.deg : ℤ)

def InL (D : HDiv K F) (f : F) : Prop :=
  ∀ (V : HPlace K F) (t : F), IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(D V))

def LSp (D : HDiv K F) : Submodule K F := Submodule.span K {f | InL D f}

variable (K F)

def IsGenus (g : ℤ) : Prop :=
  (∀ D : HDiv K F, FiniteDimensional K (LSp D) ∧ D.deg + 1 - g ≤ (Module.finrank K (LSp D) : ℤ)) ∧
    ∃ D : HDiv K F, D.deg + 1 - g = (Module.finrank K (LSp D) : ℤ)

def GenusGeTwo : Prop :=
  ∃ D : HDiv K F, FiniteDimensional K (LSp D) ∧ (Module.finrank K (LSp D) : ℤ) + 1 ≤ D.deg

def IsFunField : Prop :=
  (⊤ : IntermediateField K F).FG ∧
    (∃ x : F, Transcendental K x ∧ Algebra.IsAlgebraic (IntermediateField.adjoin K {x}) F) ∧
    ∀ a : F, IsAlgebraic K a → a ∈ Set.range (algebraMap K F)

theorem genusGeTwo_iff {g : ℤ} (hg : IsGenus K F g) : GenusGeTwo K F ↔ 2 ≤ g := by
  constructor
  · rintro ⟨D, -, hD⟩
    have := (hg.1 D).2
    omega
  · intro h2
    obtain ⟨D, hD⟩ := hg.2
    exact ⟨D, (hg.1 D).1, by omega⟩

end B

def FunctionFieldFinitelyManyPoints : Prop :=
  ∀ (K F : Type u) [Field K] [NumberField K] [Field F] [Algebra K F], B.IsFunField K F →
    B.GenusGeTwo K F → {V : B.HPlace K F | V.deg = 1}.Finite

end PadicSections
