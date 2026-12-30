import Mathlib
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

def FrobeniusPowerSubfield (F : Type) [Field F] (l : ℕ) [Fact l.Prime] [CharP F l] : Subfield F :=
  (frobenius F l).fieldRange

variable (l : ℕ) [Fact l.Prime] [CharP F l]

theorem mem_frobeniusPowerSubfield {a : F} : a ∈ FrobeniusPowerSubfield F l ↔ ∃ b : F, b ^ l = a := by
  simp [FrobeniusPowerSubfield, frobenius_def]

theorem pow_mem_frobeniusPowerSubfield (b : F) : b ^ l ∈ FrobeniusPowerSubfield F l := (mem_frobeniusPowerSubfield l).2 ⟨b, rfl⟩

theorem algebraMap_mem_frobeniusPowerSubfield [PerfectField κ] [CharP κ l] (c : κ) :
    algebraMap κ F c ∈ FrobeniusPowerSubfield F l := by
  obtain ⟨d, hd⟩ := surjective_frobenius κ l c
  rw [← hd, frobenius_def, map_pow]
  exact pow_mem_frobeniusPowerSubfield l _

theorem adjoin_frobeniusPowerSubfield_eq_top_of_isSeparable [PerfectField κ] [CharP κ l] {x : F} [Algebra.IsSeparable κ⟮x⟯ F] :
    (FrobeniusPowerSubfield F l)⟮x⟯ = ⊤ := by
  set Q := (FrobeniusPowerSubfield F l)⟮x⟯ with hQ
  have hP : ∀ y ∈ FrobeniusPowerSubfield F l, y ∈ Q := fun y hy =>
    Q.algebraMap_mem (⟨y, hy⟩ : FrobeniusPowerSubfield F l)
  let R : IntermediateField κ F := Subfield.toIntermediateField Q.toSubfield
    (fun c => hP _ (algebraMap_mem_frobeniusPowerSubfield l c))
  have hk : κ⟮x⟯ ≤ R := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self _ x)
  let R' : IntermediateField κ⟮x⟯ F := Subfield.toIntermediateField Q.toSubfield
    (fun k => hk k.2)
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := κ⟮x⟯) (E := F) l 1
    (v := fun b : F => b) (by simp [Submodule.span_univ])
  have hsub : Submodule.span κ⟮x⟯ (Set.range (fun b : F => b ^ l ^ 1)) ≤
      Subalgebra.toSubmodule R'.toSubalgebra := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hP _ (by simpa using pow_mem_frobeniusPowerSubfield l b)
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ Submodule.span κ⟮x⟯ (Set.range (fun b : F => b ^ l ^ 1)) := by
    rw [hspan]; trivial
  exact hsub ha

theorem isIntegral_frobeniusPowerSubfield (x : F) : IsIntegral (FrobeniusPowerSubfield F l) x := by
  refine ⟨X ^ l - C (⟨x ^ l, pow_mem_frobeniusPowerSubfield l x⟩ : FrobeniusPowerSubfield F l),
    monic_X_pow_sub_C _ (Fact.out : l.Prime).ne_zero, ?_⟩
  simp; exact sub_eq_zero.mpr rfl

theorem natDegree_minpoly_frobeniusPowerSubfield_le (x : F) :
    (minpoly (FrobeniusPowerSubfield F l) x).natDegree ≤ l := by
  have hm := monic_X_pow_sub_C (⟨x ^ l, pow_mem_frobeniusPowerSubfield l x⟩ : FrobeniusPowerSubfield F l)
    (Fact.out : l.Prime).ne_zero
  have h := minpoly.min (FrobeniusPowerSubfield F l) x hm (by simp; exact sub_eq_zero.mpr rfl)
  have := natDegree_le_natDegree h
  rwa [natDegree_X_pow_sub_C] at this

theorem finrank_frobeniusPowerSubfield_le [PerfectField κ] [CharP κ l] {x : F} [Algebra.IsSeparable κ⟮x⟯ F] :
    FiniteDimensional (FrobeniusPowerSubfield F l) F ∧ Module.finrank (FrobeniusPowerSubfield F l) F ≤ l := by
  have h1 : Module.finrank (FrobeniusPowerSubfield F l) F = (minpoly (FrobeniusPowerSubfield F l) x).natDegree := by
    rw [← finrank_top', ← adjoin_frobeniusPowerSubfield_eq_top_of_isSeparable (κ := κ) l (x := x), adjoin.finrank (isIntegral_frobeniusPowerSubfield l x)]
  refine ⟨Module.finite_of_finrank_pos ?_, h1 ▸ natDegree_minpoly_frobeniusPowerSubfield_le l x⟩
  rw [h1]; exact minpoly.natDegree_pos (isIntegral_frobeniusPowerSubfield l x)

end PadicSections.G
