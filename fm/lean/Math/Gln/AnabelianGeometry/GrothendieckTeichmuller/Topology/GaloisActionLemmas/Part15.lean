import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem ringMapImplication_holds : galoisActionStatement4 := by
  intro hN
  obtain ⟨ν, hν⟩ := hN (Option (Fin 2)) (some 0) (some 1) (by simp)
  have hne : ∀ a, (ν a).1 none ∉ Set.range a01.1 := by
    rintro a ⟨j, hj⟩
    obtain ⟨-, h0, h1⟩ := hν a
    fin_cases j
    · have : (ν a).1 none = (ν a).1 (some 0) := by
        rw [h0, ← hj]; simp [a01]
      exact absurd ((ν a).2 this) (by simp)
    · have : (ν a).1 none = (ν a).1 (some 1) := by
        rw [h1, ← hj]; simp [a01]
      exact absurd ((ν a).2 this) (by simp)
  let g : M (Option (Fin 2)) → PuncturedLine a01 := fun a => ⟨(ν a).1 none, hne a⟩
  have gc : Continuous g :=
    (((continuous_apply none).comp continuous_subtype_val).comp ν.continuous).subtype_mk _
  have hinc : ∀ a, lineToConf a01 (g a) = ν a := by
    intro a
    obtain ⟨-, h0, h1⟩ := hν a
    apply Subtype.ext
    funext o
    rcases o with _ | j
    · rfl
    · fin_cases j
      · show a01.1 0 = _
        simp [a01, h0]
      · show a01.1 1 = _
        simp [a01, h1]
  show IsHomeomorph (inc a01)
  rw [isHomeomorph_iff_exists_inverse]
  refine ⟨(inc a01).continuous, g, ?_, ?_, gc⟩
  · intro z
    have hm : mk (ν (inc a01 z)) = mk (lineToConf a01 z) := (hν _).1
    obtain ⟨-, h0, h1⟩ := hν (inc a01 z)
    obtain ⟨c, d, -, e⟩ := Quotient.exact hm
    have e0 := e (some 0)
    have e1 := e (some 1)
    have en := e none
    simp only [lineToConf, ContinuousMap.coe_mk, Option.elim] at e0 e1 en
    rw [h0] at e0
    rw [h1] at e1
    simp [a01] at e0 e1
    apply Subtype.ext
    show (ν (inc a01 z)).1 none = z.1
    rw [en]
    have hd : d = 0 := by simpa using e0.symm
    subst hd
    have hc : c = 1 := by simpa using e1.symm
    subst hc
    ring
  · intro a
    show mk (lineToConf a01 (g a)) = a
    rw [hinc]; exact (hν a).1
