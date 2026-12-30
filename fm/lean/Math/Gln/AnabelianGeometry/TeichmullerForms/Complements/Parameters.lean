import Gln.AnabelianGeometry.TeichmullerForms.Complements.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Composition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
open CategoryTheory AlgebraicGeometry AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Complements

variable {K : Type} [Field K] [CharZero K] {C : SmoothCurve K} {g n : ℕ}

variable (C) in
theorem nonempty_geomPoint : Nonempty (SectionsAndComplements.GeomPoint C.X) :=
  let ⟨D, ⟨G⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
  (comparisonExists K C.X D G C.isSmoothCurve).1

variable (riemann : CommonType)
include riemann

theorem exists_hasType (P : C.Completion) : ∃ g n, P.HasType g n := by
  obtain ⟨X, I, -⟩ := exists_identification C (nonempty_geomPoint C).some
  obtain ⟨M, ⟨G⟩⟩ := exists_model I
  obtain ⟨g, n, -, h⟩ := riemann K X M C P G
  exact ⟨g, n, h⟩

theorem hasType_iff_completion {X : Extension K} (I : X.Identification C) (P : C.Completion) :
    X.HasType g n ↔ P.HasType g n := by
  obtain ⟨M, ⟨G⟩⟩ := exists_model I
  obtain ⟨g', n', hX, hP⟩ := riemann K X M C P G
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h.unique hX
    exact hP
  · rwa [Nat.cast_injective (h.1.symm.trans hP.1), Nat.cast_injective (h.2.symm.trans hP.2)]

theorem givesParameter (h : LGroupTheorem) {P : C.Completion} (type : P.HasType g n) (hyp : 2 < 2 * g + n)
    (rational : AddsRationalPoints P) : GivesParameter C g n := fun X θ I =>
  ((h.galois K).2 g n θ hyp).parameter X ((isCurve_iff X).2 ⟨C, ⟨I⟩⟩)
    ((hasType_iff_completion riemann I P).2 type) (hasRationalCusps I rational)

theorem curvesAreParameters_of (h : LGroupTheorem) : CurvesAreParameters := fun K _ _ C =>
  { completion := ⟨nonempty_geomPoint C, ((curvesOver K).completion C).some, exists_hasType riemann _⟩
    extension := exists_identification C
    type _ P _ _ I := hasType_iff_completion riemann I P
    hyperbolic X P g n I hP := by
      rw [← hasType_iff_completion riemann I] at hP
      refine ⟨fun hX => ?_, fun hyp => ⟨⟨g, n, hyp, hP⟩, conj_mem_cuspidal I⟩⟩
      obtain ⟨g', n', hyp, h'⟩ := hX.type
      obtain ⟨rfl, rfl⟩ := hP.unique h'
      exact hyp
    rational _ _ := hasRationalCusps
    parameter _ _ _ := givesParameter riemann h
    proper _ := by
      let P : C.Completion :=
        { curve := C, j := 𝟙 _, isOpenImmersion := inferInstanceAs (IsOpenImmersion (𝟙 C.X.left)) }
      have hP : boundary P = ∅ := Set.eq_empty_of_forall_notMem fun p hp => hp.2 ⟨p, Category.comp_id p⟩
      obtain ⟨g, -, hg, -⟩ := exists_hasType riemann P
      exact ⟨g, hg, fun _ => givesParameter riemann h ((hasType_iff_boundary P).2 ⟨hg, by simp [hP]⟩)
        (by omega) ((addsRationalPoints_iff P).2 (by simp [hP]))⟩
    finiteExtension P g n hP := by
      obtain ⟨L, _, _, _, P', type, rational⟩ := exists_addsRationalPoints hP
      have := Algebra.charZero_of_charZero K L
      exact ⟨L, _, _, ‹_›, P', type, rational, fun hyp => givesParameter riemann h type hyp rational⟩ }

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
