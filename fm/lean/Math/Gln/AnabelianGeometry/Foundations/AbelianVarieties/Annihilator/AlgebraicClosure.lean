import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightStatement

noncomputable section

open Classical

namespace PadicSections.G.AlgebraicClosureMembership

variable {Ω : Type} [Field Ω]

theorem alg_ring {L : Type} [Field L] [Algebra L Ω] (s : Set Ω) {a : Ω}
    (h : IsAlgebraic (IntermediateField.adjoin L s) a) : IsAlgebraic (Algebra.adjoin L s) a := by
  let R := Algebra.adjoin L s
  let S := IntermediateField.adjoin L s
  letI : Algebra R S := (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin L s)).toRingHom.toAlgebra
  haveI : IsScalarTower R S Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic R S := ⟨fun x => by
    obtain ⟨r, hr, t, ht, hx⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
    by_cases ht0 : t = 0
    · have x0 : x = 0 := Subtype.ext (by rw [hx, ht0, div_zero]; rfl)
      rw [x0]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨t, ht⟩ : R) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : Polynomial R => q.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, if_pos rfl] at this
        simp at this
        exact ht0 (congrArg Subtype.val this)
      · apply Subtype.ext
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        show (t : Ω) * (x : Ω) - r = 0
        rw [hx]
        field_simp
        ring⟩
  exact h.restrictScalars (R := R)

theorem il {L : Type} [Field L] [Algebra L Ω] (B : Set Ω) (hB : AlgebraicIndepOn L id B)
    (hne : B.Nonempty) {a : Ω} (ha : ∀ b ∈ B, IsAlgebraic (Algebra.adjoin L (B \ {b})) a) :
    IsAlgebraic L a := by
  have hI : (AlgebraicIndependent.matroid L Ω).Indep B := hB
  set Js : Set (Set Ω) := {J | ∃ b ∈ B, J = B \ {b}} with hJs
  have hJne : Js.Nonempty := ⟨B \ {hne.some}, hne.some, hne.some_mem, rfl⟩
  have hJsub : ∀ J ∈ Js, J ⊆ B := by rintro J ⟨b, -, rfl⟩; exact Set.diff_subset
  have hcl := hI.closure_sInter_eq_biInter_closure_of_forall_subset hJne hJsub
  have hempty : ⋂₀ Js = ∅ := by
    ext c
    simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hc
    push Not at hc
    have hcB : c ∈ B := (hc _ ⟨hne.some, hne.some_mem, rfl⟩).1
    have := hc _ ⟨c, hcB, rfl⟩
    exact this.2 rfl
  have hmem : a ∈ ⋂ J ∈ Js, (AlgebraicIndependent.matroid L Ω).closure J := by
    simp only [Set.mem_iInter]
    rintro J ⟨b, hb, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact ha b hb
  rw [← hcl, hempty, AlgebraicIndependent.matroid_closure_eq] at hmem
  have h0 : IsAlgebraic (Algebra.adjoin L (∅ : Set Ω)) a := hmem
  rw [Algebra.adjoin_empty] at h0
  exact h0.restrictScalars (R := L)

theorem alg_closed_mem {L : Type} [Field L] [Algebra L Ω] [IsAlgClosed L] {a : Ω} (ha : IsAlgebraic L a) :
    a ∈ Set.range (algebraMap L Ω) := by
  haveI : Algebra.IsAlgebraic L (IntermediateField.adjoin L {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L)
    (K := IntermediateField.adjoin L {a})).2 ⟨a, IntermediateField.mem_adjoin_simple_self L a⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end PadicSections.G.AlgebraicClosureMembership
