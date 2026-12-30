import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.TranscendentalElement

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

theorem not_linearIndependent_adjoin_of_mul_pow {K E : Type} [Field K] [Field E] [Algebra K E] {t : E}
    (htr : Transcendental K t) {ι : Type} [Fintype ι] (x : ι → E) (M : ℕ)
    (hdep : ¬ LinearIndependent K (fun p : ι × Fin (M + 1) => x p.1 * t ^ (p.2 : ℕ))) :
    ¬ LinearIndependent (IntermediateField.adjoin K {t}) x := by
  classical
  intro hli
  apply hdep
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨j0, b0⟩
  let F0 := IntermediateField.adjoin K {t}
  let tt : F0 := ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩
  let q : ι → Polynomial K := fun j => ∑ b : Fin (M + 1), Polynomial.monomial (b : ℕ) (c (j, b))
  have hq : ∀ j, Polynomial.aeval t (q j) = ∑ b : Fin (M + 1), c (j, b) • t ^ (b : ℕ) := by
    intro j
    simp [q, map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  let pj : ι → F0 := fun j => Polynomial.aeval tt (q j)
  have hpj : ∀ j, ((pj j : F0) : E) = Polynomial.aeval t (q j) := fun j =>
    (Polynomial.aeval_algHom_apply F0.val tt (q j)).symm
  have hsum : ∑ j, pj j • x j = 0 := by
    have e : (∑ j, pj j • x j) = ∑ j, ∑ b : Fin (M + 1), c (j, b) • (x j * t ^ (b : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hpj, hq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, mul_comm]
    rw [e, ← Fintype.sum_prod_type']
    exact hc
  have h0 := (Fintype.linearIndependent_iff.1 hli) pj hsum j0
  have hq0 : q j0 = 0 := by
    by_contra hne
    apply htr
    refine ⟨q j0, hne, ?_⟩
    rw [← hpj, h0]
    rfl
  have := congrArg (fun p => Polynomial.coeff p (b0 : ℕ)) hq0
  simpa [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this

theorem isFunField_of_linearIndependent_card_le {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K] {t : E}
    (htr : Transcendental K t) (m : ℕ)
    (hkey : ∀ s : Finset E, LinearIndependent (IntermediateField.adjoin K {t}) (fun i : s => (i : E)) →
      s.card ≤ m) : IsFunField K E := by
  have hrank : Module.rank (IntermediateField.adjoin K {t}) E ≤ m := rank_le hkey
  have : Module.Finite (IntermediateField.adjoin K {t}) E :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  refine ⟨?_, ⟨t, htr, Algebra.IsAlgebraic.of_finite _ E⟩, fun a ha => mem_range_algebraMap_of_isAlgebraic a ha⟩
  rw [IntermediateField.fg_top_iff]
  have : Algebra.EssFiniteType K (IntermediateField.adjoin K {t}) :=
    IntermediateField.essFiniteType_iff.2 ⟨{t}, by simp⟩
  exact Algebra.EssFiniteType.comp K (IntermediateField.adjoin K {t}) E

end UltralimitFunctionField
end G
end PadicSections
