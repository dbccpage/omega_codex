import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.NormSurjective

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCoverNorm

theorem finiteDimensional_adjoin_simple_of_isAlgebraic (k F : Type) [Field k] [Field F] [Algebra k F] (t : F)
    (hFG : (⊤ : IntermediateField k F).FG)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k ({t} : Set F)) F) :
    FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F := by
  set Kt := IntermediateField.adjoin k ({t} : Set F)
  obtain ⟨S, hS⟩ := hFG
  have htop : IntermediateField.adjoin Kt (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (S : Set F) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin k (S : Set F) ≤
        (IntermediateField.adjoin Kt (S : Set F)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin Kt (S : Set F)
    exact hle hx
  have hfin : FiniteDimensional Kt (IntermediateField.adjoin Kt (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := Kt) (E := F)).toLinearEquiv.finiteDimensional

theorem normStatement_holds : NormOrNormalizerStatement := by
  intro k F F' _ _ _ _ _ _ _ _ hCI hF hF' c l e hl hlk hdeg hcyc f hf
  obtain ⟨hFG, ⟨t, ht, halg⟩, -⟩ := hF
  set Kt := IntermediateField.adjoin k ({t} : Set F)
  have : FiniteDimensional Kt F := finiteDimensional_adjoin_simple_of_isAlgebraic k F t hFG halg
  have := c.hfin
  have := c.hgal
  let t' : Kt := ⟨t, IntermediateField.mem_adjoin_simple_self k t⟩
  let j : Polynomial k →+* Kt := (Polynomial.aeval t').toRingHom
  have hjF : ∀ p : Polynomial k, ((j p : Kt) : F) = Polynomial.aeval t p := by
    intro p
    simp only [j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show t = Kt.val t' from rfl, Polynomial.aeval_algHom_apply]
    rfl
  have hj : Function.Injective j := by
    intro p q hpq
    have := congrArg (fun a : Kt => (a : F)) hpq
    simp only [hjF] at this
    exact (transcendental_iff_injective.mp ht) this
  have hfrac : ∀ a : Kt, ∃ p q : Polynomial k, j q ≠ 0 ∧ a = j p / j q := by
    intro a
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := t) (a : F)).mp a.2
    by_cases hs : Polynomial.aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext
      rw [hrs, hs, div_zero]
      simp
    · refine ⟨r, s, fun h => hs (by rw [← hjF, h]; rfl), ?_⟩
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, hjF, hjF]
  obtain ⟨h, hh, hN⟩ := NormFormSurjective.exists_ne_zero_algebraNorm_eq k Kt F F' j hj hfrac f hf
  refine ⟨1, h, one_ne_zero, hh, ?_⟩
  rw [map_one, one_mul, PadicSections.K.ConjugateProduct, finprod_eq_prod_of_fintype,
    ← Algebra.norm_eq_prod_automorphisms, hN]

end UnramifiedCoverNorm
end G
end PadicSections
