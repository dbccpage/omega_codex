import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

open Cardinal

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cardinalMk_padic_le_continuum₂ (q : ℕ) [Fact q.Prime] : #ℚ_[q] ≤ 𝔠 := by
  have h1 : #ℚ_[q] ≤ #(CauSeq ℚ (padicNorm q)) :=
    Cardinal.mk_le_of_surjective (f := (CauSeq.Completion.mk : CauSeq ℚ (padicNorm q) → ℚ_[q]))
      (fun x => Quotient.exists_rep x)
  have h2 : #(CauSeq ℚ (padicNorm q)) ≤ #(ℕ → ℚ) :=
    Cardinal.mk_le_of_injective (f := fun s : CauSeq ℚ (padicNorm q) => (s : ℕ → ℚ))
      (fun a b h => Subtype.ext h)
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

theorem cardinalMk_padicAlgCl (q : ℕ) [Fact q.Prime] : #(PadicAlgCl q) = 𝔠 := by
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[q] (PadicAlgCl q)).trans
      (max_le (cardinalMk_padic_le_continuum₂ q) Cardinal.aleph0_le_continuum)
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[q]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[q] (PadicAlgCl q)).injective)

theorem V0_holds : V0 := by
  intro l p _ hp
  have : Fact p.Prime := ⟨hp⟩
  have hc : #(EllAdicAlgClosure l) = #(PadicAlgCl p) := by
    rw [show EllAdicAlgClosure l = PadicAlgCl l from rfl, cardinalMk_padicAlgCl, cardinalMk_padicAlgCl]
  have hK : ℵ₀ < #(EllAdicAlgClosure l) := by
    rw [show EllAdicAlgClosure l = PadicAlgCl l from rfl, cardinalMk_padicAlgCl]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hK (Cardinal.eq.1 hc)
  refine ⟨(Valued.v : Valuation (PadicAlgCl p) NNReal).comap e.toRingHom, ?_⟩
  rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast,
    PadicAlgCl.valuation_p]
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

end FunctionFieldLFunctionRoots
end G
end PadicSections
