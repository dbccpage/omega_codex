import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.Induction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.AbstractData
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.AddingPlace

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B
open scoped Classical

theorem one_mem_riemannRochSpace_of_nonneg₃ {k N : Type} [Field k] [Field N] [Algebra k N] (E : HDiv k N) (hE : 0 ≤ E) :
    (1 : N) ∈ LSp E := by
  apply Submodule.subset_span
  intro V t ht
  rw [map_one]
  exact one_le_zpow_of_nonpos₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le
    (by have := hE V; simp at this; omega)

theorem artinSchreierClasses_of_unitRoots_of_section (hTL3 : AbelianisedLayerKummer.SingleFunctionFieldTorsion) (hZt : StableRankEqUnitRootCount) (hV : P1V) : AbstractArtinSchreierFiniteTorsion := by
  intro p k N _ _ _ g d s P x0 hD
  obtain ⟨hp, hac, hch, halg, hF, hg, hd, hs, horb, hmon, hdeg, hW, hx0, hdeg1⟩ := hD
  have := hac; have := hch; have : Fact p.Prime := ⟨hp⟩
  have hdegD : (placeMultipleDivisor x0 1).deg = 1 := by
    simp [placeMultipleDivisor, HDiv.deg, Finsupp.sum_single_index, hdeg1]
  obtain ⟨hFD, -⟩ := dualCohomologyDimension_holds k N hF g hg {x0} (Set.finite_singleton _) (Set.singleton_nonempty _)
    (placeMultipleDivisor x0 1) (by rw [hdegD]; norm_num)
  obtain ⟨⟨T, hT⟩, -⟩ := stableRankAddPlace_holds k N p 1 {x0}
    ⟨hac, hp, hch, le_rfl, hF, Set.finite_singleton _, Set.singleton_nonempty _⟩ (placeMultipleDivisor x0 1) 1
    (by rw [hdegD]; norm_num)
    (one_mem_riemannRochSpace_of_nonneg₃ _ (by
      intro V
      have h1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_le
      simp only [placeMultipleDivisor, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by rw [pow_one]; omega) (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)))
  have hT' : IsFrobeniusPowerOperator {x0} (placeMultipleDivisor x0 1) p 1 T := by
    intro x; rw [hT x, pow_one]
  have hTs : ∀ (c : k) (ξ : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)), T (c • ξ) = c ^ p • T ξ := by
    intro c ξ
    induction ξ using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, hT', hT', ← Submodule.Quotient.mk_smul]
      congr 1
      simp [Algebra.smul_def, mul_pow, map_pow]
  obtain ⟨hcard, -⟩ := semilinearLangTheorem_holds k p _ T hTs
  obtain ⟨PP, hPP, hcnt⟩ := hZt p k N g d s P x0
    ⟨hp, hac, hch, halg, hF, hg, hd, hs, horb, hmon, hdeg, hW, hx0, hdeg1⟩ T hT'
  have hpic := hTL3 p hp k N halg hF g hg d hd s hs horb P hmon hdeg hW PP hPP
  rw [hcnt, ← hcard] at hpic
  have hne : Nat.card {ξ // T ξ = ξ} ≠ 0 := by
    rw [hcard]; exact pow_ne_zero _ hp.ne_zero
  have hfin : Finite {ξ // T ξ = ξ} := Nat.finite_of_card_ne_zero hne
  obtain ⟨V, hVf, hVc, hV1, hV2⟩ := hV p k N hp hac hch hF x0 hdeg1 T hT' hfin
  refine ⟨Nat.finite_of_card_ne_zero (by rw [hpic]; exact hne), V, hVf, ?_, hV1, hV2⟩
  rw [hpic, hVc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
