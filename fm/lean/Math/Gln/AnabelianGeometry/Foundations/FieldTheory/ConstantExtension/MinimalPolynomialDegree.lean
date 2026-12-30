import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Polynomial

theorem natDegree_minpoly_eq_of_algClosed_in {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (hc : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) {α : HE.Cl K}
    (hα : IsIntegral ka α) : (minpoly K α).natDegree = (minpoly ka α).natDegree := by
  classical
  have hK : IsIntegral K α := hα.tower_top
  have hdvd : minpoly K α ∣ (minpoly ka α).map (algebraMap ka K) :=
    minpoly.dvd K α (by rw [aeval_map_algebraMap, minpoly.aeval])
  have hle : (minpoly K α).natDegree ≤ (minpoly ka α).natDegree := by
    have := natDegree_le_of_dvd hdvd ((minpoly.monic hα).map (algebraMap ka K)).ne_zero
    rwa [natDegree_map] at this
  apply le_antisymm hle
  set P : (HE.Cl K)[X] := (minpoly K α).map (algebraMap K (HE.Cl K)) with hP
  have hPm : P.Monic := (minpoly.monic hK).map _
  have hspl : P.Splits := IsAlgClosed.splits P
  have hroot : ∀ r ∈ P.roots, IsAlgebraic ka r := by
    intro r hr
    have hr0 : P.IsRoot r := isRoot_of_mem_roots hr
    have h1 : ((minpoly ka α).map (algebraMap ka (HE.Cl K))).IsRoot r := by
      obtain ⟨g, hg⟩ := hdvd
      have : (minpoly ka α).map (algebraMap ka (HE.Cl K)) = P * g.map (algebraMap K (HE.Cl K)) := by
        rw [hP, ← Polynomial.map_mul, ← hg, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      rw [this, IsRoot, eval_mul, hr0.eq_zero, zero_mul]
    refine ⟨minpoly ka α, minpoly.ne_zero hα, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]; exact h1
  set S : IntermediateField ka (HE.Cl K) := algebraicClosure ka (HE.Cl K) with hS
  have hlift : P ∈ Polynomial.lifts (S.val : S →+* HE.Cl K) := by
    rw [hspl.eq_prod_roots_of_monic hPm]
    refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    have hrS : r ∈ S := mem_algebraicClosure_iff.2 (hroot r hr)
    exact (mem_lifts _).2 ⟨X - C ⟨r, hrS⟩, by simp⟩
  have hcoef : ∀ n, (minpoly K α).coeff n ∈ Set.range (algebraMap ka K) := by
    intro n
    apply hc
    have h1 : P.coeff n ∈ Set.range (S.val : S →+* HE.Cl K) :=
      (lifts_iff_coeff_lifts P).1 hlift n
    obtain ⟨s, hs⟩ := h1
    have h2 : IsAlgebraic ka (algebraMap K (HE.Cl K) ((minpoly K α).coeff n)) := by
      rw [← coeff_map, ← hP, ← hs]
      exact mem_algebraicClosure_iff.1 s.2
    exact (isAlgebraic_algebraMap_iff (algebraMap K (HE.Cl K)).injective).1 h2
  obtain ⟨Q, hQ⟩ := (lifts_iff_coeff_lifts (minpoly K α)).2 hcoef
  change Q.map (algebraMap ka K) = minpoly K α at hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl; rw [Polynomial.map_zero] at hQ; exact minpoly.ne_zero hK hQ.symm
  have hQa : aeval α Q = 0 := by
    rw [← aeval_map_algebraMap K, hQ, minpoly.aeval]
  have := natDegree_le_of_dvd (minpoly.dvd ka α hQa) hQ0
  rw [← hQ, natDegree_map]; exact this

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
