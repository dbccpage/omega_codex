import Mathlib

noncomputable section
open Classical Polynomial

namespace PadicSections.G.FunctionFieldLanglands.AlgClosedResidueField₂

theorem isAlgClosed_residue {E : Type} [Field E] [IsAlgClosed E] (O : ValuationSubring E) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  obtain ⟨P, hPp, hPdeg, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts p |>.2 fun n =>
      IsLocalRing.residue_surjective (p.coeff n)) hp
  have hdeg : (P.map (algebraMap O E)).degree ≠ 0 := by
    rw [hPm.degree_map, Polynomial.degree_eq_natDegree hPm.ne_zero, hPdeg,
      ← Polynomial.degree_eq_natDegree hp.ne_zero]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hri : IsIntegral O r := ⟨P, hPm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hri
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : P.eval₂ (algebraMap O E) r = 0 := by
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr
  rw [← hy, Polynomial.eval₂_hom] at h0
  have h1 : P.eval y = 0 := (FaithfulSMul.algebraMap_injective O E) (by rw [h0, map_zero])
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h1, map_zero]

end PadicSections.G.FunctionFieldLanglands.AlgClosedResidueField₂
