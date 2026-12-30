import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineBAlgCl_holds : ResidueFieldAlgClosed := by
  intro k₁ _ O hk
  refine IsAlgClosed.of_exists_root _ (fun p hm hirr => ?_)
  have hlift : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q, hqmap, hqdeg, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hm
  have hdeg : (q.map (algebraMap O k₁)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective O k₁), hqdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O r := ⟨q, hqm, by rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr⟩
  obtain ⟨s, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := k₁)).1 hint
  refine ⟨IsLocalRing.residue O s, ?_⟩
  have h0 : q.eval s = 0 := by
    apply IsFractionRing.injective O k₁
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hqmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]
