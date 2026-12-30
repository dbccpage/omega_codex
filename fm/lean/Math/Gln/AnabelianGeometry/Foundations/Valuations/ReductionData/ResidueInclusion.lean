import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.FundamentalInequality
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldDescent

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def grdDataExGlueA_hom {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (h : W.comap (algebraMap k₁ L) = O) :
    O →+* W :=
  (algebraMap k₁ L).restrict O W (fun x hx => by rw [← h] at hx; exact hx)

theorem grdDataExGlueA_hom_apply {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (h : W.comap (algebraMap k₁ L) = O)
    (x : O) : (grdDataExGlueA_hom O W h x : L) = algebraMap k₁ L x := rfl

theorem grdDataExGlueA_local {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (h : W.comap (algebraMap k₁ L) = O) :
    IsLocalHom (grdDataExGlueA_hom O W h) := by
  subst h
  constructor
  intro x hu
  have hx : (x : k₁) ≠ 0 := by
    rintro h0
    have : grdDataExGlueA_hom _ W rfl x = 0 := by
      apply Subtype.ext
      rw [grdDataExGlueA_hom_apply, h0, map_zero]
      rfl
    rw [this] at hu
    exact not_isUnit_zero hu
  rw [ValuationSubring.valuation_eq_one_iff, Hzk.comap_valuation_eq_one_iff₃ _ W _ hx]
  exact (W.valuation_eq_one_iff _).1 hu

theorem grdDataExGlueA_algClosed {k₁ : Type} [Field k₁] [IsAlgClosed k₁]
    (O : ValuationSubring k₁) : IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)
  obtain ⟨q, hqmap, hqdeg, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  have hdeg : (q.map (algebraMap O k₁)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (IsFractionRing.injective O k₁), hqdeg]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O c := ⟨q, hqm, by rw [IsRoot, eval_map] at hc; exact hc⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have hq0 : q.eval y = 0 := by
    apply IsFractionRing.injective O k₁
    rw [map_zero, ← eval₂_at_apply, hy]
    rw [IsRoot, eval_map] at hc
    exact hc
  rw [← hqmap, eval_map, eval₂_at_apply, hq0, map_zero]

end G
end PadicSections
