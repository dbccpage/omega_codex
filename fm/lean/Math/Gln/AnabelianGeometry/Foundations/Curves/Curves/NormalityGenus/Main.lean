import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.GenusFromDimensions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.FractionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.RationalFunctionBasis
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.PoleExists
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.MonomialCount
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.SeparatingValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.WeightedSpan

noncomputable section

namespace PadicSections
namespace V

open B

theorem table_normality_lemma : MulTableNormalityLemma.{0} := by
  intro K _ _ m d c hdeg hic F' _ _ x om hrel hind hgen
  have hi : LinearIndependent K (TableMonomial x om) := hind
  have htr : Transcendental K x := transcendental_of_linearIndependent_tableMonomial hrel hi
  have hF : IsFunField K F' :=
    ⟨fg_top_of_adjoin_insert_range_eq_top hgen, ⟨x, htr, isAlgebraic_adjoin_of_tableMonomial hrel hi hgen⟩, mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₄⟩
  refine ⟨hF, ?_, htr, finrank_adjoin_eq_of_tableMonomial hrel hi hgen⟩
  obtain ⟨V0, hK0, hx0⟩ := exists_valuationSubring_notMem_of_transcendental htr
  let P : HPlace K F' := ⟨V0, hK0, fun h => hx0 (h ▸ ValuationSubring.mem_top _)⟩
  have hU : ∀ V : HPlace K F', ∃ t, IsUnif V t := (CBaseT_base K F' hF).2.1
  refine isGenus_of_finrank_single_eq hF P (PoleOrderGapCount d) (Finset.univ.sup d) fun k hk => ?_
  have hdk : ∀ i, d i ≤ k := fun i => le_trans (Finset.le_sup (Finset.mem_univ i)) hk
  have hL : LSp (Finsupp.single P (k : ℤ)) = Submodule.span K (TableMonomial x om ''
      ↑((Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
        (fun a => (m + 1) * a.1 + d a.2 ≤ k))) := by
    ext f
    rw [CPMove_mem, mem_riemannRochSpace_single_iff_weight_le P hdeg hrel hgen hx0 hU
      (fun f hf => exists_valuationSubring_notMem_of_notMem_adjoin hrel hi hgen hf) k f, mem_span_weight_le_iff_tableMaxSupportWeight_le]
  rw [hL, span_finrank d hi k]
  exact card_weight_le_eq_sub_poleOrderGapCount m d hdeg.2.1 k hdk

end V
end PadicSections
