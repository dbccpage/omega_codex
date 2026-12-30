import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.UnramifiedRoot
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.KummerNotPower
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ReductionOfUnit

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem tower_descent_step_of_parts (hStep : KummerStepGoodReduction) (hNoPow : ReductionOfNonPowerIsNonPower)
    (hUnr : KummerCoverUnramifiedOff) (hRU : Api_RedUnit5G.{0}) : TowerReductionInductionStep := by
  intro E _ O F _ _ Fb _ _ S l hE hl hl0 R F' _ _ _ _ _ _ hUF K _ hKdeg y f hy hadj
  have : IsAlgClosed E := hE.1
  have hl1 : 1 < l := hl.one_lt
  have hf0 : f ≠ 0 := by
    intro h0
    exact not_exists_pow_eq_of_kummer_finrank (E := E) l hl1 hKdeg y f hy hadj
      ⟨0, by rw [h0, zero_pow (by omega)]⟩
  have hyF : ((y : F')) ^ l = algebraMap F F' f := by
    have := congrArg (fun x : K => (x : F')) hy
    simpa using this
  have hU : IsDivisorDivisibleOff S l f := isDivisorDivisibleOff_of_unramified_root R.Gr.fun_F S hUF l (by omega) f hf0 (y : F') hyF
  obtain ⟨d, hd0, hfA, hv⟩ := exists_const_pow_mul_valuation_eq_one R.Gr l (by omega) f hf0
  have hU' := isDivisorDivisibleOff_mul_const_pow S l f d hd0 hU
  set f' := f * (algebraMap E F d) ^ l with hf'
  set y' : K := y * algebraMap F K (algebraMap E F d) with hy'def
  have hy' : y' ^ l = algebraMap F K f' := by
    rw [hy'def, hf', mul_pow, hy, map_mul, map_pow]
  have hadj' : IntermediateField.adjoin F ({y'} : Set K) = ⊤ := by
    have hyin : y ∈ IntermediateField.adjoin F ({y'} : Set K) := by
      have hdK : algebraMap F K (algebraMap E F d) ≠ 0 := by
        rw [Ne, map_eq_zero, map_eq_zero]; exact hd0
      have : y = y' * algebraMap F K (algebraMap E F d)⁻¹ := by
        rw [hy'def, map_inv₀, mul_assoc, mul_inv_cancel₀ hdK, mul_one]
      rw [this]
      exact IntermediateField.mul_mem _ (IntermediateField.mem_adjoin_simple_self F y')
        (IntermediateField.algebraMap_mem _ _)
    apply top_unique
    rw [← hadj]
    exact IntermediateField.adjoin_simple_le_iff.2 hyin
  have hnp := not_exists_pow_eq_of_kummer_finrank (E := E) l hl1 hKdeg y' f' hy' hadj'
  have hred0 : R.Gr.red f' ≠ 0 := by
    rw [Defs_red_mem _ hfA, Ne, R.Gr.res_eq_zero, not_lt]; exact hv.ge
  have hnpb := hNoPow E O F Fb S l hE hl hl0 R f' hfA hU' hred0 hnp
  set g := R.Gr.res ⟨f', hfA⟩ with hg
  have hirr : Irreducible (X ^ l - C g) :=
    X_pow_sub_C_irreducible_of_prime hl (fun b hb => hnpb ⟨b, hb⟩)
  have : Fact (Irreducible (X ^ l - C g)) := ⟨hirr⟩
  have hp0 : (X ^ l - C g) ≠ 0 := hirr.ne_zero
  have hyb : (AdjoinRoot.root (X ^ l - C g)) ^ l =
      algebraMap Fb (AdjoinRoot (X ^ l - C g)) g := by
    have := AdjoinRoot.eval₂_root (X ^ l - C g)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    rw [this, AdjoinRoot.algebraMap_eq]
  have hadjb := IntermediateField.adjoin_root_eq_top (X ^ l - C g)
  obtain ⟨R', h1, h2, h3, h4, -⟩ := hStep E O F Fb S l hE hl hl0 R f' hfA hU' hnpb K y' hy'
    hadj' (AdjoinRoot (X ^ l - C g)) (AdjoinRoot.root _) hyb hadjb
  refine ⟨AdjoinRoot (X ^ l - C g), inferInstance, inferInstance, inferInstance, inferInstance,
    R', h1, h2, h3, h4, (AdjoinRoot.powerBasis hp0).finite, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  · exact hUnr (IsLocalRing.ResidueField O) Fb (AdjoinRoot (X ^ l - C g)) hE.2.2.1 R.Gr.isFunField_reduction
      R'.Gr.isFunField_reduction R.redSet l hl.pos hl0 g _ hyb hadjb
      (isDivisorDivisibleOff_residue_of_valuation_eq_one hRU hE R l f' hfA hv hU')

end G
end PadicSections
