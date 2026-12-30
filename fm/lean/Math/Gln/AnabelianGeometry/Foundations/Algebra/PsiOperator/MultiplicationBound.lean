import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.Filtration

noncomputable section

namespace PadicSections
namespace G
namespace PsiFb

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
  (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem psiOperator_aux_one_eq_one : tk om q 1 = 1 := by
  have h : om.om (algebraMap k (AlgebraicClosure k) 1) ∈ TeichmullerWittSubring k om q := by
    rw [map_one, TeichmullerLiftPowers.teichmullerMap_one₃]; exact one_mem _
  unfold tk
  rw [dif_pos h]
  apply Subtype.ext
  simp [TeichmullerLiftPowers.teichmullerMap_one₃]

theorem liftPoly_one : coefficientwiseWittLift om q κ (1 : k[X]) = 1 := by
  unfold coefficientwiseWittLift
  rw [Polynomial.sum_def, ← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero,
    psiOperator_aux_one_eq_one, map_one, monomial_zero_left, C_1]

theorem liftPoly_zero : coefficientwiseWittLift om q κ (0 : k[X]) = 0 := by
  unfold coefficientwiseWittLift
  exact Polynomial.sum_zero_index _

theorem coeff_sum_mono {A : Type} [CommRing A] (P : k[X][X]) (g : k[X] → A) (hg : g 0 = 0)
    (m : ℕ) : (P.sum fun n c => monomial n (g c)).coeff m = g (P.coeff m) := by
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · have h' : P.coeff m = 0 := by simpa using h
    rw [h', hg]

theorem coeff_liftedPoly_eq_algebraMap (m : ℕ) : (LevelPolynomialLift om q κ Fs Fb).coeff m =
    algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ (Fb.coeff m)) :=
  coeff_sum_mono Fb (fun c => algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ c))
    (by simp only [liftPoly_zero, map_zero]) m

theorem natDegree_Fk_le₂ : (LevelPolynomialLift om q κ Fs Fb).natDegree ≤ Fb.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_liftedPoly_eq_algebraMap, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), liftPoly_zero, map_zero]

theorem monic_Fk_of_monic (hm : Fb.Monic) : (LevelPolynomialLift om q κ Fs Fb).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one Fb.natDegree (natDegree_Fk_le₂ om q κ Fs Fb) ?_
  rw [coeff_liftedPoly_eq_algebraMap]
  have : Fb.coeff Fb.natDegree = 1 := hm
  rw [this, liftPoly_one, map_one]

theorem rep (hm : Fb.Monic) (a : LevelAdjoinRootRing om q κ Fs Fb) : ∃ v : ℕ → A0k om q κ Fs,
    a = ∑ l ∈ Finset.range Fb.natDegree, AdjoinRoot.of _ (v l) * levelAdjoinedRoot om q κ Fs Fb ^ l := by
  rcases subsingleton_or_nontrivial (LevelAdjoinRootRing om q κ Fs Fb) with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hmo := monic_Fk_of_monic om q κ Fs Fb hm
  have hne : LevelPolynomialLift om q κ Fs Fb ≠ 1 := by
    intro h1
    have e := congrArg (AdjoinRoot.mk (LevelPolynomialLift om q κ Fs Fb)) h1
    rw [AdjoinRoot.mk_self, map_one] at e
    exact zero_ne_one e
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  have hlt := natDegree_modByMonic_lt g hmo hne
  have hd := natDegree_Fk_le₂ om q κ Fs Fb
  refine ⟨(g %ₘ LevelPolynomialLift om q κ Fs Fb).coeff, ?_⟩
  have e1 : AdjoinRoot.mk (LevelPolynomialLift om q κ Fs Fb) g = AdjoinRoot.mk (LevelPolynomialLift om q κ Fs Fb) (g %ₘ LevelPolynomialLift om q κ Fs Fb) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨g /ₘ LevelPolynomialLift om q κ Fs Fb, by linear_combination (modByMonic_add_div g (LevelPolynomialLift om q κ Fs Fb)).symm⟩
  rw [e1, ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' (n := Fb.natDegree) (by omega)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

theorem adjoinRoot_filtration_mono {m m' : ℕ} (h : m ≤ m') : LevelAlgebraFiltration om q κ Fs Fb m ≤ LevelAlgebraFiltration om q κ Fs Fb m' := by
  unfold LevelAlgebraFiltration
  exact Submodule.span_mono (Set.image2_subset (DenominatorFiltration.mono h) subset_rfl)

theorem gen_mem {m : ℕ} {c : A0k om q κ Fs} (hc : c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) m) {l : ℕ}
    (hl : l < Fb.natDegree) : AdjoinRoot.of _ c * levelAdjoinedRoot om q κ Fs Fb ^ l ∈ LevelAlgebraFiltration om q κ Fs Fb m :=
  Submodule.subset_span ⟨c, hc, l, Set.mem_Iio.mpr hl, rfl⟩

theorem exists_mul_mem_filtration_add₂ (hm : Fb.Monic) (u : LevelAdjoinRootRing om q κ Fs Fb) : ∃ c, ∀ M, ∀ g ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) M,
    AdjoinRoot.of _ g * u ∈ LevelAlgebraFiltration om q κ Fs Fb (M + c) := by
  obtain ⟨v, rfl⟩ := rep om q κ Fs Fb hm u
  choose cf hcf using fun l => PsiFa.ex_mem (v l)
  refine ⟨∑ l ∈ Finset.range Fb.natDegree, cf l, fun M g hg => ?_⟩
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_assoc, ← map_mul]
  refine gen_mem om q κ Fs Fb (DenominatorFiltration.mono ?_ (PsiFa.mul_mem hg (hcf l))) (Finset.mem_range.mp hl)
  exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl) M

end PsiFb
end G
end PadicSections
