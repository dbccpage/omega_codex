import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.PointsOfPlace

noncomputable section

namespace PadicSections
namespace G
namespace PointCountSumOverPlaces

open B

attribute [local instance] ResidueFieldEmbeddings.alg

variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
def TeichmullerNormValue {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (S : Set (ValuationSubring F)) (b : F)
    (v : HPlace k F) : PadicAlgCl p :=
  if v.1 ∈ S then 0 else
    om.om (algebraMap k (AlgebraicClosure k) (Algebra.norm k (KummerReductionSourceData.resid v.1 b)))

theorem Xv_mem_WF [Finite k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (S : Set (ValuationSubring F))
    (b : F) (v : HPlace k F) : TeichmullerNormValue om S b v ∈ KummerReductionSourceData.TeichmullerWittSubring k om (Nat.card k) := by
  unfold TeichmullerNormValue
  split_ifs
  · exact Subring.zero_mem _
  · apply Subring.subset_closure
    refine Set.mem_union_right _ ⟨_, ?_, rfl⟩
    show _ ^ Nat.card k = _
    rw [← map_pow]
    congr 1
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _

def ResidueEmbeddingsOffSet (S : Set (ValuationSubring F)) (v : HPlace k F) (m : ℕ) :
    Set (IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k) :=
  {φ | v.1 ∉ S ∧ φ ∈ ResidueFieldEmbeddings.ResidueFieldEmbeddings₂ v m}

theorem pts_eq [Finite k] (S : Set (ValuationSubring F)) (m : ℕ) (hdeg : ∀ v : HPlace k F, 1 ≤ v.deg) :
    KummerReductionSourceData.Pts (K := F) k S (Nat.card k ^ m) =
      ⋃ v ∈ {v : HPlace k F | v.deg ∣ m}, Sigma.mk v.1 '' ResidueEmbeddingsOffSet S v m := by
  ext ⟨w, φ⟩
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hPl, hS, h1, h2⟩
    let v : HPlace k F := ⟨w, hPl.2, hPl.1⟩
    have hφ : φ ∈ ResidueFieldEmbeddings.ResidueFieldEmbeddings₂ v m := ⟨h1, h2⟩
    exact ⟨v, ResidueFieldEmbeddings.em_dvd v (hdeg v) m hφ, φ, ⟨hS, hφ⟩, rfl⟩
  · rintro ⟨v, -, ψ, ⟨hS, h1, h2⟩, he⟩
    cases he
    exact ⟨⟨v.2.2, v.2.1⟩, hS, h1, h2⟩


theorem const_sum {α R : Type} [AddCommMonoid R] (s : Set α) (hs : s.Finite) (c : R) :
    ∑ᶠ x ∈ s, c = s.ncard • c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card _ hs]

end PointCountSumOverPlaces

open B PointCountSumOverPlaces in
theorem pointCount_eq_powerSum_places : PointCountEqPowerSum := by
  intro p _ k F _ _ _ _ hF om S b
  classical
  have hP := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds k F hF
  have hdeg := FunctionFieldLFunctionRoots.one_le_place_deg₂ hP
  refine ⟨TeichmullerNormValue om S b, fun v => Xv_mem_WF om S b v, fun m hm => ?_⟩
  obtain ⟨C, hC⟩ := hP.2.2
  have hPfin : {v : HPlace k F | v.deg ∣ m}.Finite := by
    refine ((Nat.divisors m).finite_toSet.biUnion fun n _ => (hC n).1).subset ?_
    intro v hv
    exact Set.mem_biUnion (Nat.mem_divisors.2 ⟨hv, by omega⟩) rfl
  have hR : PlacePowerSum (TeichmullerNormValue om S b) ∅ m = ∑ᶠ v ∈ {v : HPlace k F | v.deg ∣ m},
      (v.deg : PadicAlgCl p) * TeichmullerNormValue om S b v ^ (m / v.deg) := by
    unfold PlacePowerSum
    exact finsum_congr fun v => by simp only [Set.notMem_empty, not_false_eq_true, true_and, Set.mem_ofPred_eq]
  rw [hR]
  unfold KummerReductionSourceData.sm
  rw [pts_eq S m hdeg, finsum_mem_biUnion]
  · refine finsum_mem_congr rfl fun v hv => ?_
    have hv' : v.deg ∣ m := hv
    rw [finsum_mem_image sigma_mk_injective.injOn]
    have hpos : 1 ≤ m / v.deg := Nat.div_pos (Nat.le_of_dvd (by omega) hv') (hdeg v)
    by_cases hS : v.1 ∈ S
    · have he : ResidueEmbeddingsOffSet S v m = ∅ := Set.eq_empty_of_forall_notMem fun φ h => h.1 hS
      rw [he, finsum_mem_empty]
      unfold TeichmullerNormValue
      rw [if_pos hS, zero_pow (by omega), mul_zero]
    · rw [finsum_mem_congr rfl fun φ hφ => ResidueFieldEmbeddings.val om v (hdeg v) m hm b hφ.2]
      have he : ResidueEmbeddingsOffSet S v m = ResidueFieldEmbeddings.ResidueFieldEmbeddings₂ v m := by
        ext φ; simp [ResidueEmbeddingsOffSet, hS]
      have hfc := ResidueFieldEmbeddings.em_finite_card v (hdeg v) m
      rw [he, const_sum _ hfc.1, hfc.2, if_pos hv', nsmul_eq_mul]
      unfold TeichmullerNormValue
      rw [if_neg hS]
  · intro v _ w _ hvw
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨φ, -, rfl⟩ ⟨ψ, -, he⟩
    exact hvw (Subtype.ext (congrArg Sigma.fst he).symm)
  · exact hPfin
  · intro v _
    exact ((ResidueFieldEmbeddings.em_finite_card v (hdeg v) m).1.subset fun φ h => h.2).image _

theorem newtonCoefficients_mem_witt : NewtonCoefficientsMemWitt := newtonCoefficients_mem_witt_of_pointCount pointCount_eq_powerSum_places

end G
end PadicSections
