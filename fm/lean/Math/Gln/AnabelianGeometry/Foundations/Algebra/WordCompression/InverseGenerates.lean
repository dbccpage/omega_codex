import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.PreservedLines
import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.DeterminantOne

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

include hX in
theorem closure_eq_top_of_mul_eq_one (ρb : BaseWittLevelRing X om 1) (hρ : (1 - cK X om 1) * ρb = 1) :
    Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) = ⊤ := by
  haveI : Finite (BaseWittLevelRing X om 1) := finite_baseWittLevelRing X om hX.2.2.2.1 1
  have h1 : 1 - cK X om 1 ∈ Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) := mem_closure_of_mul_eq_one_of_finite _ _ hρ
  have hc : cK X om 1 ∈ Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) := by
    have : cK X om 1 = 1 - (1 - cK X om 1) := by ring
    rw [this]; exact Subring.sub_mem _ (Subring.one_mem _) h1
  rw [eq_top_iff, ← closure_singleton_cK_eq_top X om 1, Subring.closure_le, Set.singleton_subset_iff]
  exact hc

include hX in
theorem closure_eq_top_of_sub_one_mul_sub_one_eq_one (ρb : BaseWittLevelRing X om 1) (hρ : (cK X om 1 - 1) * (ρb - 1) = 1) :
    Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) = ⊤ := by
  haveI : Finite (BaseWittLevelRing X om 1) := finite_baseWittLevelRing X om hX.2.2.2.1 1
  have h0 : ρb - 1 ∈ Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) :=
    Subring.sub_mem _ (Subring.subset_closure (Set.mem_singleton _)) (Subring.one_mem _)
  have h1 : cK X om 1 - 1 ∈ Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) := by
    have := mem_closure_of_mul_eq_one_of_finite _ _ hρ
    exact (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h0)) this
  have hc : cK X om 1 ∈ Subring.closure ({ρb} : Set (BaseWittLevelRing X om 1)) := by
    have : cK X om 1 = (cK X om 1 - 1) + 1 := by ring
    rw [this]; exact Subring.add_mem _ h1 (Subring.one_mem _)
  rw [eq_top_iff, ← closure_singleton_cK_eq_top X om 1, Subring.closure_le, Set.singleton_subset_iff]
  exact hc

theorem closure_eq_top_of_closure_quotPowReduction (ρ : BaseWittLevelRing X om (j + 1))
    (hρ : Subring.closure ({QuotPowReduction (W0 X om) (p : W0 X om) j ρ} : Set (BaseWittLevelRing X om 1)) = ⊤) :
    Subring.closure ({ρ} : Set (BaseWittLevelRing X om (j + 1))) = ⊤ :=
  closure_eq_top_of_closure_reduction_eq_top _ (quotPowReduction_surjective X om j) p (j + 1) (prime_pow_kappa_eq_zero_Wv X om (j + 1)) (exists_eq_prime_mul_of_quotPowReduction_eq_zero X om j) ρ hρ

end Hzk
end G
end PadicSections
