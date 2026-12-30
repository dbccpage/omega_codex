import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.TermBounds
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O4
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

def WittLiftTerm (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (x : WittVector l O) (i : ℕ) : R :=
  ((l : ℕ) : R) ^ i * ((te (IntegralFrobeniusInvPow D i (x.coeff i)) : D.A) : R)

def WittLiftFun (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (x : WittVector l O) : R := ∑' i, WittLiftTerm D te x i

theorem truncatedWittLift_eq (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (n : ℕ) (x : WittVector l O) :
    TruncatedWittLift D te n x = ∑ i ∈ Finset.range (n + 1), WittLiftTerm D te x i := rfl

theorem summable_witt_terms (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (x : WittVector l O) : Summable (WittLiftTerm D te x) := by
  have := D.uf.2.2.1
  exact Summable.of_norm_bounded (g := fun i => ‖(ϖ : ℂ_[l])‖ ^ i)
    (summable_geometric_of_lt_one (norm_nonneg _) D.uf.1.2.1) (fun i => (prime_pow_mul_teichmuller_mem_and_norm_le D te i _).2)

theorem norm_wittLiftFun_sub_truncatedWittLift_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (n : ℕ) (x : WittVector l O) :
    ‖WittLiftFun D te x - TruncatedWittLift D te n x‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
  have hU := D.uf.2.2.2
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have ht := (summable_witt_terms D te x).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N => ‖∑ i ∈ Finset.range N, WittLiftTerm D te x i - TruncatedWittLift D te n x‖) atTop
      (nhds ‖WittLiftFun D te x - TruncatedWittLift D te n x‖) := (ht.sub_const _).norm
  refine le_of_tendsto h2 ?_
  rw [eventually_atTop]
  refine ⟨n + 1, fun N hN => ?_⟩
  rw [truncatedWittLift_eq, ← Finset.sum_range_add_sum_Ico _ hN, add_sub_cancel_left]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) _)
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact (prime_pow_mul_teichmuller_mem_and_norm_le D te i _).2.trans (pow_le_pow_of_le_one (norm_nonneg _) hw1.le hi.1)

theorem truncatedWittLift_mem (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (n : ℕ) (x : WittVector l O) :
    TruncatedWittLift D te n x ∈ D.A :=
  D.A.sum_mem (fun i _ => (prime_pow_mul_teichmuller_mem_and_norm_le D te i _).1)

theorem eq_zero_of_norm_le_uniformiser_pow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (v : R) (h : ∀ n : ℕ, ‖v‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1)) : v = 0 := by
  have hlim : Tendsto (fun n : ℕ => ‖(ϖ : ℂ_[l])‖ ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) D.uf.1.2.1).comp (tendsto_add_atTop_nat 1)
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (Eventually.of_forall h))

theorem wittLiftFun_add (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (x y : WittVector l O) : WittLiftFun D te (x + y) = WittLiftFun D te x + WittLiftFun D te y := by
  have hU := D.uf.2.2.2
  rw [← sub_eq_zero]
  apply eq_zero_of_norm_le_uniformiser_pow D
  intro n
  have e : WittLiftFun D te (x + y) - (WittLiftFun D te x + WittLiftFun D te y) =
      (WittLiftFun D te (x + y) - TruncatedWittLift D te n (x + y)) + (-(WittLiftFun D te x - TruncatedWittLift D te n x)) +
      (-(WittLiftFun D te y - TruncatedWittLift D te n y)) +
      (-(TruncatedWittLift D te n x + TruncatedWittLift D te n y - TruncatedWittLift D te n (x + y))) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact norm_wittLiftFun_sub_truncatedWittLift_le D te n _
      · rw [norm_neg]; exact norm_wittLiftFun_sub_truncatedWittLift_le D te n _
    · rw [norm_neg]; exact norm_wittLiftFun_sub_truncatedWittLift_le D te n _
  · rw [norm_neg]; exact norm_truncatedWittLift_add_sub_le D te θ hB n x y
end P3O4
end PadicSections.G.LocalCurveModels
