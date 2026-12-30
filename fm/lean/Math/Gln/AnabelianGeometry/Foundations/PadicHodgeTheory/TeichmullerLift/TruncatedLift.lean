import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.InversePowerMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O2
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem ghostComponent_eq_uniformiser_pow_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (n : ℕ) (z : WittVector l D.A) (hz : ∀ i, D.pr (z.coeff i) = 0) :
    ∃ c ∈ D.A, ((WittVector.ghostComponent n z : D.A) : R) = D.al ϖ ^ (n + 1) * c := by
  have hl : l.Prime := Fact.out
  obtain ⟨u, hu, hlu⟩ := exists_prime_eq_uniformiser_mul D
  have hwA := al_uniformiser_mem D
  have key : ∀ i ∈ Finset.range (n + 1), ∃ c ∈ D.A,
      ((((l : ℕ) : D.A) ^ i * z.coeff i ^ l ^ (n - i) : D.A) : R) = D.al ϖ ^ (n + 1) * c := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨w, hw, hzw⟩ := (D.str.2.1 (z.coeff i)).1 (hz i)
    have h5 : n - i < l ^ (n - i) := Nat.lt_pow_self hl.one_lt
    obtain ⟨m, hm⟩ : ∃ m, i + l ^ (n - i) = (n + 1) + m := ⟨i + l ^ (n - i) - (n + 1), by omega⟩
    refine ⟨D.al ϖ ^ m * u ^ i * w ^ (l ^ (n - i)), ?_, ?_⟩
    · exact D.A.mul_mem (D.A.mul_mem (D.A.pow_mem hwA _) (D.A.pow_mem hu _)) (D.A.pow_mem hw _)
    · push_cast
      rw [hzw, hlu]
      calc (D.al ϖ * u) ^ i * (D.al ϖ * w) ^ l ^ (n - i)
          = D.al ϖ ^ (i + l ^ (n - i)) * (u ^ i * w ^ l ^ (n - i)) := by ring
        _ = D.al ϖ ^ ((n + 1) + m) * (u ^ i * w ^ l ^ (n - i)) := by rw [hm]
        _ = _ := by ring
  choose! c hc hce using key
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]
  refine ⟨∑ i ∈ Finset.range (n + 1), c i, D.A.sum_mem (fun i hi => hc i hi), ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => hce i hi)

def TruncatedWittLift (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (n : ℕ) (x : WittVector l O) : R :=
  ∑ i ∈ Finset.range (n + 1), ((l : ℕ) : R) ^ i * ((te (IntegralFrobeniusInvPow D i (x.coeff i)) : D.A) : R)

theorem truncatedWittLift_gh (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (n : ℕ) (x : WittVector l O) :
    ((WittVector.ghostComponent n (WittVector.mk l (fun i => te (IntegralFrobeniusInvPow D n (x.coeff i)))) : D.A) : R) =
      TruncatedWittLift D te n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, AddSubmonoidClass.coe_finsetSum, TruncatedWittLift]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
  rw [WittVector.coeff_mk, Nat.add_sub_cancel_left, ← map_pow, integralFrobeniusInvPow_add_pow]
  push_cast
  rfl

theorem map_pr_mk_teichmuller (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (n : ℕ)
    (x : WittVector l O) :
    WittVector.map D.pr (WittVector.mk l (fun i => te (IntegralFrobeniusInvPow D n (x.coeff i)))) = WittVector.map (IntegralFrobeniusInvPow D n) x := by
  ext i
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.coeff_mk, (hB.1 _).1]

theorem pr_coeff_eq_zero_of_map_pr_eq_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) {x : WittVector l D.A} (h : WittVector.map D.pr x = 0) (i : ℕ) :
    D.pr (x.coeff i) = 0 := by
  have := congrArg (fun v => v.coeff i) h
  simpa [WittVector.map_coeff] using this
end P3O2
end PadicSections.G.LocalCurveModels
