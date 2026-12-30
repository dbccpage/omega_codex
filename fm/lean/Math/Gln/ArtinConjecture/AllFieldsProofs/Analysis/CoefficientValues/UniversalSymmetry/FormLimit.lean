import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.CoefficientBound
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.OrthogonalBasis
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.HahnBanach
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]

theorem carry_lim (P : Par N) {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] (j : R →+* A) {M : ℝ} (hM : ∀ z, ‖j z‖ ≤ M)
    (ok : ∀ a : NormalClosureIntegers K, j (algebraMap (NormalClosureIntegers K)[X] R (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p))
    (φ : GL (Fin N) K → R) (hφ : P.IsCoef φ) (T : ℕ → Finset (GL (Fin N) K × (NormalClosureIntegers K)[X]))
    (c : ℕ → GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p])
    (v : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ b, IsForm K b → ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
      ‖∑ t ∈ T n, b (c n t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε) :
    Tendsto (fun n => ∑ t ∈ T n, c n t • j (algebraMap (NormalClosureIntegers K)[X] R t.2 * φ t.1)) atTop (𝓝 0) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
  have pc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => eventually_atTop.2 ?_
  have hC : 0 < (p : ℝ) * (p * M) + 1 := by positivity
  obtain ⟨n₀, hn₀⟩ := v (ε / ((p : ℝ) * (p * M) + 1)) (div_pos hε hC)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨r, e, a, ha, he, hc, ho⟩ := orth (K := K) (T n) (c n)
  have hform (i : Fin r) : ∃ b, IsForm K b ∧ ∀ j, b (e j) = if j = i then (p : ℂ_[p]) else 0 := by
    refine hahnBanach_extension e _ (fun j => ?_) fun d hd => ?_
    · split_ifs
      · exact natCast_mem _ p
      · exact zero_mem _
    · calc ‖∑ j, d j * if j = i then (p : ℂ_[p]) else 0‖ = ‖d i‖ * (p : ℝ)⁻¹ := by simp [np]
        _ ≤ ‖d i‖ * ‖e i‖ := mul_le_mul_of_nonneg_left (he i).1 (norm_nonneg _)
        _ ≤ _ := ho d hd i
  choose b hb hbe using hform
  have hbc (i : Fin r) (t) (ht : t ∈ T n) : b i (c n t) = (p : ℂ_[p]) * a t i := by
    obtain ⟨-, badd, bsmul, -⟩ := hb i
    let g : ℂ_[p] →+ ℂ_[p] := AddMonoidHom.mk' (b i) badd
    have : g (c n t) = ∑ j, g (a t j * e j) := by rw [hc t ht, map_sum]
    rw [AddMonoidHom.mk'_apply] at this
    simp only [bsmul _ (ha t _), hbe] at this
    simpa [mul_comm] using this
  have split : ∑ t ∈ T n, c n t • j (algebraMap (NormalClosureIntegers K)[X] R t.2 * φ t.1) =
      ∑ i, (e i / (p : ℂ_[p])) • ∑ t ∈ T n, b i (c n t) • j (algebraMap (NormalClosureIntegers K)[X] R t.2 * φ t.1) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_smul, hc t ht]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc t ht, hbc i t ht]
    field_simp
  rw [split]
  refine lt_of_le_of_lt (b := (p : ℝ) * (p * M * (ε / ((p : ℝ) * (p * M) + 1)))) ?_ ?_
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_smul]
    refine mul_le_mul ?_ (coef_bound P j hM ok φ hφ (T n) (fun t => b i (c n t)) (fun t => (hb i).1 _) (div_pos hε hC)
      (hn₀ n hn (b i) (hb i))) (norm_nonneg _) hp.le
    rw [norm_div, np, div_inv_eq_mul]
    exact mul_le_of_le_one_left hp.le (he i).2
  · rw [← mul_assoc, mul_div, div_lt_iff₀ hC]
    nlinarith

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
