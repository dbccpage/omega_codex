import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {F : Model 𝔈 K}

omit [Fact (7 ≤ p)] in
theorem norm_prime_pow_padicComplex (e : ℕ) : ‖(p : ℂ_[p]) ^ e‖ = (p : ℝ)⁻¹ ^ e := by
  rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem holder_under {h a : ℕ} {Ω : GL (Fin N) K × GL (Fin N) K → C.Rec.padicComplexIntegers₄ p} (H : IsHolder F h a Ω) :
    Under (HolderFunctions F h a) 1 (fun x => (Ω x : ℂ_[p])) := by
  intro d r hr hd
  let j : NormalClosureIntegers K →+* C.Rec.padicComplexIntegers₄ p := (algebraMap (NormalClosureIntegers K) ℂ_[p]).codRestrict (C.Rec.padicComplexIntegers₄ p) fun a => a.2.2
  let _ : Algebra (Z2 p) (C.Rec.padicComplexIntegers₄ p) := (j.comp (algebraMap (Z2 p) (NormalClosureIntegers K))).toAlgebra
  rw [one_mul, Finsupp.linearCombination_apply, Finsupp.sum]
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ d.support, ‖d x‖ ≤ M :=
    ⟨∑ x ∈ d.support, ‖d x‖, Finset.sum_nonneg fun x _ => norm_nonneg _,
      fun x hx => Finset.single_le_sum (f := fun x => ‖d x‖) (fun y _ => norm_nonneg _) hx⟩
  have key : ∀ e : ℕ, ‖∑ x ∈ d.support, d x • (Ω x : ℂ_[p])‖ ≤ max r (M * (p : ℝ)⁻¹ ^ e) := by
    intro e
    obtain ⟨n, g, z, hg, hz⟩ := IsHolder.expand (R := C.Rec.padicComplexIntegers₄ p) H e
    let G : Fin n → GL (Fin N) K × GL (Fin N) K → ℂ_[p] :=
      fun i => algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ (algebraMap (Z2 p) (NormalClosureIntegers K) ∘ g i)
    have hG : ∀ i, ‖∑ x ∈ d.support, d x • G i x‖ ≤ r := fun i => by
      have := hd (G i) ⟨_, Overconvergence.hol_map (hg i) (algebraMap (Z2 p) (NormalClosureIntegers K)), rfl⟩
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
    have split : ∑ x ∈ d.support, d x • (Ω x : ℂ_[p]) =
        (∑ x ∈ d.support, d x • ((Ω x : ℂ_[p]) - ∑ i, G i x * (z i : ℂ_[p]))) +
          ∑ i, (∑ x ∈ d.support, d x • G i x) * (z i : ℂ_[p]) := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (t := Finset.univ), sub_add_cancel]
    rw [split]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_of_le_right ?_) (le_max_of_le_left ?_))
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
      rw [norm_smul]
      refine mul_le_mul (hM x hx) ?_ (norm_nonneg _) hM0
      obtain ⟨c, hc⟩ := hz x
      have := congrArg Subtype.val hc
      simp [Algebra.smul_def] at this
      refine le_of_eq_of_le (congrArg norm (show _ = ((p : ℂ_[p]) ^ e * (c : ℂ_[p])) from this)) ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (by positivity) c.2).trans (le_of_eq ?_)
      exact norm_prime_pow_padicComplex (p := p) e
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (z i).2).trans (hG i)
  have hq : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lim : Tendsto (fun e : ℕ => max r (M * (p : ℝ)⁻¹ ^ e)) atTop (𝓝 r) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul M
    rw [mul_zero] at h0
    simpa [max_eq_left hr] using (tendsto_const_nhds (x := r)).max h0
  exact ge_of_tendsto' lim key

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
