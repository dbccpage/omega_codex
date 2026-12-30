import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Reduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PoleOfParameter
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.CyclotomicKernel
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_prime_padicComplex_eq_inv₂ {l : ℕ} [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]) l, norm_algebraMap', Padic.norm_p]

theorem norm_eq_one_of_norm_sub_one_lt_one₈ {l : ℕ} [Fact l.Prime] {x : ℂ_[l]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have : x = 1 + (x - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp; linarith)]
  simp; linarith

theorem independentOverTateAlgebra_of (hM1 : M1) : IndependentOverTateAlgebra := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X N e he hind g hg h0
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have h1K : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hz := norm_ex_t_le_one X
  have hIt := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  have heV : ∀ s i, e s ∈ M.V i := fun s i => (((hIt (e s)).1 (he s)).1 i)
  have hEn : ∀ s, ‖X.ex (e s)‖ ≤ 1 := fun s => norm_ex_le_one_of_mem X (heV s)
  have hdisc : ∀ i, ∃ j, (X.w j).1 = i := fun i => by
    obtain ⟨W, hW⟩ := PoleOfReducedParameter.pole_of_parameter (M := M) i
    obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 ⟨i, W⟩).1 hW
    exact ⟨j, by rw [hj]⟩
  by_contra hne
  obtain ⟨s1, n1, hne1⟩ : ∃ s n, g s n ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext fun s => funext fun n => h s n)
  have hev : ∀ᶠ n in atTop, ∀ s, ‖g s n‖ < ‖g s1 n1‖ := eventually_all.2 fun s =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (hg s)).eventually (gt_mem_nhds (norm_pos_iff.2 hne1))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  have hn1 : n1 < N0 := by
    by_contra h; push Not at h; exact lt_irrefl _ (hN0 n1 h s1)
  have hmem1 : (s1, n1) ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.range N0 := by simp [hn1]
  obtain ⟨⟨s0, n0⟩, -, hmax⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin N)) ×ˢ Finset.range N0)
    (fun p => ‖g p.1 p.2‖) ⟨_, hmem1⟩
  have hall : ∀ s n, ‖g s n‖ ≤ ‖g s0 n0‖ := fun s n => by
    by_cases hn : n < N0
    · exact hmax (s, n) (by simp [hn])
    · exact ((hN0 n (not_lt.1 hn) s).le).trans (hmax (s1, n1) hmem1)
  have hg0 : g s0 n0 ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hne1).trans_le (hall s1 n1))
  set cc := (g s0 n0)⁻¹ with hcc
  set g' : Fin N → ℕ → ℂ_[l] := fun s n => cc * g s n with hg'
  have hg'b : ∀ s n, ‖g' s n‖ ≤ 1 := fun s n => by
    rw [hg', norm_mul, hcc, norm_inv]
    exact inv_mul_le_one_of_le₀ (hall s n) (norm_nonneg _)
  have hg'0 : g' s0 n0 = 1 := inv_mul_cancel₀ hg0
  have hg't : ∀ s, Tendsto (g' s) atTop (nhds 0) := fun s => by
    have := (hg s).const_mul cc; rwa [mul_zero] at this
  have hsum' : ∑ s, TateSeriesEval C.toLr (X.ex M.t) (g' s) * X.ex (e s) = 0 := by
    have : ∀ s, TateSeriesEval C.toLr (X.ex M.t) (g' s) = C.c cc * ∑' n, C.c (g s n) * X.ex M.t ^ n :=
      fun s => tateSeriesEval_const_mul C.toLr h1K hz (hg s) cc
    simp_rw [this, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  set ε : ℝ := (l : ℝ)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ hl1
  have hev2 : ∀ᶠ n in atTop, ∀ s, ‖g' s n‖ ≤ ε := eventually_all.2 fun s =>
    ((tendsto_zero_iff_norm_tendsto_zero.1 (hg't s)).eventually (ge_mem_nhds hε0))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev2
  have hn0 : n0 < N1 := by
    by_contra h; push Not at h
    have := hN1 n0 h s0; rw [hg'0, norm_one] at this; linarith
  have happ : ∀ s n, ∃ a : Ω, ‖b.j a - g' s n‖ < ε := fun s n => by
    obtain ⟨x₀, hx₀, hxx⟩ := T2a_dense (l := l) (g' s n) hε0
    obtain ⟨a, ha⟩ := (b.ok.2.2.2 x₀).2 hx₀
    exact ⟨a, by rw [ha, norm_sub_rev]; exact hxx⟩
  choose a ha using happ
  have haO : ∀ s n, a s n ∈ b.O := fun s n => (b.ok.2.2.1 _).2 (by
    have : b.j (a s n) = (b.j (a s n) - g' s n) + g' s n := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith [ha s n]) (hg'b s n)))
  set P : Fin N → Polynomial b.O := fun s => ∑ n ∈ Finset.range N1, Polynomial.monomial n ⟨a s n, haO s n⟩ with hP
  have hPc : ∀ s n, (P s).coeff n = if n < N1 then ⟨a s n, haO s n⟩ else 0 := fun s n => by
    rw [hP, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp
  set jO := IntegralConstantEmbedding b with hjO
  have hPj : ∀ s n, ((P s).map jO).coeff n = if n < N1 then b.j (a s n) else 0 := fun s n => by
    rw [Polynomial.coeff_map, hPc]; split_ifs <;> simp [hjO, IntegralConstantEmbedding]
  have hPt : ∀ s, Tendsto (fun n => ((P s).map jO).coeff n) atTop (nhds 0) := fun s => by
    have := tendsto_coeff_coe_polynomial_zero ((P s).map jO); simpa [Polynomial.coeff_coe] using this
  set A : F := ∑ s, (P s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s with hA
  have hexA : X.ex A = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => ((P s).map jO).coeff n - g' s n) * X.ex (e s) := by
    have h1 : X.ex A = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => ((P s).map jO).coeff n) * X.ex (e s) := by
      rw [hA, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, ex_eval_polynomial, tateSeriesEval_coeff_polynomial]
    rw [h1, ← sub_zero (∑ s, _ * _), ← hsum', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sub_mul, ← tateSeriesEval_sub C.toLr h1K hz (hPt s) (hg't s)]
    rfl
  have hbd : ∀ s n, ‖((P s).map jO).coeff n - g' s n‖ ≤ ε := fun s n => by
    rw [hPj]
    split_ifs with hn
    · exact (ha s n).le
    · rw [zero_sub, norm_neg]; exact hN1 n (not_lt.1 hn) s
  have hnA : ‖X.ex A‖ ≤ ε := by
    rw [hexA]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0.le fun s _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have := norm_tateSeriesEval_le C.toLr h1K hz hε0.le (hbd s)
    nlinarith [hEn s, norm_nonneg (X.ex (e s)), norm_nonneg (TateSeriesEval C.toLr (X.ex M.t)
      (fun n => ((P s).map jO).coeff n - g' s n))]
  have hjl : b.j (l : Ω) = (l : ℂ_[l]) := map_natCast _ _
  have hl0 : (l : Ω) ≠ 0 := fun h => by
    have h3 := norm_prime_padicComplex_eq_inv₂ (l := l)
    rw [← hjl, h, map_zero, norm_zero] at h3
    have h4 : (0 : ℝ) < (l : ℝ)⁻¹ := by positivity
    linarith
  have hlO : (l : Ω) ∈ b.O := (b.ok.2.2.1 _).2 (by rw [hjl, norm_prime_padicComplex_eq_inv₂]; exact hε1.le)
  have hred : ∀ i, M.red i A = 0 := by
    intro i
    obtain ⟨j0, hj0⟩ := hdisc i
    set cA : F := algebraMap Ω F ((l : Ω)⁻¹) * A with hcA
    have hncA : ‖X.ex cA‖ ≤ 1 := by
      have hjc : b.j ((l : Ω)⁻¹) = ((l : ℂ_[l]))⁻¹ := by rw [map_inv₀, hjl]
      rw [hcA, map_mul, ex_algebraMap₂, hjc]
      refine (norm_mul_le _ _).trans ?_
      have h2 := norm_laurent_const_le₃ C.toLr (((l : ℂ_[l]))⁻¹)
      rw [norm_inv, norm_prime_padicComplex_eq_inv₂, inv_inv] at h2
      calc ‖C.c ((l : ℂ_[l]))⁻¹‖ * ‖X.ex A‖ ≤ l * ε :=
            mul_le_mul h2 hnA (norm_nonneg _) (by positivity)
        _ = 1 := by rw [hε]; field_simp
    have hcAV : cA ∈ M.V i := by
      have := ((X.xp.2.2 cA).2.2.2 j0).1.2 fun n => (norm_co_le_norm₂ C.toLr _ _ _).trans hncA
      rwa [hj0] at this
    have hAeq : A = algebraMap Ω F (l : Ω) * cA := by
      rw [hcA, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]
    have hlV : algebraMap Ω F (l : Ω) ∈ M.V i := LtL_D1_PtA.const_mem.2 hlO
    rw [hAeq, gaussModel_red_mul M i hlV hcAV, LtL_D1_PtA.red_const hlO]
    have hr : b.r ⟨(l : Ω), hlO⟩ = 0 := LtL_D1_PtA.r_zero (by rw [hjl, norm_prime_padicComplex_eq_inv₂]; exact hε1)
    rw [hr, map_zero, zero_mul]
  have hexp : ∀ i, ∑ s, Polynomial.aeval (M.red i M.t) ((P s).map b.r) * M.red i (e s) = 0 := by
    intro i
    have hterm : ∀ s ∈ Finset.univ, (P s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s ∈ M.V i := fun s _ =>
      mul_mem (eval_mem_gaussValuation_and_red_eq_aeval M (parameter_and_inv_mem_gaussValuation M i).1 (P s)).1 (heV s i)
    rw [← hred i, hA, (sum_mem_gaussValuation_and_red_sum M i _ _ hterm).2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [gaussModel_red_mul M i (eval_mem_gaussValuation_and_red_eq_aeval M (parameter_and_inv_mem_gaussValuation M i).1 (P s)).1 (heV s i),
      (eval_mem_gaussValuation_and_red_eq_aeval M (parameter_and_inv_mem_gaussValuation M i).1 (P s)).2]
  have hP0 := hind _ hexp
  have hc0 : b.r ⟨a s0 n0, haO s0 n0⟩ = 0 := by
    have := congrArg (fun q => Polynomial.coeff q n0) (congrFun hP0 s0)
    simp only [Polynomial.coeff_map, hPc, if_pos hn0, Pi.zero_apply, Polynomial.coeff_zero] at this
    exact this
  have hlt := norm_integralConstantEmbedding_lt_one b hc0
  have hone : ‖b.j (a s0 n0) - 1‖ < 1 := by
    have := ha s0 n0; rw [hg'0] at this; linarith
  have h5 := norm_eq_one_of_norm_sub_one_lt_one₈ hone
  have hlt' : ‖b.j (a s0 n0)‖ < 1 := hlt
  rw [h5] at hlt'
  exact lt_irrefl _ hlt'
end PadicSections.G.LocalCurveModels
