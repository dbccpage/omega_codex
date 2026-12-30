import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.EulerFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleCountPartialLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.SelbergMembership_one

variable {k : Type} [Field k] [NumberField k]

theorem eul_ne' (v : Pl k) (hq : 2 ≤ q v) (β : Multiset ℂ) (h : ∀ z ∈ β, ht v z < 1 / 2) (s : ℂ) (hs : 1 / 2 ≤ s.re) : eulerFactorPolynomial β (qs v s) ≠ 0 := by
  refine Multiset.prod_ne_zero fun hm => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
  have h2 : ‖z * qs v s‖ = 1 := by rw [← sub_eq_zero.1 e, norm_one]
  have hl := Real.log_pos (by linarith : 1 < q v)
  have h1 := h z hz
  unfold ht at h1
  rw [div_lt_iff₀ hl] at h1
  have z0 : ‖z‖ ≠ 0 := by
    intro h0
    rw [norm_mul, h0] at h2; simp at h2
  have h3 := congrArg Real.log h2
  unfold qs at h3
  rw [norm_mul, LevelFunctionalEquation₃.nrm _ hq, Real.log_mul z0 (Real.exp_ne_zero _), Real.log_exp, Real.log_one] at h3
  nlinarith

theorem pole (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (a : Sys k) (u : ℝ) (h : DirichletMeans.Pole S a one u 1) : ∀ v ∉ S, a v = {qs v (((-u : ℝ) : ℂ) * I)} := by
  intro v hv
  have h := h.1 rfl v hv
  have hc := congrArg Multiset.card h
  simp only [SatakeSystemBackground.one, Multiset.card_singleton, Multiset.card_map] at hc
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc.symm
  rw [hz] at h ⊢
  simp only [SatakeSystemBackground.one, Multiset.map_singleton, Multiset.singleton_inj] at h ⊢
  have h' := congrArg conj h
  rw [map_one, map_mul, Complex.conj_conj, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_conj] at h'
  rw [eq_inv_of_mul_eq_one_left h'.symm, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_neg]
  congr 1
  generalize Real.log (q v) = x
  simp

theorem form (hq1 : NumberFieldPlaces.St_q1) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hfe : FunctionalEquationLevel.StandardFunctionalEquationAnyLevel) (hent : StandardEntire.St_ent) (half : WhittakerRays.St_half) (loc : SelbergMembership.St_loc) [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ))
    (f : Form k) (S : Finset (Pl k)) (a : Sys k) (hPar : Par f S a) (L : (k →+* ℂ) → List CharacterEntry) (hL : IsArchimedeanParameterList μ A f L) (hn : ∀ u : ℝ, ¬ ∀ v ∉ S, a v = {qs v (u * I)}) :
    ∃ H D K : ℂ → ℂ, Differentiable ℂ H ∧ Differentiable ℂ D ∧ Differentiable ℂ K ∧ IsEuler S (fun v => eulerFactorPolynomial (a v)) H ∧ (∀ s : ℂ, s.re ≤ 1 / 2 → D s ≠ 0) ∧
      ∀ s, H s * D s * ∏ i, GaussianGammaProductRight ℝ (L i) s = K s * ∏ i, GaussianGammaProductLeft ℝ (L i) s := by
  have hq := (hq1 k).1
  obtain ⟨H, u, m, dH, hPF⟩ := hent.1 k S a ⟨f, hPar⟩
  have hm : m = 0 := by
    by_contra hm
    have hm1 : m = 1 := by have := hPF.1.1; omega
    subst hm1
    exact hn _ (pole hq S a u hPF.2.1)
  subst hm
  obtain ⟨B, hB⟩ := hfe k μ A hμ
  have hEig : Eigen f := (S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => ⟨a v, hPar v (by simpa using hv)⟩
  choose μ' hμ' using fun v : Pl k => (hlcF k v).2.1
  choose c P Q β C j hG hR hP hβ hray hC hE using fun v => @loc k _ _ _ v (μ' v) (hμ' v) f hEig
  obtain ⟨-, c₁, b, -, hFE⟩ := hB f S a L μ' c P Q H u 0 hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) dH hPF
  set E : ℂ → ℂ := fun s => ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s with hEd
  have dE : Differentiable ℂ E := LevelFunctionalEquation₃.prod_diff S _ fun v => LevelFunctionalEquation₃.differentiable_polynomial_cpow _ (hq v) _
  have E0 : ∀ s : ℂ, 1 / 2 ≤ s.re → E s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun v hv => by
    unfold LevelFunctionalEquation₃.pq; rw [eval_ep_eq_eul]; exact eul_ne' v (hq v) _ (fun z hz => half k v f z (hray v z hz)) s hs
  have hPE : ∀ s, FunctionalEquationLevel.pe S P s * E s = (∏ v ∈ S, C v) * exp (-(((∑ v ∈ S, j v * Real.log (q v) : ℝ) : ℂ) * s)) * FunctionalEquationLevel.pe S Q s * st E s := by
    intro s
    have x : exp (-(((∑ v ∈ S, j v * Real.log (q v) : ℝ) : ℂ) * s)) = ∏ v ∈ S, qs v s ^ j v := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_int_mul]; congr 1; ring
    rw [x]
    simp only [hEd, FunctionalEquationLevel.pe, st, LevelFunctionalEquation₃.pq, eval_ep_eq_eul, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := hE v (qs v s) (by rw [qs_eq_exp_neg_log_mul v (hq v)]; exact Complex.exp_ne_zero _)
    rw [conj_one_div_q_mul_qs v (hq v)] at this
    exact this
  generalize (∑ v ∈ S, j v * Real.log (q v) : ℝ) = α at hPE
  have hC0 : ∏ v ∈ S, C v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hC v
  generalize ∏ v ∈ S, C v = C₀ at hPE hC0
  have dE' := st_diff dE
  have dH' := st_diff dH
  refine ⟨H, fun s => C₀ * exp (-(α * s)) * st E s, fun s => c₁ * exp (b * (1 - s)) * st H s * E s, dH, by fun_prop, by fun_prop, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · have := hPF.1.2.2 s hs
    simpa only [SatakeSystemBackground.one, StandardEntireGluing.tensor_singleton_one₄, pow_zero, div_one] using this
  · have : st E s ≠ 0 := by simpa [st] using E0 (1 - conj s) (by simp; linarith)
    exact mul_ne_zero (mul_ne_zero hC0 (Complex.exp_ne_zero _)) this
  · have Q0 := FunctionalEquationGrowth.prod_eval_cpow_ne_zero hq S Q fun v _ => (hR v).1
    have dQ := FunctionalEquationGrowth.differentiable_prod_eval_cpow hq S Q
    have dL : Differentiable ℂ fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s := LevelFunctionalEquation₃.prod_diff _ _ fun i => (heb ℝ _).1
    have dR : Differentiable ℂ fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s := LevelFunctionalEquation₃.prod_diff _ _ fun i => (heb ℝ _).2.1
    refine entire_mul_right_cancel (f := fun s => H s * (C₀ * exp (-(α * s)) * st E s) * ∏ i, GaussianGammaProductRight ℝ (L i) s) (g := fun s => c₁ * exp (b * (1 - s)) * st H s * E s * ∏ i, GaussianGammaProductLeft ℝ (L i) s)
      (Differentiable.mul (by fun_prop) dR) (Differentiable.mul (by fun_prop) dL) dQ Q0 (fun s => ?_) s
    have h1 := hFE s
    have h2 := hPE s
    have h3 : st H s = conj (H (conj (1 - s))) := by simp [st]
    simp only [pow_zero, mul_one] at h1
    rw [← h3] at h1
    linear_combination E s * h1 - (H s * ∏ i, GaussianGammaProductRight ℝ (L i) s) * h2

end GeneralLinearForms.Proofs₂.PoleCountPartialLFunction
