import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.DenseNonvanishing

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem aeval_eq_eval_ratio_map {x f : Option (Fin g) → (Fin g → ℂ) → ℂ} {o : (Fin g → ℂ) → ℂ}
    (hx : ∀ s z, o z ≠ 0 → x s z = f s z / o z) (P : MvPolynomial (Option (Fin g)) Qb) {z}
    (hz : o z ≠ 0) : MvPolynomial.aeval (fun s => x s z) P =
      MvPolynomial.eval (fun s => f s z / o z) (MvPolynomial.map (algebraMap Qb ℂ) P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  simp only [hx _ z hz]

theorem eval_sum_monomial_map_coeff {x : Option (Fin g) → (Fin g → ℂ) → ℂ} (Q : MvPolynomial (Option (Fin g)) ℂ)
    (φ : Module.Dual Qb ℂ) {z} (ha : ∀ s, x s z ∈ Qb) :
    MvPolynomial.aeval (fun s => x s z)
      (∑ m ∈ Q.support, MvPolynomial.monomial m (φ (Q.coeff m)))
      = ((φ (MvPolynomial.eval (fun s => x s z) Q) : Qb) : ℂ) := by
  classical
  let y : Option (Fin g) → Qb := fun s => ⟨x s z, ha s⟩
  have hy : ∀ s, x s z = (y s : ℂ) := fun s => rfl
  rw [MvPolynomial.eval_eq, map_sum, map_sum, ← IntermediateField.algebraMap_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial]
  have e : (∏ i ∈ m.support, x i z ^ m i) = ((∏ i ∈ m.support, y i ^ m i : Qb) : ℂ) := by
    push_cast; rfl
  have e2 : Q.coeff m * ((∏ i ∈ m.support, y i ^ m i : Qb) : ℂ)
      = (∏ i ∈ m.support, y i ^ m i : Qb) • Q.coeff m := by
    rw [Algebra.smul_def, mul_comm]; rfl
  rw [e, e2, map_smul, smul_eq_mul]
  simp only [Finsupp.prod, IntermediateField.algebraMap_apply, e]
  push_cast
  ring

theorem exists_relation_alg {x f : Option (Fin g) → (Fin g → ℂ) → ℂ} {o : (Fin g → ℂ) → ℂ}
    (hf : ∀ s, AnalyticOnNhd ℂ (f s) Set.univ) (ho : AnalyticOnNhd ℂ o Set.univ) (h0 : o 0 ≠ 0)
    (hx : ∀ s z, o z ≠ 0 → x s z = f s z / o z)
    (hi : ∀ᶠ z in nhds 0, LinearIndependent ℂ fun j => fderiv ℂ (x (some j)) z)
    {S : Set (Fin g → ℂ)} (hS : Dense S) (ha : ∀ z ∈ S, ∀ s, x s z ∈ Qb)
    (dep : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
      ∀ z, o z ≠ 0 → MvPolynomial.eval (fun s => x s z) Q = 0) :
    ∃ (Q : MvPolynomial (Option (Fin g)) Qb) (U : Set (Fin g → ℂ)), IsOpen U ∧ Dense U ∧
      (∀ z, o z ≠ 0 → MvPolynomial.aeval (fun s => x s z) Q = 0) ∧
      ∀ z ∈ U, MvPolynomial.aeval (fun s => x s z) (MvPolynomial.pderiv none Q) ≠ 0 := by
  classical
  have hO : IsOpen {z | o z ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 ho.continuousOn) continuous_const
  have hOd : Dense {z | o z ≠ 0} := (isOpen_dense_ne_zero_of_analytic ho ⟨0, h0⟩).2
  obtain ⟨Q, hQ, hrel⟩ := dep
  obtain ⟨Q₁, hQ₁, hr₁⟩ : ∃ Q₁ : MvPolynomial (Option (Fin g)) Qb, Q₁ ≠ 0 ∧
      ∀ z, o z ≠ 0 → MvPolynomial.aeval (fun s => x s z) Q₁ = 0 := by
    obtain ⟨m₀, hm₀⟩ : ∃ m, Q.coeff m ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact hQ (MvPolynomial.ext _ _ (by simpa using hne))
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Qb ℂ, φ (Q.coeff m₀) ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact hm₀ ((Module.forall_dual_apply_eq_zero_iff Qb _).1 hne)
    refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (φ (Q.coeff m)), fun h => hφ ?_, ?_⟩
    · have := congrArg (fun p : MvPolynomial (Option (Fin g)) Qb => p.coeff m₀) h
      simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm₀] using this
    · have hS' : ∀ z ∈ S, o z ≠ 0 → MvPolynomial.aeval (fun s => x s z)
          (∑ m ∈ Q.support, MvPolynomial.monomial m (φ (Q.coeff m))) = 0 := fun z hz hoz => by
        rw [eval_sum_monomial_map_coeff Q φ (ha z hz), hrel z hoz, map_zero]
        rfl
      intro z hz
      by_contra hne
      rw [aeval_eq_eval_ratio_map hx _ hz] at hne
      obtain ⟨U, hU1, hU2, hU3⟩ := exists_open_dense_eval_ratio_ne_zero hf ho _ fun h => hne (h z hz)
      obtain ⟨w, hwU, hwo⟩ := hU2.inter_open_nonempty _ hO ⟨0, h0⟩
      obtain ⟨v, ⟨hvU, hvo⟩, hvS⟩ := hS.inter_open_nonempty _ (hU1.inter hO) ⟨w, hwo, hwU⟩
      exact hU3 v hvU (by rw [← aeval_eq_eval_ratio_map hx _ hvo]; exact hS' v hvS hvo)
  by_contra hc
  apply hQ₁
  apply MvPolynomial.map_injective (algebraMap Qb ℂ) (algebraMap Qb ℂ).injective
  rw [map_zero]
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1
    (Filter.Eventually.and (hO.mem_nhds h0) hi)
  refine eq_zero_of_pderiv_stable_via_taylor (fun P : MvPolynomial (Option (Fin g)) ℂ =>
      (∃ Q' : MvPolynomial (Option (Fin g)) Qb, P = MvPolynomial.map (algebraMap Qb ℂ) Q') ∧
      ∀ z, o z ≠ 0 → MvPolynomial.eval (fun s => f s z / o z) P = 0) ?_ ?_ _
    ⟨⟨Q₁, rfl⟩, fun z hz => by rw [← aeval_eq_eval_ratio_map hx _ hz]; exact hr₁ z hz⟩
  · rintro c ⟨-, h⟩
    simpa using h 0 h0
  · rintro P ⟨⟨Q', rfl⟩, h⟩ s
    have hn : ∀ z, o z ≠ 0 → MvPolynomial.eval (fun s => f s z / o z)
        (MvPolynomial.pderiv none (MvPolynomial.map (algebraMap Qb ℂ) Q')) = 0 := by
      by_contra hne
      obtain ⟨U, hU1, hU2, hU3⟩ := exists_open_dense_eval_ratio_ne_zero hf ho _ hne
      refine hc ⟨Q', U ∩ {z | o z ≠ 0}, hU1.inter hO, hU2.inter_of_isOpen_left hOd hU1,
        fun z hz => by rw [aeval_eq_eval_ratio_map hx _ hz]; exact h z hz, fun z hz => ?_⟩
      rw [aeval_eq_eval_ratio_map hx _ hz.2, ← MvPolynomial.pderiv_map]
      exact hU3 z hz.1
    rcases s with _ | k
    · exact ⟨⟨_, MvPolynomial.pderiv_map⟩, hn⟩
    refine ⟨⟨_, MvPolynomial.pderiv_map⟩, ?_⟩
    have hvan : ∀ z ∈ V, MvPolynomial.eval (fun s => f s z / o z)
        (MvPolynomial.pderiv (some k) (MvPolynomial.map (algebraMap Qb ℂ) Q')) = 0 := by
      intro z hz
      obtain ⟨hoz, hli⟩ := hV z hz
      have hoz' : o z ≠ 0 := hoz
      have hloc : ∀ᶠ w in nhds z, o w ≠ 0 := hO.mem_nhds hoz'
      have h1 := hasFDerivAt_eval_mvPolynomial (x := fun (s : Option (Fin g)) w => f s w / o w)
        (fun s => ((hf s z trivial).div (ho z trivial) hoz').differentiableAt)
        (MvPolynomial.map (algebraMap Qb ℂ) Q')
      have h2 := h1.unique ((hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq (hloc.mono h))
      have e : ∀ j, fderiv ℂ (fun w => f (some j) w / o w) z = fderiv ℂ (x (some j)) z :=
        fun j => Filter.EventuallyEq.fderiv_eq (show (fun w => f (some j) w / o w) =ᶠ[nhds z] x (some j)
          from hloc.mono fun w hw => (hx (some j) w hw).symm)
      rw [Fintype.sum_option, hn z hoz', zero_smul, zero_add] at h2
      simp only [e] at h2
      exact Fintype.linearIndependent_iff.1 hli _ h2 k
    by_contra hne
    obtain ⟨U, -, hU2, hU3⟩ := exists_open_dense_eval_ratio_ne_zero hf ho _ hne
    obtain ⟨z, hzV, hzU⟩ := hU2.inter_open_nonempty V hVo ⟨0, hV0⟩
    exact hU3 z hzU (hvan z hzV)

theorem exists_indep_ratios {ι : Type} {θ : ι → (Fin g → ℂ) → ℂ}
    (an : ∀ i, AnalyticOnNhd ℂ (θ i) Set.univ) {o : ι} (h0 : θ o 0 ≠ 0)
    (imm : ∀ v (c : ℂ), (∀ i, fderiv ℂ (θ i) 0 v = c * θ i 0) → v = 0) :
    ∃ t : Fin g → ι, ∀ᶠ z in nhds 0,
      LinearIndependent ℂ fun j => fderiv ℂ (fun z => θ (t j) z / θ o z) z := by
  have ho : ∀ᶠ w in nhds (0 : Fin g → ℂ), θ o w ≠ 0 := (an o 0 trivial).continuousAt.eventually_ne h0
  have hr : ∀ i, AnalyticAt ℂ (fun z => θ i z / θ o z) 0 := fun i =>
    (an i 0 trivial).div (an o 0 trivial) h0
  obtain ⟨t, ht⟩ := exists_rows_det_ne_zero₂ (fun i k => pd k (fun z => θ i z / θ o z) 0) fun v hv => by
    refine imm v (fderiv ℂ (θ o) 0 v / θ o 0) fun i => ?_
    have e : θ i =ᶠ[nhds 0] fun w => θ i w / θ o w * θ o w :=
      ho.mono fun w hw => by simp [hw]
    have h := hv i
    rw [← fderiv_eq_partialDeriv_dotProduct] at h
    rw [e.fderiv_eq, fderiv_fun_mul (hr i).differentiableAt (an o 0 trivial).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h, smul_eq_mul]
    field_simp
    ring
  let J : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z =>
    Matrix.of fun j k => pd k (fun z => θ (t j) z / θ o z) z
  have hc : ContinuousAt (fun w => (J w).det) 0 := by
    refine (continuous_id.matrix_det).continuousAt.comp (f := J) ?_
    refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_
    exact (hr (t j)).fderiv.continuousAt.clm_apply continuousAt_const
  refine ⟨t, (hc.eventually_ne ht).mono fun z hz => ?_⟩
  refine Fintype.linearIndependent_iff.2 fun c hcz => ?_
  have : c ᵥ* J z = 0 := by
    funext k
    have := congrArg (fun L => L (Pi.single k 1)) hcz
    simpa [Matrix.vecMul, dotProduct, J, pd] using this
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hz this)

end MumfordTateTateForms
