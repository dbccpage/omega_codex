import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Translation
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.HomogeneousPowerSeries

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem analyticAt_finset_sum_fun {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : Finset ι) {f : ι → E → ℂ} {x : E}
    (h : ∀ i ∈ N, AnalyticAt ℂ (f i) x) : AnalyticAt ℂ (fun z => ∑ i ∈ N, f i z) x := by
  convert Finset.analyticAt_sum N h using 1
  funext z
  simp [Finset.sum_apply]

theorem analyticAt_matrix_det₃ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ} {x : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun ξ => M ξ a b) x) : AnalyticAt ℂ (fun ξ => (M ξ).det) x := by
  simp only [Matrix.det_apply']
  exact analyticAt_finset_sum_fun _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hM _ _)

theorem analyticAt_matrix_adjugate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ} {x : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun ξ => M ξ a b) x) (i j : Fin m) : AnalyticAt ℂ (fun ξ => (M ξ).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine analyticAt_matrix_det₃ fun a b => ?_
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact hM a b

theorem taylorSeries_finset_sum {m : ℕ} {J : Type} (s : Finset J) (H : J → (Fin m → ℂ) → ℂ) (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) :
    tc (fun z => ∑ j ∈ s, H j z) = ∑ j ∈ s, tc (H j) := by
  ext d
  have e := taylorCoeff_sum s (fun _ => 1) H h d
  simp only [one_mul] at e
  rw [e, map_sum]

section
variable {g : ℕ} {J : Mx g ℤ} (hJ : ∀ a a', J a a' = if (a' : ℕ) = a + g then 1 else if (a : ℕ) = a' + g then -1 else 0)
include hJ

theorem J_castAdd_castAdd (r s : Fin g) : J (Fin.castAdd g r) (Fin.castAdd g s) = 0 := by
  rw [hJ]
  simp only [Fin.coe_castAdd]
  have := r.isLt
  have := s.isLt
  rw [if_neg (by omega), if_neg (by omega)]

theorem J_castAdd_natAdd (r s : Fin g) : J (Fin.castAdd g r) (Fin.natAdd g s) = if r = s then 1 else 0 := by
  rw [hJ]
  simp only [Fin.coe_castAdd, Fin.coe_natAdd]
  have := r.isLt
  have := s.isLt
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos (by omega), if_pos rfl]
  · have : (r : ℕ) ≠ s := fun e => hrs (Fin.ext e)
    rw [if_neg (by omega), if_neg (by omega), if_neg hrs]

theorem J_natAdd_castAdd (r s : Fin g) : J (Fin.natAdd g r) (Fin.castAdd g s) = if r = s then -1 else 0 := by
  rw [hJ]
  simp only [Fin.coe_castAdd, Fin.coe_natAdd]
  have := r.isLt
  have := s.isLt
  by_cases hrs : r = s
  · subst hrs
    rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
  · have : (r : ℕ) ≠ s := fun e => hrs (Fin.ext e)
    rw [if_neg (by omega), if_neg (by omega), if_neg hrs]

theorem J_natAdd_natAdd (r s : Fin g) : J (Fin.natAdd g r) (Fin.natAdd g s) = 0 := by
  rw [hJ]
  simp only [Fin.coe_natAdd]
  have := r.isLt
  have := s.isLt
  rw [if_neg (by omega), if_neg (by omega)]

theorem fin_castAdd_ne_natAdd₂ (r s : Fin g) : Fin.castAdd g r ≠ Fin.natAdd g s := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  have := r.isLt
  omega

theorem J_mul_J_eq_neg_one : J * J = -1 := by
  have hcc : ∀ r s : Fin g, Fin.castAdd g r = Fin.castAdd g s ↔ r = s := fun r s =>
    ⟨fun e => Fin.ext (by simpa using congrArg Fin.val e), fun e => e ▸ rfl⟩
  have hnn : ∀ r s : Fin g, Fin.natAdd g r = Fin.natAdd g s ↔ r = s := fun r s =>
    ⟨fun e => Fin.ext (by simpa using congrArg Fin.val e), fun e => e ▸ rfl⟩
  have hnc : ∀ r s : Fin g, Fin.natAdd g r ≠ Fin.castAdd g s := fun r s e => fin_castAdd_ne_natAdd₂ hJ s r e.symm
  have hcn : ∀ r s : Fin g, Fin.castAdd g r ≠ Fin.natAdd g s := fin_castAdd_ne_natAdd₂ hJ
  ext a a'
  rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.neg_apply, Matrix.one_apply]
  induction a using Fin.addCases <;> induction a' using Fin.addCases <;>
    simp only [J_castAdd_castAdd hJ, J_castAdd_natAdd hJ, J_natAdd_castAdd hJ, J_natAdd_natAdd hJ, hcc, hnn, hnc, hcn, ite_mul, one_mul,
      zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ,
      if_true, if_false, zero_add, add_zero, neg_zero] <;>
    split_ifs <;> first | rfl | simp | simp_all
end

theorem legendre_relation_pointwise {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} (h : Φ.Fam l) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T)
    {J : Mx g ℤ} (hJ : ∀ a a', J a a' = if (a' : ℕ) = a + g then 1 else if (a : ℕ) = a' + g then -1 else 0) (a b : Fin (g + g)) :
    (2 * Real.pi * I : ℂ) * ∑ s, (∑ r, Φ.per τ r a * (J r s : ℂ)) * Φ.per τ s b = (Φ.E a b : ℂ) := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  have hc : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hl := Θ.leg (Pi.single a 1) (Pi.single b 1)
  rw [hP, hη, hE] at hl
  simp only [Matrix.mulVec_single_one, dotProduct, Matrix.col_apply] at hl
  have hEf : IntMatrixBilinearForm Φ.E (Pi.single a 1) (Pi.single b 1) = Φ.E a b := by
    simp [IntMatrixBilinearForm, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  rw [hEf] at hl
  have key : ∑ s, Φ.P τ s a * Φ.η τ s b - ∑ s, Φ.η τ s a * Φ.P τ s b = (2 * Real.pi * I : ℂ) * Φ.E a b := by
    rw [← hl]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hPc : ∀ r q, Φ.per τ (Fin.castAdd g r) q = (2 * Real.pi * I : ℂ)⁻¹ * Φ.P τ r q := fun r q => by
    simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    exact congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := fun i => Φ.P τ i) (right := fun i => Φ.η τ i) r) q
  have hNc : ∀ r q, Φ.per τ (Fin.natAdd g r) q = (2 * Real.pi * I : ℂ)⁻¹ * Φ.η τ r q := fun r q => by
    simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    exact congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := fun i => Φ.P τ i) (right := fun i => Φ.η τ i) r) q
  simp only [Fin.sum_univ_add, hPc, hNc, J_castAdd_castAdd hJ, J_castAdd_natAdd hJ, J_natAdd_castAdd hJ, J_natAdd_natAdd hJ, Int.cast_zero,
    Int.cast_ite, Int.cast_one, Int.cast_neg, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
    mul_neg, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show (Φ.E a b : ℂ) = (2 * Real.pi * I : ℂ)⁻¹ * ((2 * Real.pi * I : ℂ) * Φ.E a b) by
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul], ← key, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp
  ring

theorem legendre_local_analyticOnNhd {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} (h : Φ.Fam l) {z : Fin n → ℂ} (hz : z ∈ Φ.T) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => Φ.Ψ i q.2 (Φ.sec z q.1) 0) (ball 0 r ×ˢ Set.univ)) ∧
      ∀ i (k : Fin g), AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => pd k (Φ.Ψ i q.2 (Φ.sec z q.1)) 0) (ball 0 r ×ˢ Set.univ) := by
  obtain ⟨r, C, hr, hC, hsec, hgr⟩ := psi_grow h hz
  have han := analyticOnNhd_theta_jointly h
  have hin : ∀ p : (Fin n → ℂ) × Fl g, p.1 ∈ ball (0 : Fin n → ℂ) r →
      AnalyticAt ℂ (fun q : (Fin n → ℂ) × Fl g =>
        ((Φ.sec z q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) p ∧
      ((Φ.sec z p.1, p.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) ∈
        Φ.T ×ˢ (Set.univ : Set (Fl g × (Fin g → ℂ))) := by
    intro p hp
    have hp' : p.1 ∈ closedBall (0 : Fin n → ℂ) r := ball_subset_closedBall hp
    refine ⟨?_, (hgr p.1 hp').1, trivial⟩
    exact AnalyticAt.prod (AnalyticAt.comp (hsec p.1 hp') analyticAt_fst) (AnalyticAt.prod analyticAt_snd analyticAt_const)
  have hΨ : ∀ i, AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => Φ.Ψ i q.2 (Φ.sec z q.1) 0)
      (ball 0 r ×ˢ Set.univ) := by
    intro i p hp
    obtain ⟨h1, h2⟩ := hin p hp.1
    exact AnalyticAt.comp (f := fun q : (Fin n → ℂ) × Fl g => ((Φ.sec z q.1, q.2, (0 : Fin g → ℂ)) : ((Fin n → ℂ) × Fl g × (Fin g → ℂ)))) (x := p) (han i _ h2) h1
  have hpd : ∀ i (k : Fin g), AnalyticOnNhd ℂ
      (fun q : (Fin n → ℂ) × Fl g => pd k (Φ.Ψ i q.2 (Φ.sec z q.1)) 0) (ball 0 r ×ˢ Set.univ) := by
    intro i k p hp
    obtain ⟨h1, h2⟩ := hin p hp.1
    have hD := AnalyticAt.comp (f := fun q : (Fin n → ℂ) × Fl g => ((Φ.sec z q.1, q.2, (0 : Fin g → ℂ)) : ((Fin n → ℂ) × Fl g × (Fin g → ℂ)))) (x := p) (AnalyticOnNhd.fderiv (han i) _ h2) h1
    have hE := AnalyticAt.comp (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ
      (((0 : Fin n → ℂ), (0 : Fl g), (Pi.single k 1 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) _) hD
    refine AnalyticAt.congr hE ?_
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hp.1] with q hq
    have hG := AnalyticAt.differentiableAt (han i _ (hin q hq).2)
    have hc : HasFDerivAt (fun b : Fin g → ℂ =>
        ((Φ.sec z q.1, q.2, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
        ((0 : (Fin g → ℂ) →L[ℂ] (Fin n → ℂ)).prod
          ((0 : (Fin g → ℂ) →L[ℂ] Fl g).prod (ContinuousLinearMap.id ℂ _))) 0 :=
      HasFDerivAt.prodMk (hasFDerivAt_const _ _) (HasFDerivAt.prodMk (hasFDerivAt_const _ _) (hasFDerivAt_id _))
    have hcomp := HasFDerivAt.fderiv (HasFDerivAt.comp (0 : Fin g → ℂ) (DifferentiableAt.hasFDerivAt hG) hc)
    simp only [pd]
    rw [show Φ.Ψ i q.2 (Φ.sec z q.1) = (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) ∘
      (fun b : Fin g → ℂ => ((Φ.sec z q.1, q.2, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) from rfl, hcomp]
    simp
  exact ⟨r, hr, hΨ, hpd⟩

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} (h : Φ.Fam l) {z : Fin n → ℂ} (hz : z ∈ Φ.T)
include h hz

theorem sec_mem : ∀ᶠ ξ in nhds (0 : Fin n → ℂ), Φ.sec z ξ ∈ Φ.T := by
  have hc := h.chart.2 z hz
  have h0 : Φ.sec z 0 ∈ Φ.T := by rw [hc.2.1]; exact hz
  exact hc.1.continuousAt.preimage_mem_nhds (h.dom.1.mem_nhds h0)

theorem analyticAt_psi_comp_section (i x) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × Fl g => Φ.Ψ i p.2 (Φ.sec z p.1) 0) (0, x) := by
  obtain ⟨r, hr, hΨ, -⟩ := legendre_local_analyticOnNhd h hz
  exact hΨ i (0, x) ⟨mem_ball_self hr, trivial⟩

theorem analyticAt_form_section (A x) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × Fl g => form Φ A p.2 (Φ.sec z p.1)) (0, x) := by
  obtain ⟨r, hr, hΨ, hpd⟩ := legendre_local_analyticOnNhd h hz
  have hA : AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => form Φ A q.2 (Φ.sec z q.1)) (ball 0 r ×ˢ Set.univ) := by
    unfold form
    refine analyticOnNhd_aeval_int_mvPolynomial _ (fun j => ?_) A
    cases j with
    | inl i => exact hΨ i
    | inr k => exact hpd Φ.o k
  exact hA (0, x) ⟨mem_ball_self hr, trivial⟩

theorem analyticAt_generator_comp_section {K Z} (G : Gens Φ K Z) (k) {x} (hx : Φ.Ψ Φ.o x z 0 ≠ 0) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × Fl g => G.fn k p.2 (Φ.sec z p.1)) (0, x) := by
  have hc := h.chart.2 z hz
  have he : (fun p : (Fin n → ℂ) × Fl g => G.fn k p.2 (Φ.sec z p.1)) =
      fun p => form Φ (G.A (some k)) p.2 (Φ.sec z p.1) / form Φ (G.A none) p.2 (Φ.sec z p.1) :=
    funext fun p => G.fn_eq _ _ _
  have hn : form Φ (G.A none) x z = Φ.Ψ Φ.o x z 0 ^ G.e := by
    simp [form, G.hom.2]
  rw [he]
  refine (analyticAt_form_section h hz _ x).div (analyticAt_form_section h hz _ x) ?_
  show form Φ (G.A none) x (Φ.sec z 0) ≠ 0
  rw [hc.2.1, hn]
  exact pow_ne_zero _ hx

theorem analyticAt_and_exists_ne_zero : (∀ x, AnalyticAt ℂ (shp Φ z) x) ∧ (∃ x, shp Φ z x ≠ 0) ∧ ∃ x, Φ.Ψ Φ.o x z 0 ≠ 0 := by
  have han := analyticOnNhd_theta_jointly h
  have hshp : AnalyticOnNhd ℂ (shp Φ z) Set.univ := by
    have hf : ∀ x : Fl g, AnalyticAt ℂ (fun x : Fl g => Φ.Ψ Φ.o x z 0) x := fun x =>
      AnalyticAt.comp (f := fun y : Fl g => ((z, y, (0 : Fin g → ℂ)) : ((Fin n → ℂ) × Fl g × (Fin g → ℂ)))) (x := x)
        (han Φ.o _ (⟨hz, trivial⟩ : ((z, x, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) ∈
          Φ.T ×ˢ (Set.univ : Set (Fl g × (Fin g → ℂ)))))
        (AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_id analyticAt_const))
    refine osgood_analyticOnNhd_of_differentiableOn isOpen_univ fun x _ => ?_
    have := DifferentiableAt.star_star (AnalyticAt.differentiableAt (hf (star x)))
    rw [star_star] at this
    exact DifferentiableAt.differentiableWithinAt this
  obtain ⟨Θ, ho, -, hP, -, hθ⟩ := h.klein z hz
  obtain ⟨w, hw⟩ := Θ.ne
  obtain ⟨xr, hxr⟩ := Θ.onto w
  have h3 : Φ.Ψ Φ.o (rc xr) z 0 ≠ 0 := by
    rw [Raw.Ψ, add_zero]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [← hP, hxr]
    rw [hθ, ho] at hw
    simpa only [add_zero] using hw
  refine ⟨fun x => hshp x trivial, ⟨star (rc xr), ?_⟩, ⟨rc xr, h3⟩⟩
  simp only [shp, star_star]
  exact star_ne_zero.2 h3

theorem analyticAt_periodMatrix_and_inv (i j) : AnalyticAt ℂ (fun ξ => Φ.per (Φ.sec z ξ) i j) 0 ∧ AnalyticAt ℂ (fun ξ => ((2 * Real.pi * I : ℂ) • Φ.per (Φ.sec z ξ))⁻¹ i j) 0 := by
  have hc := h.chart.2 z hz
  have h0 : Φ.sec z 0 ∈ Φ.T := by rw [hc.2.1]; exact hz
  have hf : ∀ a b, AnalyticAt ℂ (fun ξ => Φ.per (Φ.sec z ξ) a b) 0 := fun a b =>
    (h.an.2.1 a b (Φ.sec z 0) h0).comp hc.1
  have hM : ∀ a b, AnalyticAt ℂ (fun ξ => ((2 * Real.pi * I : ℂ) • Φ.per (Φ.sec z ξ)) a b) 0 := fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.mul (hf a b)
  refine ⟨hf i j, ?_⟩
  have hd : ((2 * Real.pi * I : ℂ) • Φ.per (Φ.sec z 0)).det ≠ 0 := (isUnit_det_smul_periodMatrix h h0).ne_zero
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((analyticAt_matrix_det₃ hM).inv hd).mul (analyticAt_matrix_adjugate hM i j)

theorem leg (J : Mx g ℤ) (hJ : ∀ a a', J a a' = if (a' : ℕ) = a + g then 1 else if (a : ℕ) = a' + g then -1 else 0) (P : Mx g (MvPowerSeries (Fin n) ℂ))
    (hP : ∀ i j, P i j = tc fun ξ => Φ.per (Φ.sec z ξ) i j) : (2 * Real.pi * I : ℂ) • (Pᵀ * J.map (↑) * P) = Φ.E.map (↑) ∧
      (2 * Real.pi * I : ℂ) • (P * Φ.E⁻¹.map (↑) * Pᵀ) = -J.map (↑) := by
  have hf : ∀ a b, AnalyticAt ℂ (fun ξ => Φ.per (Φ.sec z ξ) a b) 0 := fun a b => (analyticAt_periodMatrix_and_inv h hz a b).1
  have hfun : ∀ a b, ((2 * Real.pi * I : ℂ) • (Pᵀ * J.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * P)) a b = tc (fun ξ => (2 * Real.pi * I : ℂ) *
      ∑ s, (∑ r, Φ.per (Φ.sec z ξ) r a * (J r s : ℂ)) * Φ.per (Φ.sec z ξ) s b) := by
    intro a b
    have hG : ∀ s, AnalyticAt ℂ (fun ξ => ∑ r, Φ.per (Φ.sec z ξ) r a * (J r s : ℂ)) 0 := fun s =>
      analyticAt_finset_sum_fun _ fun r _ => (hf r a).mul analyticAt_const
    have hF : AnalyticAt ℂ (fun ξ => ∑ s, (∑ r, Φ.per (Φ.sec z ξ) r a * (J r s : ℂ)) * Φ.per (Φ.sec z ξ) s b) 0 :=
      analyticAt_finset_sum_fun _ fun s _ => (hG s).mul (hf s b)
    rw [taylorSeries_mul₄ analyticAt_const hF, taylorSeries_const₂, taylorSeries_finset_sum _ (fun s ξ => (∑ r, Φ.per (Φ.sec z ξ) r a * (J r s : ℂ)) * Φ.per (Φ.sec z ξ) s b)
      fun s _ => (hG s).mul (hf s b)]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hP]
    rw [MvPowerSeries.smul_eq_C_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [taylorSeries_mul₄ (hG s) (hf s b), taylorSeries_finset_sum _ (fun r ξ => Φ.per (Φ.sec z ξ) r a * (J r s : ℂ))
      fun r _ => (hf r a).mul analyticAt_const]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [taylorSeries_mul₄ (hf r a) analyticAt_const, taylorSeries_const₂]
    simp [map_intCast]
  have h1 : (2 * Real.pi * I : ℂ) • (Pᵀ * J.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * P) = Φ.E.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) := by
    ext a b
    have hev : (fun ξ => (2 * Real.pi * I : ℂ) * ∑ s, (∑ r, Φ.per (Φ.sec z ξ) r a * (J r s : ℂ)) * Φ.per (Φ.sec z ξ) s b)
        =ᶠ[nhds 0] fun _ => (Φ.E a b : ℂ) := by
      filter_upwards [sec_mem h hz] with ξ hξ
      exact legendre_relation_pointwise h hξ hJ a b
    rw [hfun a b, taylorSeries_congr₂ hev, taylorSeries_const₂, Matrix.map_apply, map_intCast]
  refine ⟨h1, ?_⟩
  obtain ⟨Θ, -, hE, -, -, -⟩ := h.klein z hz
  have hU : IsUnit Φ.E := hE ▸ Θ.unit
  have hinv : Φ.E⁻¹ * Φ.E = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have hEi : Φ.E⁻¹.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * Φ.E.map Int.cast = 1 := by
    have e := (Matrix.map_mul (L := Φ.E⁻¹) (M := Φ.E) (f := Int.castRingHom (MvPowerSeries (Fin n) ℂ))).symm
    rw [hinv] at e
    simp only [Int.coe_castRingHom] at e
    rw [e]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hJJ : J.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * J.map Int.cast = -1 := by
    have e := (Matrix.map_mul (L := J) (M := J) (f := Int.castRingHom (MvPowerSeries (Fin n) ℂ))).symm
    rw [J_mul_J_eq_neg_one hJ] at e
    simp only [Int.coe_castRingHom] at e
    rw [e]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hX : ((2 * Real.pi * I : ℂ) • (Φ.E⁻¹.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * Pᵀ * J.map Int.cast)) * P = 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ, ← Matrix.mul_smul, h1, hEi]
  have hPX := _root_.mul_eq_one_comm.1 hX
  have e2 : (2 * Real.pi * I : ℂ) • (P * Φ.E⁻¹.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * Pᵀ) =
      (P * ((2 * Real.pi * I : ℂ) • (Φ.E⁻¹.map (Int.cast : ℤ → MvPowerSeries (Fin n) ℂ) * Pᵀ * J.map Int.cast))) * -J.map Int.cast := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_assoc, hJJ, neg_neg, Matrix.mul_one, smul_neg]
  rw [e2, hPX, Matrix.one_mul]

end MumfordTateTateForms.LU
