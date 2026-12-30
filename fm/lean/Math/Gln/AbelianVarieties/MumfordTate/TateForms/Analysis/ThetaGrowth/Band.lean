import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuadraticGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.FourierWithParameters

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}

theorem analyticOnNhd_aeval_int_mvPolynomial {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    (v : E → σ → ℂ) (hv : ∀ j, AnalyticOnNhd ℂ (fun w => v w j) s) (A : MvPolynomial σ ℤ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.aeval (v w) A) s := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (a : ℂ)) s)
  | add p q hp hq =>
    intro x hx
    simp only [map_add]
    exact (hp x hx).add (hq x hx)
  | mul_X p j hp =>
    intro x hx
    simp only [map_mul, MvPolynomial.aeval_X]
    exact (hp x hx).mul (hv j x hx)

theorem exists_norm_aeval_le_mul_pow {σ : Type} (A : MvPolynomial σ ℤ) : ∃ S D : ℕ, ∀ (v : σ → ℂ) (B : ℝ), 1 ≤ B →
    (∀ j, ‖v j‖ ≤ B) → ‖MvPolynomial.aeval v A‖ ≤ S * B ^ D := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs, 0, fun v B _ _ => ?_⟩
    simp [Nat.cast_natAbs]
  | add p q hp hq =>
    obtain ⟨S₁, D₁, h₁⟩ := hp
    obtain ⟨S₂, D₂, h₂⟩ := hq
    refine ⟨S₁ + S₂, D₁ + D₂, fun v B hB hv => ?_⟩
    rw [map_add]
    have e1 : B ^ D₁ ≤ B ^ (D₁ + D₂) := pow_le_pow_right₀ hB (by omega)
    have e2 : B ^ D₂ ≤ B ^ (D₁ + D₂) := pow_le_pow_right₀ hB (by omega)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ S₁ * B ^ D₁ + S₂ * B ^ D₂ := add_le_add (h₁ v B hB hv) (h₂ v B hB hv)
      _ ≤ S₁ * B ^ (D₁ + D₂) + S₂ * B ^ (D₁ + D₂) := by gcongr
      _ = _ := by push_cast; ring
  | mul_X p j hp =>
    obtain ⟨S, D, h⟩ := hp
    refine ⟨S, D + 1, fun v B hB hv => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, norm_mul, pow_succ]
    calc _ ≤ S * B ^ D * B := mul_le_mul (h v B hB hv) (hv j) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem norm_star_pi_complex {m : ℕ} (x : Fin m → ℂ) : ‖star x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    rw [Pi.star_apply, norm_star]; exact norm_le_pi_norm x i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := norm_le_pi_norm (star x) i
    rwa [Pi.star_apply, norm_star] at this

theorem thetaGrowth_band_holds : BandProperty := by
  intro K₀ n g l _ Φ K h _ _ _ Z G z hz
  obtain ⟨r, C, hr, hC, hsec, hgr⟩ := psi_grow h hz
  have hsec0 : Φ.sec z 0 = z := (h.chart.2 z hz).2.1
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
  have hshp : AnalyticOnNhd ℂ (shp Φ z) Set.univ := by
    have hf : ∀ x : Fl g, AnalyticAt ℂ (fun x : Fl g => Φ.Ψ Φ.o x z 0) x := fun x =>
      AnalyticAt.comp (f := fun y : Fl g => ((z, y, (0 : Fin g → ℂ)) : ((Fin n → ℂ) × Fl g × (Fin g → ℂ)))) (x := x) (han Φ.o _ (⟨hz, trivial⟩ : ((z, x, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) ∈
        Φ.T ×ˢ (Set.univ : Set (Fl g × (Fin g → ℂ)))))
        (AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_id analyticAt_const))
    refine osgood_analyticOnNhd_of_differentiableOn isOpen_univ fun x _ => ?_
    have := DifferentiableAt.star_star (AnalyticAt.differentiableAt (hf (star x)))
    rw [star_star] at this
    exact DifferentiableAt.differentiableWithinAt this
  have hform : ∀ k, AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => form Φ (G.A k) q.2 (Φ.sec z q.1))
      (ball 0 r ×ˢ Set.univ) := by
    intro k
    unfold form
    refine analyticOnNhd_aeval_int_mvPolynomial _ (fun j => ?_) (G.A k)
    cases j with
    | inl i => exact hΨ i
    | inr k => exact hpd Φ.o k
  have hF : ∀ a : Option (Fin G.κ) →₀ ℕ, AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g =>
      ∏ k, (form Φ (G.A k) q.2 (Φ.sec z q.1) * shp Φ z q.2 ^ G.e) ^ a k) (ball 0 r ×ˢ Set.univ) := by
    intro a p hp
    exact Finset.analyticAt_fun_prod _ fun k _ =>
      AnalyticAt.pow (AnalyticAt.mul (hform k p hp) (AnalyticAt.pow (AnalyticAt.comp (hshp p.2 trivial) analyticAt_snd) _)) _
  have hper : ∀ a : Option (Fin G.κ) →₀ ℕ, ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ (m : Fin (g + g) → ℤ) (x : Fl g),
      (∏ k, (form Φ (G.A k) (x + zc m) (Φ.sec z ξ) * shp Φ z (x + zc m) ^ G.e) ^ a k) =
        ∏ k, (form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k := by
    intro a ξ hξ m
    have hτ : Φ.sec z ξ ∈ Φ.T := (hgr ξ (ball_subset_closedBall hξ)).1
    obtain ⟨ε, hε8, -, hεper⟩ := theta_quasiperiodic_eighth_root_of_unity h Φ.o m
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε8
    have hεn : ε * star ε = 1 := by
      have h8 : ‖ε‖ ^ 8 = 1 := by rw [← norm_pow, hε8, norm_one]
      have h1 : ‖ε‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h8
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
    have hprod : ∀ x : Fl g, Φ.Ψ Φ.o (x + zc m) (Φ.sec z ξ) 0 * shp Φ z (x + zc m) =
        Φ.Ψ Φ.o x (Φ.sec z ξ) 0 * shp Φ z x := by
      intro x
      have hs : star (x + zc m) = star x + zc m := by
        rw [star_add]; congr 1; funext i; simp [zc]
      have hE : star (IntMatrixBilinearForm Φ.E (star x) (zc m)) = IntMatrixBilinearForm Φ.E x (zc m) := by
        simp [IntMatrixBilinearForm, zc, star_sum, star_mul']
      have ha : star ((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E (star x) (zc m)) = -((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m)) := by
        rw [star_mul', star_mul', hE, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal,
          Complex.conj_I]; ring
      have hexp : star (exp ((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E (star x) (zc m))) =
          exp (-((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m))) := by
        rw [← ha]; exact (Complex.exp_conj _).symm
      simp only [shp]
      rw [hs, hεper _ hτ x 0, hεper _ hz (star x) 0, star_mul', star_mul', hexp]
      calc ε * exp ((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m)) * Φ.Ψ Φ.o x (Φ.sec z ξ) 0 *
            (star ε * exp (-((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m))) * star (Φ.Ψ Φ.o (star x) z 0))
          = (ε * star ε) * (exp ((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m)) *
              exp (-((Real.pi : ℂ) * I * IntMatrixBilinearForm Φ.E x (zc m)))) *
              (Φ.Ψ Φ.o x (Φ.sec z ξ) 0 * star (Φ.Ψ Φ.o (star x) z 0)) := by ring
        _ = _ := by rw [hεn, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
    have hnone : ∀ x : Fl g, form Φ (G.A none) x (Φ.sec z ξ) = Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ^ G.e := by
      intro x; simp [form, G.hom.2]
    have hsome : ∀ (k : Fin G.κ) (x : Fl g), Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ≠ 0 →
        form Φ (G.A (some k)) x (Φ.sec z ξ) = G.fn k x (Φ.sec z ξ) * Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ^ G.e := by
      intro k x hx
      rw [G.fn_eq, hnone, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
    have hfac : ∀ k (x : Fl g), Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ≠ 0 →
        form Φ (G.A k) (x + zc m) (Φ.sec z ξ) * shp Φ z (x + zc m) ^ G.e =
          form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e := by
      intro k x hx
      have hx' : Φ.Ψ Φ.o (x + zc m) (Φ.sec z ξ) 0 ≠ 0 := by
        rw [hεper _ hτ x 0]; exact mul_ne_zero (mul_ne_zero hε0 (Complex.exp_ne_zero _)) hx
      cases k with
      | none => rw [hnone, hnone, ← mul_pow, ← mul_pow, hprod]
      | some k =>
        rw [hsome k _ hx', hsome k _ hx, G.per k x m _ hτ, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, hprod]
    have hψ : AnalyticOnNhd ℂ (fun x : Fl g => Φ.Ψ Φ.o x (Φ.sec z ξ) 0) Set.univ := fun x _ =>
      AnalyticAt.comp (f := fun y : Fl g => ((Φ.sec z ξ, y, (0 : Fin g → ℂ)) : ((Fin n → ℂ) × Fl g × (Fin g → ℂ)))) (x := x) (han Φ.o _ (⟨hτ, trivial⟩ : ((Φ.sec z ξ, x, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) ∈
        Φ.T ×ˢ (Set.univ : Set (Fl g × (Fin g → ℂ)))))
        (AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_id analyticAt_const))
    have hdense : Dense {x : Fl g | Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ≠ 0} := by
      obtain ⟨Θ, ho, -, hP, -, hθ⟩ := h.klein _ hτ
      obtain ⟨z0, hz0⟩ := Θ.ne
      obtain ⟨x0, hx0⟩ := Θ.onto z0
      simp only [ho, hθ] at hz0
      rw [hP] at hx0
      have hne : Φ.Ψ Φ.o (rc x0) (Φ.sec z ξ) 0 ≠ 0 := by
        simp only [Raw.Ψ, add_zero, hx0]
        exact mul_ne_zero (Complex.exp_ne_zero _) hz0
      rw [dense_iff_closure_eq]
      by_contra hc
      obtain ⟨x1, hx1⟩ := (Set.ne_univ_iff_exists_notMem _).1 hc
      have hev : (fun x : Fl g => Φ.Ψ Φ.o x (Φ.sec z ξ) 0) =ᶠ[nhds x1] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx1] with x hx
        by_contra hne'
        exact hx (subset_closure hne')
      exact hne (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hψ isPreconnected_univ (Set.mem_univ x1) hev
        (Set.mem_univ _))
    have hcont : Continuous fun x : Fl g => ∏ k, (form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k := by
      rw [continuous_iff_continuousAt]; intro x
      exact AnalyticAt.continuousAt (AnalyticAt.comp (f := fun y : Fl g => ((ξ, y) : (Fin n → ℂ) × Fl g)) (x := x) (hF a (ξ, x) ⟨hξ, trivial⟩) (AnalyticAt.prod analyticAt_const analyticAt_id))
    have hcont2 : Continuous fun x : Fl g =>
        ∏ k, (form Φ (G.A k) (x + zc m) (Φ.sec z ξ) * shp Φ z (x + zc m) ^ G.e) ^ a k :=
      hcont.comp (continuous_id.add continuous_const)
    refine congrFun (hcont2.ext_on hdense hcont fun x hx => ?_)
    exact Finset.prod_congr rfl fun k _ => by rw [hfac k x hx]
  choose S D hSD using fun k => exists_norm_aeval_le_mul_pow (G.A k)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∑ k, (S k + ⌈C⌉₊ * (D k + G.e)) + 1 := ⟨_, rfl⟩
  have hfac : ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ (x : Fl g) k,
      ‖form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e‖ ≤ Real.exp (M * (1 + ‖x‖ ^ 2)) := by
    intro ξ hξ x k
    have hξ' := ball_subset_closedBall hξ
    have hB1 : 1 ≤ Real.exp (C * (1 + ‖x‖ ^ 2)) := Real.one_le_exp (by positivity)
    have hv : ∀ j, ‖Sum.elim (fun i => Φ.Ψ i x (Φ.sec z ξ) 0) (fun k => pd k (Φ.Ψ Φ.o x (Φ.sec z ξ)) 0) j‖ ≤
        Real.exp (C * (1 + ‖x‖ ^ 2)) := by
      rintro (i | k)
      · simpa using ((hgr ξ hξ').2 i x).1 0
      · simpa using ((hgr ξ hξ').2 Φ.o x).2 k
    have hsh : ‖shp Φ z x‖ ≤ Real.exp (C * (1 + ‖x‖ ^ 2)) := by
      have := ((hgr 0 (mem_closedBall_self hr.le)).2 Φ.o (star x)).1 0
      rw [hsec0] at this
      simpa [shp, norm_star_pi_complex] using this
    have hfm := hSD k _ _ hB1 hv
    have hL : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hS0 : (0 : ℝ) ≤ S k := Nat.cast_nonneg _
    calc ‖form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e‖
        ≤ S k * Real.exp (C * (1 + ‖x‖ ^ 2)) ^ D k * Real.exp (C * (1 + ‖x‖ ^ 2)) ^ G.e := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul hfm (pow_le_pow_left₀ (norm_nonneg _) hsh _) (by positivity) (by positivity)
      _ = S k * Real.exp ((D k + G.e) * C * (1 + ‖x‖ ^ 2)) := by
          rw [mul_assoc, ← pow_add, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ Real.exp (S k * (1 + ‖x‖ ^ 2)) * Real.exp ((D k + G.e) * C * (1 + ‖x‖ ^ 2)) := by
          gcongr
          calc (S k : ℝ) ≤ S k + 1 := by linarith
            _ ≤ Real.exp (S k) := Real.add_one_le_exp _
            _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp ((S k + (D k + G.e) * C) * (1 + ‖x‖ ^ 2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (M * (1 + ‖x‖ ^ 2)) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hc := mul_le_mul_of_nonneg_left (Nat.le_ceil C) (by positivity : (0 : ℝ) ≤ D k + G.e)
          have h2 : S k + ⌈C⌉₊ * (D k + G.e) ≤ M := by
            rw [hM]
            exact le_add_right (Finset.single_le_sum (f := fun k => S k + ⌈C⌉₊ * (D k + G.e))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
          have h3 : ((S k + ⌈C⌉₊ * (D k + G.e) : ℕ) : ℝ) ≤ M := by exact_mod_cast h2
          push_cast at h3
          nlinarith
  have hbd : ∀ a : Option (Fin G.κ) →₀ ℕ, ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ x : Fl g,
      ‖∏ k, (form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k‖ ≤
        Real.exp ((M : ℝ) * (a.degree + 1) * (1 + ‖x‖ ^ 2)) := by
    intro a ξ hξ x
    calc _ ≤ ∏ k, ‖(form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ k, Real.exp (M * (1 + ‖x‖ ^ 2)) ^ a k := by
          gcongr with k
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfac ξ hξ x k) _
      _ = Real.exp (M * (1 + ‖x‖ ^ 2)) ^ a.degree := by
          rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ = Real.exp (a.degree * (M * (1 + ‖x‖ ^ 2))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : 0 ≤ (M : ℝ) * (1 + ‖x‖ ^ 2) := by positivity
          nlinarith
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_add_left 1 _
  refine ⟨2 * M, r, hr, fun a => ?_⟩
  have hA : 0 < (M : ℝ) * (a.degree + 1) := by positivity
  obtain ⟨c, hcan, hc⟩ := fourPar r ((M : ℝ) * (a.degree + 1)) hA
    (fun ξ x => ∏ k, (form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k) (hF a) (hper a) (hbd a)
  refine ⟨c, hcan, fun ξ hξ => ⟨fun lam => ((hc ξ hξ).1 lam).trans ?_, (hc ξ hξ).2⟩⟩
  apply Real.exp_le_exp.2
  have hs0 : (0 : ℝ) ≤ ∑ i, (lam i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  push_cast
  have hle : (∑ i, (lam i : ℝ) ^ 2) / (2 * (M : ℝ) * (a.degree + 1) + 1) ≤
      (∑ i, (lam i : ℝ) ^ 2) / ((M : ℝ) * (a.degree + 1)) :=
    div_le_div_of_nonneg_left hs0 hA (by nlinarith)
  linarith

end MumfordTateTateForms.LG
