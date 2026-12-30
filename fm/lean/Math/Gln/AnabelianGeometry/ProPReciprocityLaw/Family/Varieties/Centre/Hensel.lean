import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.ConvergentGerms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre
open Filter Topology MvPowerSeries MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.W

variable {n p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]}

theorem eventually_zero_of_series {F : Fn n} (h : AnalyticAt ℂ F 0) (h0 : W.T io F = 0) :
    F =ᶠ[𝓝 0] 0 := by
  have key (k : ℕ) : ∀ F : Fn n, AnalyticAt ℂ F 0 → W.T io F = 0 →
      ∀ m, iteratedFDeriv ℂ k F 0 m = 0 := by
    induction k with
    | zero => exact fun F _ h0 m => by simpa [h0] using (T_zero io F).symm
    | succ k ih =>
      intro F h h0 m
      have : (iteratedFDeriv ℂ k (fderiv ℂ F) 0 (Fin.init m)).toLinearMap = 0 := by
        refine (Pi.basisFun ℂ (Fin n)).ext fun i => ?_
        have e := (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin n → ℂ)).iteratedFDeriv_comp_left
          (h.fderiv.contDiffAt (n := k)) (i := k) le_rfl
        rw [Pi.basisFun_apply]
        exact (DFunLike.congr_fun e (Fin.init m)).symm.trans
          (ih (partialDerivAt i F) (analyticAt_partialDeriv₂ h i) (by rw [taylorSeries_partialDeriv io h, h0, map_zero]) _)
      rw [iteratedFDeriv_succ_apply_right]
      exact LinearMap.congr_fun this _
  obtain ⟨P, r, hP⟩ := id h
  filter_upwards [Metric.eball_mem_nhds 0 hP.r_pos] with ξ hξ
  have := hP.hasSum_iteratedFDeriv hξ
  simp only [key _ F h h0, smul_zero, zero_add] at this
  exact this.unique hasSum_zero

theorem exists_ne_zero_of_eventually {P : ℂ_[p] → Prop} (h : ∀ᶠ a in 𝓝 0, P a) : ∃ a ≠ 0, P a :=
  (eventually_mem_nhdsWithin.and (h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists

theorem eventually_norm_mul_le (c : ℝ) : ∀ᶠ a : ℂ_[p] in 𝓝 0, ‖a‖ * c ≤ 1 :=
  (tendsto_norm_zero.mul_const c).eventually_le_const (by simp)

theorem convergent_of_pderiv {E : Set (PS n p)} (hE : E.Finite)
    (hd : ∀ e ∈ E, ∀ ν, pderiv (R := ℂ_[p]) ν e ∈ Subring.closure (Cv n p ∪ E)) : E ⊆ Cv n p := by
  obtain ⟨q, q0, hq⟩ := exists_ne_zero_of_eventually
    (hE.eventually_all.2 fun e _ => eventually_norm_mul_le (p := p) ‖coeff 0 e‖)
  let A (c : ℝ) : Subring (PS n p) := .closure ({f | W.Bd c 0 f} ∪ (C q * ·) '' E)
  have shrink {c : ℝ} (hc : 1 ≤ c) {b : ℂ_[p]} (hb : b ≠ 0) {f} (h : C b * f ∈ A c) :
      ∀ᶠ a in 𝓝 0, C a * f ∈ A c := by
    filter_upwards [eventually_norm_mul_le ‖b⁻¹‖] with a ha
    have : C (a * b⁻¹) ∈ A c := Subring.subset_closure (.inl (bd_C hc (by simpa using ha)))
    refine mem_eq (mul_mem this h) ?_
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hb]
  have conv {f} (h : f ∈ Cv n p) : ∀ᶠ c in atTop, ∀ᶠ a in 𝓝 0, C a * f ∈ A c := by
    filter_upwards [eventually_coeff_bound_of_convergent h, eventually_ge_atTop 0] with c h hc
    filter_upwards [eventually_norm_mul_le c] with a ha
    exact Subring.subset_closure (.inl (h.cm hc ha))
  have all {f} (h : f ∈ Subring.closure (Cv n p ∪ E)) :
      ∀ᶠ c in atTop, ∀ᶠ a in 𝓝 0, C a * f ∈ A c := by
    induction h using Subring.closure_induction with
    | mem f h =>
      exact h.elim conv fun h => (eventually_ge_atTop 1).mono fun c hc =>
        shrink hc q0 (Subring.subset_closure (.inr ⟨f, h, rfl⟩))
    | zero => exact conv (zero_mem _)
    | one => exact conv (one_mem _)
    | add f g _ _ hf hg =>
      filter_upwards [hf, hg] with c hf hg
      filter_upwards [hf, hg] with a hf hg using mem_eq (add_mem hf hg) (mul_add ..)
    | neg f _ hf => simpa only [mul_neg, neg_mem_iff] using hf
    | mul f g _ _ hf hg =>
      filter_upwards [hf, hg, eventually_ge_atTop 1] with c hf hg hc
      obtain ⟨a, a0, hf, hg⟩ := exists_ne_zero_of_eventually (hf.and hg)
      exact shrink hc (mul_ne_zero a0 a0) (mem_eq (mul_mem hf hg) (by rw [map_mul]; ring))
  obtain ⟨c, c0, hc⟩ := ((eventually_ge_atTop 0).and (hE.eventually_all.2 fun e he =>
    eventually_all.2 fun ν => all (mul_mem (Subring.subset_closure (.inl (C_mem_convergentSeries q))) (hd e he ν)))).exists
  obtain ⟨a, a0, hac, ha⟩ := exists_ne_zero_of_eventually ((eventually_norm_mul_le c).and
    (hE.eventually_all.2 fun e he => eventually_all.2 (hc e he)))
  refine fun e he => convergent_of_C_mul_convergent q0 (mem_convergentSeries_of_pderiv_stable (A c : Set (PS n p)) a0 (fun f hf => ?_) (fun ν f hf => ?_)
    (Subring.subset_closure (.inr ⟨e, he, rfl⟩)))
  · refine (Subring.closure_le.2 ?_ : A c ≤ (AnalyticFunctionsDef1 p).comap constantCoeff) hf
    rintro f (h | ⟨e, he, rfl⟩)
    · exact (h 0).trans (by simp)
    · exact ((congrArg norm (coeff_C_mul 0 _ _)).trans (norm_mul ..)).trans_le (hq e he)
  change _ ∈ A c
  replace hf : f ∈ Subring.closure _ := hf
  induction hf using Subring.closure_induction with
  | mem f h =>
    obtain h | ⟨e, he, rfl⟩ := h
    · exact Subring.subset_closure (.inl ((W.Bd.pd h ν).cm c0 hac))
    · simpa using ha e he ν
  | zero => simp
  | one => simp
  | add f g _ _ hf hg => rw [map_add, mul_add]; exact add_mem hf hg
  | neg f _ hf => rw [map_neg, mul_neg]; exact neg_mem hf
  | mul f g mf mg hf hg =>
    refine mem_eq (add_mem (mul_mem mf hg) (mul_mem mg hf)) ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem convergent_of_root {Q : Polynomial (Cv n p)} {x : PS n p} (h : Q.eval₂ (Cv n p).subtype x = 0)
    (hu : IsUnit (Q.derivative.eval₂ (Cv n p).subtype x)) : x ∈ Cv n p := by
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  refine convergent_of_pderiv (E := {x, u}) (Set.toFinite _) (fun e he ν => ?_) (.inl rfl)
  set B := Subring.closure ((Cv n p : Set (PS n p)) ∪ {x, u})
  have mx : x ∈ B := Subring.subset_closure (by simp)
  have mu : u ∈ B := Subring.subset_closure (by simp)
  have mc {f} (h : f ∈ Cv n p) : f ∈ B := Subring.subset_closure (.inl h)
  have key (Q : Polynomial (Cv n p)) : Q.eval₂ (Cv n p).subtype x ∈ B ∧
      pderiv (R := ℂ_[p]) ν (Q.eval₂ (Cv n p).subtype x) -
        Q.derivative.eval₂ (Cv n p).subtype x * pderiv (R := ℂ_[p]) ν x ∈ B := by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [map_add, Polynomial.eval₂_add]
      exact ⟨add_mem hP.1 hQ.1, mem_eq (add_mem hP.2 hQ.2) (by ring)⟩
    | monomial k a =>
      simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast]
      refine ⟨mul_mem (mc a.2) (pow_mem mx k), mem_eq (mul_mem (mc (pderiv_mem_convergentSeries a.2 ν)) (pow_mem mx k)) ?_⟩
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
        Subring.subtype_apply]
      ring
  have dx : pderiv (R := ℂ_[p]) ν x ∈ B := by
    refine mem_eq (neg_mem (mul_mem mu (key Q).2)) ?_
    rw [h, map_zero]
    linear_combination -pderiv (R := ℂ_[p]) ν x * hu
  obtain rfl | he := he
  · exact dx
  rw [he, Derivation.leibniz_of_mul_eq_one _ hu]
  exact mul_mem (neg_mem (pow_mem mu 2))
    (mem_eq (add_mem (key Q.derivative).2 (mul_mem (key Q.derivative.derivative).1 dx)) (by ring))

def valueAt (A : Subring (Fn n)) (ξ : Fin n → ℂ) : A →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) ξ).comp A.subtype

theorem eval₂_apply {A : Subring (Fn n)} (Q : Polynomial A) (F : Fn n) (ξ : Fin n → ℂ) :
    Q.eval₂ A.subtype F ξ = Q.eval₂ (valueAt A ξ) (F ξ) :=
  Polynomial.hom_eval₂ Q A.subtype (Pi.evalRingHom (fun _ => ℂ) ξ) F

theorem series_zero : W.T io (0 : Fn n) = 0 := (T_C io 0).trans (by simp)

theorem series_eval₂ {R : Subring (PS n p)} (Q : Polynomial (GermsWithSeriesIn io R)) {F : Fn n}
    (h : AnalyticAt ℂ F 0) :
    (Q.map (W.GermTaylorHom io R)).eval₂ R.subtype (W.T io F) = W.T io (Q.eval₂ (GermsWithSeriesIn io R).subtype F) := by
  let j := Subring.inclusion (show GermsWithSeriesIn io R ≤ GermsWithSeriesIn io ⊤ from fun _ h => ⟨h.1, trivial⟩)
  rw [Polynomial.eval₂_map]
  exact (Polynomial.hom_eval₂ Q j ((Subring.subtype ⊤).comp (W.GermTaylorHom io ⊤)) ⟨F, h, trivial⟩).symm.trans
    (congrArg (W.T io) (Polynomial.hom_eval₂ Q j (Subring.subtype _) ⟨F, h, trivial⟩))

theorem exists_root (Q : Polynomial (GermsWithSeriesIn io (Cv n p))) {c : ℂ} (h : Q.eval₂ (valueAt _ 0) c = 0)
    (h' : Q.derivative.eval₂ (valueAt _ 0) c ≠ 0) :
    ∃ F ∈ GermsWithSeriesIn io (Cv n p), F 0 = c ∧ (Q.map (W.GermTaylorHom io _)).eval₂ (Cv n p).subtype (W.T io F) = 0 := by
  let f (v : (Fin n → ℂ) × ℂ) := Q.eval₂ (valueAt _ v.1) v.2
  have an : AnalyticAt ℂ f (0, c) := by
    simp only [f, Polynomial.eval₂_eq_sum_range]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((Q.coeff i).2.1.comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow i)
  have inv : (fderiv ℂ f (0, c) ∘L .inr ℂ (Fin n → ℂ) ℂ).IsInvertible := by
    have d := (Q.map (valueAt _ 0)).hasDerivAt c
    simp only [Polynomial.derivative_map, Polynomial.eval_map] at d
    exact ⟨_, (d.hasFDerivAt_equiv h').unique
      (an.differentiableAt.hasFDerivAt.comp c (hasFDerivAt_prodMk_right 0 c) :)⟩
  have cd := an.contDiffAt (n := ⊤)
  obtain ⟨F, aF, F0, hF⟩ : ∃ F : Fn n, AnalyticAt ℂ F 0 ∧ F 0 = c ∧ ∀ᶠ ξ in 𝓝 0, f (ξ, F ξ) = f (0, c) :=
    ⟨_, (cd.contDiffAt_implicitFunction (by simp) inv).analyticAt, cd.implicitFunction_apply_self _ _,
      cd.eventually_apply_implicitFunction _ _⟩
  have root : (Q.map (W.GermTaylorHom io _)).eval₂ (Cv n p).subtype (W.T io F) = 0 := by
    rw [series_eval₂ Q aF, ← series_zero (io := io)]
    exact T_congr io (hF.mono fun ξ e => (eval₂_apply Q F ξ).trans (e.trans h))
  refine ⟨F, ⟨aF, convergent_of_root root ?_⟩, F0, root⟩
  rw [Polynomial.derivative_map, series_eval₂ _ aF, isUnit_iff_constantCoeff,
    ← coeff_zero_eq_constantCoeff_apply, T_zero, eval₂_apply, F0]
  exact h'.isUnit.map io

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre
