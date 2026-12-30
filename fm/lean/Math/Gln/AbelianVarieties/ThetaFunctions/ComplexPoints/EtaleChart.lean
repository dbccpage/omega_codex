import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.PointwiseConvergence

namespace Five.ComplexPointConvergence

open Polynomial Filter Topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}

noncomputable def ev (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ) z.2

theorem analyticAt_polynomial_eval (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : AnalyticAt ℂ (ev q) z := by
  unfold ev
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial (fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt z)
    _).mul (analyticAt_snd.pow i)

theorem cont_ev' (q : (MvPolynomial (Fin n) F)[X]) : Continuous (ev q) :=
  continuous_iff_continuousAt.2 fun z => (analyticAt_polynomial_eval q z).continuousAt

theorem implicit (q : (MvPolynomial (Fin n) F)[X]) {z : (Fin n → ℂ) × ℂ}
    (h : ev (derivative q) z ≠ 0) : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      z ∈ φ.source ∧ (∀ y, φ y = (y.1, ev q y)) ∧ AnalyticAt ℂ φ.symm (φ z) := by
  have h1 := (analyticAt_polynomial_eval q z).differentiableAt.hasFDerivAt
  have h2 : fderiv ℂ (ev q) z (0, 1) = ev (derivative q) z := by
    refine (h1.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique ?_
    simpa only [ev, eval_map, derivative_map, Function.comp_def, id] using
      (q.map (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ)).hasDerivAt z.2
  let L := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod (fderiv ℂ (ev q) z)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ e => by
    obtain ⟨rfl, e2⟩ : a = 0 ∧ fderiv ℂ (ev q) z (a, b) = 0 := Prod.mk.inj e
    rw [show ((0 : Fin n → ℂ), b) = b • (0, 1) by simp, map_smul, h2] at e2
    simpa [h] using e2
  have h3 : ContDiffAt ℂ ⊤ (fun y => (y.1, ev q y)) z := (analyticAt_fst.prod (analyticAt_polynomial_eval q z)).contDiffAt
  have h4 : HasFDerivAt (fun y => (y.1, ev q y))
      ((LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv : _ →L[ℂ] _) z :=
    hasFDerivAt_fst.prodMk h1
  exact ⟨h3.toOpenPartialHomeomorph _ h4 (by simp), h3.mem_toOpenPartialHomeomorph_source h4 _,
    fun _ => rfl, (h3.to_localInverse h4 (by simp)).analyticAt⟩

variable [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem chart0 [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S] (o : S →ₐ[F] ℂ) :
    ∃ (t : Fin n → S) (e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ)), o ∈ e.source ∧
      (∀ w l, e w l = w (t l) - o (t l)) ∧ (∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0) ∧
      (IsDomain S → ∀ a, (∀ᶠ w in 𝓝 o, w a = 0) → a = 0) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c := (continuous_pi fun l => cont_ev _).prodMk (cont_ev _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = ev q (c w) := fun w q => by
    rw [ev, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, ev P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, ev P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = ev (p a) (c w) / ev P.g (c w) ^ k a := fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, ev P.f z = 0 → ev P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, f3⟩ := implicit P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, f3, f4⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, ev P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, ev P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (cont_ev' P.g) continuous_const), ⟨f1, hg o⟩, f2, f3,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have aj : ∀ x, AnalyticAt ℂ j x := fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have cj : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (f4 _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage cj
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun := emb.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have h6 := φ.continuousOn_symm.comp cj.continuousOn (Set.mapsTo_preimage _ _)
        exact (((cont_ev' (p a)).comp_continuousOn h6).div
          (((cont_ev' P.g).comp_continuousOn h6).pow (k a))
          fun x hx => pow_ne_zero _ (f4 _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨t, e, f1, fun _ _ => rfl, fun a => ?_, fun _ a ha => ?_⟩
  · have h6 := f3.comp_of_eq (aj 0) (by rw [← h4, sub_self])
    exact (((analyticAt_polynomial_eval (p a) _).comp h6).div (((analyticAt_polynomial_eval P.g _).comp h6).pow (k a))
      (pow_ne_zero _ (f4 _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)
  · by_contra a0
    have hi : IsIntegral (MvPolynomial (Fin n) F) (aeval P.x (p a)) :=
      adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩ (aeval_mem_adjoin_singleton _ _)
    obtain ⟨r, r0, b, hb⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
      (hp a ▸ mul_ne_zero a0 (P.hasMap.2.pow _).ne_zero))
    have h6 : ev (C r) ∘ j = 0 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun x _ => (analyticAt_polynomial_eval _ _).comp (aj x)) analyticOnNhd_const (by
        filter_upwards [e1, (e0 ▸ e.tendsto_symm f1).eventually ha] with x x1 x2
        have := h1 (e.symm x) (C r)
        rw [aeval_C, hb, ← hp, map_mul, map_mul, x2, zero_mul, zero_mul, ev, eval₂_C,
          sub_eq_iff_eq_add.1 (e.right_inv x1)] at this
        simpa [ev] using this.symm)
    refine r0 (MvPolynomial.map_injective _ (algebraMap F ℂ).injective
      (MvPolynomial.funext fun x => ?_))
    simpa [ev, j, MvPolynomial.aeval_def] using congrFun h6 (x - (c o).1)

end Five.ComplexPointConvergence
