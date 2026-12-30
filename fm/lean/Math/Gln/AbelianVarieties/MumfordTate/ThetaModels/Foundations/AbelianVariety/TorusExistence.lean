import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.AlgebraicHomomorphisms
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.ConjugateTheta

section
open Abc.ComplexTorus Abc.Constructible Abc.Galois Abc.Holomorphic Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}

theorem IsUniformization.exists_differentiable_conjugate (h : IsUniformization A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → LevelIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      CarriesPoint j σ a a' →
      periodPoint Ω a' = z → ∃ c : ℂ, (fun b => σ (thetaCoordinate 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, N0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_continuousLinearEquiv_periodMap
  obtain ⟨Λ, l1, tk⟩ := exists_embeddedTorus_thetaVector_four sg
  obtain ⟨k1, m, m0, k2⟩ := h.ker
  have Nu : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit N0), one_mulVec]
  have Nu' : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit N0), one_mulVec]
  have jo : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, Nu]⟩
  let S := ValuedPoint.mapRing A (σ : ℂ →+* ℂ) (ringAut_comp_embedding_eq hσ)
  let S' := ValuedPoint.mapRing A (σ.symm : ℂ →+* ℂ)
    (ringAut_comp_embedding_eq (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).toSchemeHom = specMorphism (σ : ℂ →+* ℂ) ≫ y.toSchemeHom := fun _ => rfl
  have hS' : ∀ y, (S' y).toSchemeHom = specMorphism (σ.symm : ℂ →+* ℂ) ≫ y.toSchemeHom :=
    fun _ => rfl
  have SS : ∀ y, S (S' y) = y := fun y => ValuedPoint.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have ve : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ thetaCoordinate 4 Ω a = c • holomorphicCoordinate 4 Ω (P a) :=
    fun a =>
    ⟨_, expPiI_ne_zero _, hP ▸ sg.thetaCoordinate_eq_smul_holomorphicCoordinate 4 a⟩
  have dN : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : RealVector (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) N0).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ periodPoint Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, periodMap_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q Q0 hQ using fun i k : LevelIndex (Fin g) 4 =>
    exists_polynomial_relation_of_quasiPeriodic hu (isLattice_map_integralLattice A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (k2 l hl)))
    (y := fun z => ![holomorphicCoordinate 4 Ω (N⁻¹ *ᵥ z) i,
      holomorphicCoordinate 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 tk.diff _).comp (dN _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := exists_theta_four_add_period sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (dN _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + periodPoint Ω (m • l) from by
        rw [mulVec_add, ← Nu' (periodPoint Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact Q0 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => sectionValue (u x).toSchemeHom U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have o₀ := (hu.hol U 0).1
  have aτ := analyticOnNhd_of_differentiableOn o₀ (differentiableOn_pi.2 fun i =>
    (hu.hol U (t i)).2)
  have dτ : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (aτ x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (dτ C).continuousOn.isOpen_inter_preimage o₀ isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (aτ 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (o₀.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (b1 : _ = _) => by simp [a1, b1]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    exists_differentiable_of_algebraic_correspondence (additionLaws_conjugate
    (additionLaw_thetaVector_four sg) σ) G (realLattice g)
    (fun z => (jo (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (SS _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := ve a
      obtain ⟨c', c0', hc'⟩ := ve b
      rw [← l1, ← hP, map_sub, ← tk.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => k1 (point_map_injective_of_field _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hv => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := tk.exists_eq_smul_of_forms (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := ve a
            refine (eval_smul_of_isHomogeneous_complex (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, eval_smul_of_isHomogeneous_complex r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hv
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := ve a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (dN N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((Nu x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (dτ _).comp (dN N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := ve a
      have m1 : (u (N *ᵥ z)).toSchemeHom = specMorphism (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ periodPoint Ω a)).toSchemeHom := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        eval_specMap_comp (σ : ℂ →+* ℂ) (u (N *ᵥ periodPoint Ω a)).toSchemeHom U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [Nu']; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, Nu', mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact ValuedPoint.ext e1

theorem IsUniformization.isHolomorphicConjugate (h : IsUniformization A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    Conjugate.IsHolomorphicConjugate Ω j σ (conjugation A hσ) :=
      fun x => (h.exists_differentiable_conjugate hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((conjugate_iff_map_point_eq hσ).2 c)⟩

theorem IsUniformization.surjective (h : IsUniformization A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, N0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_continuousLinearEquiv_periodMap
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit N0), one_mulVec]⟩

theorem exists_isUniformization (A : Variety K) (e : AlgNumbers →+* ℂ)
    (h : varietyDimension A = g) :
    ∃ (Ω : _) (j : RealVector (Fin g) →+ ComplexPoints A e), IsUniformization A Ω j := by
  subst h
  obtain ⟨c⟩ := nonempty_expChart K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K AlgNumbers))
  have k := exp_ker_isLattice _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := exists_riemannForm hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, k1, k2, -⟩ := Conjugate.exists_periodMatrix_of_riemann_form k h1 h2
  obtain ⟨P, hP⟩ := s.exists_continuousLinearEquiv_periodMap
  rw [← hP] at k1 k2
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨k1, m, m0, k2⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end Abc.AbelianVariety.Torus

end

end

section
open Abc.ComplexTorus Abc.Galois Abc.ProjectiveModel Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}

private theorem conjugation_eq_of_isOfFinAddOrder {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : ComplexPoints A e} (h : IsOfFinAddOrder Q) :
    conjugation A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    exists_geometricPoint_of_torsion
    (torsionCount_of_multiplicationIsogeny multiplication_surjective_card_ker) rfl m₀.ne' q
  exact pointMap_pointMap (RingHom.ext k) _ _ rfl P

theorem IsUniformization.isOfFinAddOrder (h : IsUniformization A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ realLattice g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem IsUniformization.proportional_conjugate (h : IsUniformization A Ω j) {c : ℂ}
    {θ : RatVector (Fin g) → AlgNumbers} (m : IsComplexModel e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : conjugation A (fun z _ => k z) (j a) = j a') :
    Embedding.Proportional (σ ∘ holomorphicCoordinate 4 Ω (periodPoint Ω a))
      (holomorphicCoordinate 4 Ω (periodPoint Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, tk⟩ := exists_embeddedTorus_thetaVector_four s
  obtain ⟨P, hP⟩ := s.exists_continuousLinearEquiv_periodMap
  obtain ⟨q, hq⟩ := h.isHolomorphicConjugate (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (thetaCoordinate 4 Ω b i)) ≠ 0 :=
    (additionLaws_conjugate (additionLaw_thetaVector_four s) σ).ne
  have key : ∀ i l, q (P a') i * holomorphicCoordinate 4 Ω (P a') l = q
    (P a') l * holomorphicCoordinate 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (tk.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_isRationalVector a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := exists_realVector_eq_of_rational r
    obtain ⟨n, n1, n2⟩ := exists_nsmul_mem_integralLattice b
    obtain ⟨d, hd⟩ :=
      w _ _ (conjugation_eq_of_isOfFinAddOrder k (h.isOfFinAddOrder n1
      (nsmul_mem_realLattice_iff.2 n2))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, thetaCoordinate 4 Ω (toRealVector b) i = c * e (ratCoordinate 4 ε θ b i) :=
      fun i => by
      rw [← thetaVector_eq_complex, ratCoordinate, ratCoordinate, map_mul, m.ex, m.th,
        mul_left_comm]
    have v' := s.thetaCoordinate_eq_smul_holomorphicCoordinate 4 (toRealVector b)
    generalize hx : expPiI _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ expPiI_ne_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (tk.ne (P a'))
  replace hl : holomorphicCoordinate 4 Ω (P a') l ≠ 0 := hl
  have v' := s.thetaCoordinate_eq_smul_holomorphicCoordinate 4 a
  generalize hx : expPiI _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ expPiI_ne_zero _)
  have E : σ ∘ holomorphicCoordinate 4 Ω (periodPoint Ω a) =
      (d * q (P a') l / (σ x * holomorphicCoordinate 4 Ω (P a') l)) • holomorphicCoordinate 4 Ω
        (periodPoint Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination holomorphicCoordinate 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => tk.ne (periodPoint Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem IsUniformization.map_conjugation (h : IsUniformization A Ω j)
    (h' : IsUniformization B Ω' j') {c : ℂ} {θ : RatVector (Fin g') →
    AlgNumbers} (m : IsComplexModel e Ω' c ε θ)
    {f : ComplexPoints A e →+ ComplexPoints B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', periodPoint Ω' a' = N *ᵥ periodPoint Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (conjugation A (fun z _ => k z) Q) = conjugation B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, L0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_continuousLinearEquiv_periodMap
  obtain ⟨P', hP'⟩ := h'.sg.exists_continuousLinearEquiv_periodMap
  obtain ⟨Λ, l1, tk⟩ := exists_embeddedTorus_thetaVector_four h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : Embedding.IsTorusEmbedding p (holomorphicCoordinate 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, tk.diff, tk.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, ne_zero_of_embedding_eq_smul tk e, e⟩⟩
      (tk.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, tk.imm,
    tk.cpt.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have pz : ∀ a, p (P' a) = 0 ↔ a ∈ realLattice g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : ComplexPoints B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (pz a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have kz : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((pz a).1 ((hκ a).symm.trans z))]
  have ko : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.onto y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (conjugation B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ko)
      ⟨κ.comp (conjugation B fun z _ => k z), fun R z =>
        (congrArg κ (conjugation_eq_of_isOfFinAddOrder k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, kz R z⟩))).trans z⟩⟩
  have sp := (exp_ker_isLattice _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ L0.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    exists_matrix_conjugate_exponential hu sp em em kf (ringAut_comp_embedding_eq fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (conjugation B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.proportional_conjugate m k q.symm
    obtain ⟨y, y0, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 y0, by rw [e1, e2, smul_smul]⟩
  have z := linearMap_eq_zero_of_torsion sp em.discreteKernel (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (conjugation_eq_of_isOfFinAddOrder k w),
      ← kf, AddMonoidHom.comp_apply, hμ, conjugation_eq_of_isOfFinAddOrder k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (conjugation A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := kz _ this
  simp only [smul_sub, ← map_nsmul, Conjugate.nsmul_inv_cast_smul_cancel n0] at this
  exact (sub_eq_zero.1 this).symm

end Abc.AbelianVariety.Torus

end

end
