import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.Part02
import Gln.AbelianVarieties.ThetaFunctions.Galois.ConjugateEvaluation
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Basis
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.ConjugateAdditionLaws
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.LocalHolomorphy
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Law
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Riemann
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.SiegelTheorem
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.Defs
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lattice
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.FixedField
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}

theorem Tr.hol (h : Tr A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → ThetaIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', ConjugatesPointMorphism j σ a a' →
      per Ω a' = z → ∃ c : ℂ, (fun b => σ (vec 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, N0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_equiv
  obtain ⟨Λ, l1, tk⟩ := exists_period_lattice_hvec_four sg
  obtain ⟨k1, m, m0, k2⟩ := h.ker
  have Nu : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit N0), one_mulVec]
  have Nu' : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit N0), one_mulVec]
  have jo : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, Nu]⟩
  let S := ThetaGeometricPoints.AdditiveValuedPoints.map A (σ : ℂ →+* ℂ) (ringAut_comp_embedding_eq_of_fixed hσ)
  let S' := ThetaGeometricPoints.AdditiveValuedPoints.map A (σ.symm : ℂ →+* ℂ)
    (ringAut_comp_embedding_eq_of_fixed (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).mor = ThetaGeometricPoints.specMap (σ : ℂ →+* ℂ) ≫ y.mor := fun _ => rfl
  have hS' : ∀ y, (S' y).mor = ThetaGeometricPoints.specMap (σ.symm : ℂ →+* ℂ) ≫ y.mor := fun _ => rfl
  have SS : ∀ y, S (S' y) = y := fun y => ThetaGeometricPoints.AdditiveValuedPoints.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have ve : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ vec 4 Ω a = c • hvec 4 Ω (P a) := fun a =>
    ⟨_, ex_ne_zero₂ _, hP ▸ sg.vec_eq 4 a⟩
  have dN : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) N0).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ per Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, per_smul₂, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q Q0 hQ using fun i k : ThetaIndex (Fin g) 4 => siegel' hu (lat_map_Ln A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (k2 l hl)))
    (y := fun z => ![hvec 4 Ω (N⁻¹ *ᵥ z) i, hvec 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 tk.diff _).comp (dN _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := exists_hvec_add_per_eq_smul sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (dN _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + per Ω (m • l) from by
        rw [mulVec_add, ← Nu' (per Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact Q0 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => ThetaGeometricPoints.ev (u x).mor U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have o₀ := (hu.hol U 0).1
  have aτ := analytic_of_differentiableOn o₀ (differentiableOn_pi.2 fun i => (hu.hol U (t i)).2)
  have dτ : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).mor ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (aτ x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).mor ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (b1 : _ = _) => by simp [a1, b1]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := exists_local_differentiable_lift (adn_two_ringAut (adn_two_vec_four_of_sg sg) σ) G (StandardLattice₂ g)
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
    (fun a (ha : _ = _) => k1 (ThetaGeometricPoints.ptMap_injective _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hv => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := tk.closed (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := ve a
            refine (InSiegelHalfSpace₂.eval_smul (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, InSiegelHalfSpace₂.eval_smul r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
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
    (fun i k => (p i k).map (Pi.ringHom ev))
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
      have m1 : (u (N *ᵥ z)).mor = ThetaGeometricPoints.specMap (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ per Ω a)).mor := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := GaloisConjugateEvaluation.ev_map (σ : ℂ →+* ℂ) (u (N *ᵥ per Ω a)).mor U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [Nu']; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, Nu', mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact ThetaGeometricPoints.AdditiveValuedPoints.ext e1

theorem Tr.hl (h : Tr A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.ConjugateThetaHolomorphic Ω j σ (cj A hσ) := fun x => (h.hol hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((PeriodLatticeBasis.conjugatesPointMorphism_iff hσ).2 c)⟩

theorem Tr.onto (h : Tr A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, N0, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_equiv
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit N0), one_mulVec]⟩

theorem exists_tr (A : AbVar K) (e : Qb →+* ℂ) (h : ThetaGeometricPoints.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ Cx A e), Tr A Ω j := by
  subst h
  obtain ⟨c⟩ := expExists K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K Qb))
  have k := expLattice _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := riemann hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, k1, k2, -⟩ := J.exists_symplectic_period_matrix k h1 h2
  obtain ⟨P, hP⟩ := s.exists_equiv
  rw [← hP] at k1 k2
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨k1, m, m0, k2⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ThetaUniformization.UniformizationLemmas

end
