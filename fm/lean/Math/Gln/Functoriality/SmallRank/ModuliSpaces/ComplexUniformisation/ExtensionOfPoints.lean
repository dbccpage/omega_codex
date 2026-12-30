import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
section
open Polynomial
namespace UnitarySimilitudeShimura.ExtensionOfPoints

theorem ext_hom {R B : Type} [CommRing R] [CommRing B] [Algebra ℂ R] [Algebra ℂ B]
    (φ : R →ₐ[ℂ] B) (hφ : φ.toRingHom.IsIntegral) (ψ : R →ₐ[ℂ] ℂ)
    (h : ∀ r, φ r = 0 → ψ r = 0) : ∃ y : B →ₐ[ℂ] ℂ, ∀ r, y (φ r) = ψ r := by
  let : Algebra R B := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral R B := ⟨hφ⟩
  have := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker ψ) ⊥
    (fun r hr => h r hr)
  let ψ' : R ⧸ Q.comap (algebraMap R B) →+* ℂ :=
    Ideal.Quotient.lift _ ψ.toRingHom fun r hr => by rw [hQc] at hr; exact hr
  let : Algebra (R ⧸ Q.comap (algebraMap R B)) ℂ := ψ'.toAlgebra
  have : FaithfulSMul (R ⧸ Q.comap (algebraMap R B)) ℂ := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Ideal.Quotient.eq_zero_iff_mem, hQc]
    exact hr
  have : FaithfulSMul (R ⧸ Q.comap (algebraMap R B)) (B ⧸ Q) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Ideal.algebraMap_quotient_injective
  have : IsDomain (R ⧸ Q.comap (algebraMap R B)) := Ideal.Quotient.isDomain _
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain _
  have : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R B)) (B ⧸ Q) :=
    FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R B)) ℂ :=
    FaithfulSMul.to_isTorsionFree _ _
  let y0 : (B ⧸ Q) →ₐ[R ⧸ Q.comap (algebraMap R B)] ℂ := IsAlgClosed.lift
  have key : ∀ r, y0 (Ideal.Quotient.mk Q (φ r)) = ψ r := fun r =>
    y0.commutes (Ideal.Quotient.mk _ r)
  refine ⟨{ y0.toRingHom.comp (Ideal.Quotient.mk Q) with commutes' := fun z => ?_ }, key⟩
  have := key (algebraMap ℂ R z)
  rw [φ.commutes, ψ.commutes] at this
  exact this

theorem prim (A B : Type) [CommRing A] [IsDomain A] [CharZero A] [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B] :
    ∃ (θ : B) (d : A), d ≠ 0 ∧ ∀ b, ∃ Q : A[X], algebraMap A B d * b = aeval θ Q := by
  let K := FractionRing A
  let L := FractionRing B
  let : Algebra K L := FractionRing.liftAlgebra A L
  have : FiniteDimensional K L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have halg : IsAlgebraic A α := (IsFractionRing.isAlgebraic_iff A K L).2
    (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨x, hx, hint⟩ := halg.exists_integral_multiple
  obtain ⟨θ, hθ⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hint.tower_top (A := B))
  have htop : Algebra.adjoin K {algebraMap B L θ} = ⊤ := by
    have h1 : Algebra.adjoin K {α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), hα]; rfl
    rw [eq_top_iff, ← h1, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hx' : algebraMap A K x ≠ 0 := by simpa using hx
    have : α = (algebraMap A K x)⁻¹ • algebraMap B L θ := by
      rw [hθ, ← algebraMap_smul K x α, smul_smul, inv_mul_cancel₀ hx', one_smul]
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  let N : Submodule A B := (Algebra.adjoin A {θ}).toSubmodule
  have htor : Module.IsTorsion A (B ⧸ N) := fun b => by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N b
    obtain ⟨t, ht⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors A) K
      {algebraMap B L θ} (algebraMap B L b) (by rw [htop]; trivial)
    refine ⟨t, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
    obtain ⟨Q, hQ⟩ := ht
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show _ ∈ Algebra.adjoin A {θ}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨Q, IsFractionRing.injective B L ?_⟩
    have hQ' : aeval (algebraMap B L θ) Q = (t : A) • algebraMap B L b := hQ
    rw [aeval_algebraMap_apply] at hQ'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hQ', Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨d, hd1, hd2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors htor
  refine ⟨θ, d, nonZeroDivisors.ne_zero hd2, fun b => ?_⟩
  have := Submodule.mem_annihilator.1 hd1 (Submodule.Quotient.mk b) trivial
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  have h2 : d • b ∈ Algebra.adjoin A {θ} := this
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨Q, hQ⟩ := h2
  exact ⟨Q, by rw [← Algebra.smul_def]; exact hQ.symm⟩

theorem deriv_minpoly_ne {A B : Type} [CommRing A] [IsDomain A] [CharZero A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] {θ : B} (h : IsIntegral A θ) :
    aeval θ (derivative (minpoly A θ)) ≠ 0 := fun h0 => by
  have hn := minpoly.natDegree_pos h
  have h1 : derivative (minpoly A θ) ≠ 0 := fun h2 => by
    have := derivative_eq_zero.1 h2
    omega
  have := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd h h0) h1
  have := natDegree_derivative_lt hn.ne'
  omega

theorem exists_mul_eq {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] {g : B} (hg : g ≠ 0) :
    ∃ (e : A) (h : B), e ≠ 0 ∧ h * g = algebraMap A B e := by
  have := Ideal.comap_ne_bot_of_integral_mem (R := A) hg (Ideal.mem_span_singleton_self g)
    (Algebra.IsIntegral.isIntegral g)
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 he)
  exact ⟨e, h, he0, hh⟩

theorem div_of_pow {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
    {δ G : B} (hδ : δ ≠ 0) (h : ∀ l : ℕ, ∃ G' : B, δ * G ^ l = G' * δ ^ l) : δ ∣ G := by
  let L := FractionRing B
  have hδ' : algebraMap B L δ ≠ 0 := by simpa using hδ
  have : IsAlmostIntegral B (algebraMap B L G / algebraMap B L δ) :=
    ⟨δ, mem_nonZeroDivisors_of_ne_zero hδ, fun l => by
      obtain ⟨G', hG⟩ := h l
      refine ⟨G', ?_⟩
      have := congrArg (algebraMap B L) hG
      simp only [map_mul, map_pow] at this
      rw [Algebra.smul_def, div_pow, ← mul_div_assoc, this, mul_div_cancel_right₀ _ (pow_ne_zero _ hδ')]⟩
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this.isIntegral
  refine ⟨b, IsFractionRing.injective B L ?_⟩
  rw [map_mul, hb, mul_div_cancel₀ _ hδ']
end UnitarySimilitudeShimura.ExtensionOfPoints
end
section
open Filter Topology Set
namespace UnitarySimilitudeShimura.ExtensionOfPoints

theorem entire_poly (D : ℕ) : ∀ (g : ℂ → ℂ) (C : ℝ), Differentiable ℂ g →
    (∀ z, ‖g z‖ ≤ C * (1 + ‖z‖) ^ D) →
    ∃ P : Polynomial ℂ, P.natDegree ≤ D ∧ ∀ z, g z = P.eval z := by
  induction D with
  | zero =>
    intro g C hg hb
    refine ⟨Polynomial.C (g 0), by simp, fun z => ?_⟩
    rw [Polynomial.eval_C]
    refine hg.apply_eq_apply_of_bounded ?_ _ _
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨z, rfl⟩; simpa using hb z⟩
  | succ D ih =>
    intro g C hg hb
    have hd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact hg.differentiableOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    have hC : 0 ≤ C := by have := hb 0; simp at this; exact (norm_nonneg _).trans this
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
    have key : ∀ z, g z = g 0 + z * dslope g 0 z := fun z => by
      have := sub_smul_dslope g 0 z
      simp only [sub_zero, smul_eq_mul] at this
      rw [this]; ring
    obtain ⟨P, hP, hPe⟩ := ih (dslope g 0) (M + 4 * C) hd (fun z => by
      have h1 : 1 ≤ (1 + ‖z‖) ^ D := one_le_pow₀ (by simp)
      by_cases hz : ‖z‖ ≤ 1
      · have := hM z (by simpa using hz)
        nlinarith
      · push Not at hz
        have h2 : ‖z‖ * ‖dslope g 0 z‖ ≤ ‖g z‖ + ‖g 0‖ := by
          rw [← norm_mul]
          have : z * dslope g 0 z = g z - g 0 := by rw [key z]; ring
          rw [this]; exact norm_sub_le _ _
        have h3 := hb z
        have h4 : ‖g 0‖ ≤ C := by simpa using hb 0
        rw [pow_succ] at h3
        set u := (1 + ‖z‖) ^ D
        have h5 : ‖z‖ * ‖dslope g 0 z‖ ≤ ‖z‖ * (4 * C * u) := by
          have : 0 ≤ C * u := by positivity
          have : C ≤ C * u := by nlinarith
          nlinarith
        have := le_of_mul_le_mul_left h5 (by linarith)
        nlinarith)
    refine ⟨Polynomial.C (g 0) + Polynomial.X * P, ?_, fun z => by rw [key z, hPe]; simp⟩
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have := Polynomial.natDegree_X_le (R := ℂ)
    omega

theorem punct_poly (D : ℕ) (C : ℝ) (S : Set ℂ) (hS : S.Finite) : ∀ (g : ℂ → ℂ),
    DifferentiableOn ℂ g Sᶜ → (∀ z ∉ S, ‖g z‖ ≤ C * (1 + ‖z‖) ^ D) →
    ∃ P : Polynomial ℂ, P.natDegree ≤ D ∧ ∀ z ∉ S, g z = P.eval z := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro g hg hb
    obtain ⟨P, h1, h2⟩ := entire_poly D g C (by simpa [differentiableOn_univ] using hg)
      (by simpa using hb)
    exact ⟨P, h1, fun z _ => h2 z⟩
  | @insert s S hs hS ih =>
    intro g hg hb
    have ho : IsOpen Sᶜ := hS.isClosed.isOpen_compl
    have hn : Sᶜ ∈ 𝓝 s := ho.mem_nhds hs
    have hn' : (insert s S)ᶜ ∈ 𝓝[≠] s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z h1 h2
      rintro (h | h)
      · exact h1 h
      · exact h2 h
    have hc : Continuous fun z : ℂ => C * (1 + ‖z‖) ^ D := by fun_prop
    have hlo : (fun z => g z - g s) =o[𝓝[≠] s] fun z => (z - s)⁻¹ := by
      refine Filter.IsBoundedUnder.isLittleO_sub_self_inv ?_
      refine ⟨C * (1 + ‖s‖) ^ D + 1 + ‖g s‖, eventually_map.2 ?_⟩
      have : ∀ᶠ z in 𝓝 s, C * (1 + ‖z‖) ^ D < C * (1 + ‖s‖) ^ D + 1 :=
        hc.continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [hn', mem_nhdsWithin_of_mem_nhds this] with z h1 h2
      exact norm_sub_le_of_le ((hb z h1).trans (le_of_lt h2)) le_rfl
    have hd := Complex.differentiableOn_update_limUnder_insert_of_isLittleO hn' hg hlo
    set g' := Function.update g s (limUnder (𝓝[≠] s) g)
    have hd' : DifferentiableOn ℂ g' Sᶜ := hd.mono (fun z hz => by
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr (by rintro (h' | h'); exacts [h h', hz h']))
    have hne : ∀ z ∉ insert s S, g' z = g z := fun z hz =>
      Function.update_of_ne (fun h => hz (Or.inl h)) _ _
    obtain ⟨P, h1, h2⟩ := ih g' hd' (fun z hz => by
      by_cases h : z = s
      · subst h
        have t1 : Tendsto (fun w => ‖g' w‖) (𝓝[≠] z) (𝓝 ‖g' z‖) :=
          ((hd'.differentiableAt hn).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto t1 (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [hn'] with w hw
        rw [hne w hw]; exact hb w hw
      · have : z ∉ insert s S := by rintro (h' | h'); exacts [h h', hz h']
        rw [hne z this]; exact hb z this)
    exact ⟨P, h1, fun z hz => by rw [← hne z hz, h2 z (fun h => hz (Or.inr h))]⟩

open MvPolynomial in
theorem dense_ne {m : ℕ} (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0) :
    Dense {a : Fin m → ℂ | eval a c ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨a, ha⟩
  by_contra h
  apply hc
  have h0 : (fun a : Fin m → ℂ => eval a c) =ᶠ[𝓝 a] 0 := by
    filter_upwards [hU.mem_nhds ha] with b hb
    by_contra h'
    exact h ⟨b, hb, h'⟩
  have := (AnalyticOnNhd.eval_mvPolynomial c).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ a) h0
  exact MvPolynomial.funext fun x => by simpa using this (mem_univ x)

open MvPolynomial in
theorem totalDegree_le_of_growth {m : ℕ} (D : ℕ) (C : ℝ) (q : MvPolynomial (Fin m) ℂ)
    (hb : ∀ a, ‖eval a q‖ ≤ C * (1 + ‖a‖) ^ D) : q.totalDegree ≤ D := by
  classical
  have hC : 0 ≤ C := by have := hb 0; simp at this; exact (norm_nonneg _).trans this
  have key : ∀ k, D < k → homogeneousComponent k q = 0 := fun k hk => by
    refine MvPolynomial.funext fun a => ?_
    set R : Polynomial ℂ := ∑ d ∈ q.support,
      Polynomial.monomial d.degree (coeff d q * ∏ i, a i ^ d i) with hR
    have h1 : ∀ t, R.eval t = eval (t • a) q := fun t => by
      rw [hR, eval_eq', Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      ring
    obtain ⟨P, hP, hPe⟩ := entire_poly D (fun t => R.eval t) (C * (1 + ‖a‖) ^ D)
      R.differentiable (fun t => by
        rw [h1, mul_assoc, ← mul_pow]
        refine (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
        rw [norm_smul]
        nlinarith [norm_nonneg a, norm_nonneg t])
    have hRP : R = P := Polynomial.funext hPe
    have h2 : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hRP]; omega)
    rw [hR, Polynomial.finsetSum_coeff] at h2
    rw [homogeneousComponent_apply, map_sum, Finset.sum_filter, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h2
    rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    · rfl
  refine Finset.sup_le fun d hd => ?_
  by_contra h
  push Not at h
  have := congrArg (coeff d) (key _ h)
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos (by rfl)] at this
  exact (mem_support_iff.1 hd) (by simpa using this)
end UnitarySimilitudeShimura.ExtensionOfPoints
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ExtensionOfPoints

theorem diff_eval {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    Differentiable ℂ fun a : Fin m → ℂ => eval a q := fun a =>
  (AnalyticOnNhd.eval_mvPolynomial q a (mem_univ a)).differentiableAt

theorem eq_of_dense {m : ℕ} (c c' : MvPolynomial (Fin m) ℂ) (hc' : c' ≠ 0)
    (u v : (Fin m → ℂ) → ℂ) (hu : ContinuousOn u {a | eval a c ≠ 0}) (hv : Continuous v)
    (h : ∀ a, eval a c ≠ 0 → eval a c' ≠ 0 → u a = v a) : ∀ a, eval a c ≠ 0 → u a = v a := by
  have ho : IsOpen {a : Fin m → ℂ | eval a c ≠ 0} := isOpen_ne_fun (diff_eval c).continuous continuous_const
  exact Set.EqOn.of_subset_closure (s := {a | eval a c ≠ 0} ∩ {a | eval a c' ≠ 0})
    (fun a ha => h a ha.1 ha.2) hu hv.continuousOn inter_subset_left
    ((dense_ne c' hc').open_subset_closure_inter ho)

theorem growth_poly (D : ℕ) (m : ℕ) : ∀ (c : MvPolynomial (Fin m) ℂ) (p : (Fin m → ℂ) → ℂ) (C : ℝ),
    c ≠ 0 → DifferentiableOn ℂ p {a | eval a c ≠ 0} →
    (∀ a, eval a c ≠ 0 → ‖p a‖ ≤ C * (1 + ‖a‖) ^ D) →
    ∃ q : MvPolynomial (Fin m) ℂ, ∀ a, eval a c ≠ 0 → p a = eval a q := by
  classical
  induction m with
  | zero =>
    intro c p C _ _ _
    exact ⟨MvPolynomial.C (p 0), fun a _ => by rw [Subsingleton.elim a 0]; simp⟩
  | succ m ih =>
    intro c p C hc hp hb
    set F := finSuccEquiv ℂ m c with hF
    have hF0 : F ≠ 0 := by simpa [hF] using hc
    have hev : ∀ (z : ℂ) (a : Fin m → ℂ), eval (Fin.cons z a : Fin (m + 1) → ℂ) c
        = (F.map (eval a)).eval z := fun z a => eval_eq_eval_mv_eval' a z c
    have hev' : ∀ (z : ℂ) (a : Fin m → ℂ), eval (Fin.cons z a : Fin (m + 1) → ℂ) c
        = eval a (F.eval (MvPolynomial.C z)) := fun z a => by
      rw [hev, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]; simp
    have hinf : {z : ℂ | F.eval (MvPolynomial.C z) ≠ 0}.Infinite := by
      have : {z : ℂ | F.eval (MvPolynomial.C z) = 0}.Finite :=
        (Polynomial.finite_setOf_isRoot hF0).preimage
          (f := (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ)) (C_injective _ _).injOn
      exact this.infinite_compl
    obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (D + 1)
    have hdc : ∀ z : ℂ, Differentiable ℂ fun a : Fin m → ℂ => (Fin.cons z a : Fin (m + 1) → ℂ) :=
      fun z => differentiable_pi.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ]; fun_prop
    have hdc' : ∀ a : Fin m → ℂ, Differentiable ℂ fun z : ℂ => (Fin.cons z a : Fin (m + 1) → ℂ) :=
      fun a => differentiable_pi.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
    have hbd : ∀ (z : ℂ) (a : Fin m → ℂ), eval (Fin.cons z a : Fin (m + 1) → ℂ) c ≠ 0 →
        ‖p (Fin.cons z a)‖ ≤ |C| * ((1 + ‖z‖) ^ D * (1 + ‖a‖) ^ D) := fun z a h => by
      refine (hb _ h).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : ‖(Fin.cons z a : Fin (m + 1) → ℂ)‖ ≤ ‖z‖ + ‖a‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ]; linarith [norm_le_pi_norm a j, norm_nonneg z]
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hq : ∀ z : ℂ, ∃ q : MvPolynomial (Fin m) ℂ, z ∈ s → ∀ a,
        eval a (F.eval (MvPolynomial.C z)) ≠ 0 → p (Fin.cons z a) = eval a q := fun z => by
      by_cases hz : z ∈ s
      · obtain ⟨q, hq⟩ := ih (F.eval (MvPolynomial.C z)) (fun a => p (Fin.cons z a))
          (|C| * (1 + ‖z‖) ^ D) (hs hz)
          (hp.comp (hdc z).differentiableOn fun a ha => by simpa [hev'] using ha)
          (fun a ha => by rw [mul_assoc]; exact hbd z a (by rwa [hev']))
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose q hq using hq
    refine ⟨∑ z ∈ s, rename Fin.succ (q z) * Polynomial.aeval (X 0) (Lagrange.basis s id z), ?_⟩
    refine eq_of_dense c (rename Fin.succ (∏ z ∈ s, F.eval (MvPolynomial.C z))) ?_ _ _
      hp.continuousOn (diff_eval _).continuous ?_
    · rw [Ne, rename_eq_zero_iff_of_injective _ (Fin.succ_injective m), Finset.prod_eq_zero_iff]
      rintro ⟨z, hz, h⟩
      exact hs hz h
    intro b hb1 hb2
    obtain ⟨w, a, rfl⟩ : ∃ w a, b = Fin.cons w a := ⟨b 0, Fin.tail b, by simp⟩
    have hcs : (Fin.cons w a : Fin (m + 1) → ℂ) ∘ Fin.succ = a := by ext; simp
    rw [eval_rename, hcs, map_prod, Finset.prod_ne_zero_iff] at hb2
    obtain ⟨z0, hz0⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hG : F.map (eval a) ≠ 0 := fun h => hb2 z0 hz0 (by rw [← hev', hev, h]; simp)
    obtain ⟨P, hP, hPe⟩ := punct_poly D (|C| * (1 + ‖a‖) ^ D) _ (Polynomial.finite_setOf_isRoot hG)
      (fun z => p (Fin.cons z a))
      (hp.comp (hdc' a).differentiableOn fun z hz => by simpa [hev] using hz)
      (fun z hz => by
        rw [mul_assoc, mul_comm ((1 + ‖a‖) ^ D)]; exact hbd z a (by simpa [hev] using hz))
    rw [hPe w (by simpa [hev] using hb1)]
    have hI := Lagrange.eq_interpolate (s := s) (v := id) (f := P) (Set.injOn_id _)
      (Polynomial.degree_le_natDegree.trans_lt (by rw [hcard]; exact_mod_cast Nat.lt_succ_of_le hP))
    rw [hI, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 : eval (Fin.cons z a : Fin (m + 1) → ℂ) c ≠ 0 := by rw [hev']; exact hb2 z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, eval_rename, hcs, ← hq z hz a (hb2 z hz),
      id, ← hPe z (by simpa [hev] using h1)]
    congr 1
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
    simp

theorem polyGrowth' (m D : ℕ) (c : MvPolynomial (Fin m) ℂ) (p : (Fin m → ℂ) → ℂ) (C : ℝ)
    (hc : c ≠ 0) (hp : DifferentiableOn ℂ p {a | eval a c ≠ 0})
    (hb : ∀ a, eval a c ≠ 0 → ‖p a‖ ≤ C * (1 + ‖a‖) ^ D) :
    ∃ q : MvPolynomial (Fin m) ℂ, q.totalDegree ≤ D ∧ ∀ a, eval a c ≠ 0 → p a = eval a q := by
  obtain ⟨q, hq⟩ := growth_poly D m c p C hc hp hb
  refine ⟨q, totalDegree_le_of_growth D C q fun a => ?_, hq⟩
  have hcl : IsClosed {a : Fin m → ℂ | ‖eval a q‖ ≤ C * (1 + ‖a‖) ^ D} :=
    isClosed_le (diff_eval q).continuous.norm (by fun_prop)
  exact hcl.closure_subset_iff.2 (fun b (h : eval b c ≠ 0) => by
    show ‖eval b q‖ ≤ _
    rw [← hq b h]; exact hb b h) (dense_ne c hc a)
end UnitarySimilitudeShimura.ExtensionOfPoints
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ExtensionOfPoints

def HasPolynomialGrowth₄ {ι E : Type} [SeminormedAddCommGroup E] (π : ι → E) (g : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i, g i ≤ C * (1 + ‖π i‖) ^ D

section
variable {ι E : Type} [SeminormedAddCommGroup E] {π : ι → E} {g h : ι → ℝ}

theorem HasPolynomialGrowth₄.mono (hg : HasPolynomialGrowth₄ π g) (hh : ∀ i, h i ≤ g i) : HasPolynomialGrowth₄ π h :=
  let ⟨C, D, h0, h1⟩ := hg; ⟨C, D, h0, fun i => (hh i).trans (h1 i)⟩

theorem HasPolynomialGrowth₄.const (π : ι → E) (r : ℝ) : HasPolynomialGrowth₄ π fun _ => r :=
  ⟨|r|, 0, abs_nonneg r, fun _ => by simpa using le_abs_self r⟩

theorem HasPolynomialGrowth₄.of_bound (C : ℝ) (D : ℕ) (hb : ∀ i, g i ≤ C * (1 + ‖π i‖) ^ D) : HasPolynomialGrowth₄ π g :=
  ⟨|C|, D, abs_nonneg C, fun i => (hb i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem HasPolynomialGrowth₄.add (hg : HasPolynomialGrowth₄ π g) (hh : HasPolynomialGrowth₄ π h) : HasPolynomialGrowth₄ π fun i => g i + h i := by
  obtain ⟨C, D, h0, h1⟩ := hg
  obtain ⟨C', D', h0', h1'⟩ := hh
  refine ⟨C + C', D + D', by positivity, fun i => ?_⟩
  have a1 : (1 + ‖π i‖) ^ D ≤ (1 + ‖π i‖) ^ (D + D') := pow_le_pow_right₀ (by simp) (by omega)
  have a2 : (1 + ‖π i‖) ^ D' ≤ (1 + ‖π i‖) ^ (D + D') := pow_le_pow_right₀ (by simp) (by omega)
  nlinarith [h1 i, h1' i, mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left a2 h0']

theorem HasPolynomialGrowth₄.mul (hg : HasPolynomialGrowth₄ π g) (hh : HasPolynomialGrowth₄ π h) (hp : ∀ i, 0 ≤ h i) : HasPolynomialGrowth₄ π fun i => g i * h i := by
  obtain ⟨C, D, h0, h1⟩ := hg
  obtain ⟨C', D', h0', h1'⟩ := hh
  refine ⟨C * C', D + D', by positivity, fun i => ?_⟩
  refine (mul_le_mul (h1 i) (h1' i) (hp i) (by positivity)).trans (le_of_eq (by ring))

theorem HasPolynomialGrowth₄.pow (hg : HasPolynomialGrowth₄ π g) (hp : ∀ i, 0 ≤ g i) (n : ℕ) : HasPolynomialGrowth₄ π fun i => g i ^ n := by
  induction n with
  | zero => simpa using HasPolynomialGrowth₄.const π 1
  | succ n ih => simpa [pow_succ] using ih.mul hg hp

theorem HasPolynomialGrowth₄.sum {κ : Type} (s : Finset κ) (g : κ → ι → ℝ) (hg : ∀ k ∈ s, HasPolynomialGrowth₄ π (g k)) :
    HasPolynomialGrowth₄ π fun i => ∑ k ∈ s, g k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPolynomialGrowth₄.const π 0
  | insert k s hk ih =>
    simpa [Finset.sum_insert hk] using
      (hg k (by simp)).add (ih fun k hk => hg k (by simp [hk]))
end

theorem HasPolynomialGrowth₄.eval {ι : Type} {m : ℕ} (π : ι → Fin m → ℂ) (q : MvPolynomial (Fin m) ℂ) :
    HasPolynomialGrowth₄ π fun i => ‖eval (π i) q‖ := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using HasPolynomialGrowth₄.const π ‖a‖
  | add p q hp hq => exact (hp.add hq).mono fun i => by rw [map_add]; exact norm_add_le _ _
  | mul_X p j hp =>
    have : HasPolynomialGrowth₄ π fun i => ‖π i j‖ := ⟨1, 1, zero_le_one, fun i => by
      linarith [norm_le_pi_norm (π i) j]⟩
    exact (hp.mul this fun _ => norm_nonneg _).mono fun i => by simp

theorem root_le (p : Polynomial ℂ) (hp : p.Monic) (t : ℂ) (ht : p.eval t = 0) :
    ‖t‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero ht
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at h
  have h2 : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊)
      ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  have h3 := h.le.trans (add_le_add_left h2 1)
  have h4 := NNReal.coe_le_coe.2 h3
  push_cast at h4
  linarith

theorem HasPolynomialGrowth₄.root {ι : Type} {m : ℕ} (π : ι → Fin m → ℂ) (P : Polynomial (MvPolynomial (Fin m) ℂ))
    (hP : P.Monic) (t : ι → ℂ) (ht : ∀ i, (P.map (MvPolynomial.eval (π i))).eval (t i) = 0) :
    HasPolynomialGrowth₄ π fun i => ‖t i‖ := by
  refine ((HasPolynomialGrowth₄.const π 1).add (HasPolynomialGrowth₄.sum (Finset.range P.natDegree) _
    fun k _ => HasPolynomialGrowth₄.eval π (P.coeff k))).mono fun i => ?_
  simpa [hP.natDegree_map] using root_le _ (hP.map _) _ (ht i)

theorem contDiff_eval_map_eval {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) :
    ContDiff ℂ 1 fun u : (Fin m → ℂ) × ℂ => (P.map (eval u.1)).eval u.2 := by
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (by fun_prop)
  have : ContDiff ℂ 1 fun a : Fin m → ℂ => eval a (P.coeff i) :=
    (AnalyticOnNhd.eval_mvPolynomial (P.coeff i)).contDiff
  exact this.comp contDiff_fst

theorem local_root {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) (a : Fin m → ℂ) (t : ℂ)
    (h0 : (P.map (eval a)).eval t = 0) (h1 : (P.map (eval a)).derivative.eval t ≠ 0) :
    ∃ τ : (Fin m → ℂ) → ℂ, τ a = t ∧
      ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ τ b ∧ (P.map (eval b)).eval (τ b) = 0 := by
  set f := fun u : (Fin m → ℂ) × ℂ => (P.map (eval u.1)).eval u.2 with hf
  have cd : ContDiffAt ℂ 1 f (a, t) := (contDiff_eval_map_eval P).contDiffAt
  have hi : (fderiv ℂ f (a, t) ∘L ContinuousLinearMap.inr ℂ (Fin m → ℂ) ℂ).IsInvertible := by
    have e1 : HasFDerivAt (fun z : ℂ => f (a, z))
        (fderiv ℂ f (a, t) ∘L ContinuousLinearMap.inr ℂ (Fin m → ℂ) ℂ) t :=
      (cd.differentiableAt one_ne_zero).hasFDerivAt.comp t (hasFDerivAt_prodMk_right a t)
    have e2 := ((P.map (eval a)).hasDerivAt t).hasFDerivAt
    rw [e1.unique e2]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1), by ext; simp⟩
  refine ⟨cd.implicitFunction one_ne_zero hi, cd.implicitFunction_apply_self _ _, ?_⟩
  have e3 := (cd.contDiffAt_implicitFunction one_ne_zero hi).eventually (by simp)
  filter_upwards [e3, cd.eventually_apply_implicitFunction one_ne_zero hi] with b hb1 hb2
  exact ⟨hb1.differentiableAt one_ne_zero, hb2.trans h0⟩
end UnitarySimilitudeShimura.ExtensionOfPoints
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ExtensionOfPoints

theorem card_roots_simple (p : Polynomial ℂ) (hp : p ≠ 0)
    (h : ∀ t, p.eval t = 0 → p.derivative.eval t ≠ 0) : p.roots.toFinset.card = p.natDegree := by
  classical
  rw [Multiset.toFinset_card_of_nodup, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  rw [Multiset.nodup_iff_count_le_one]
  intro t
  rw [Polynomial.count_roots]
  by_contra h1
  push Not at h1
  obtain ⟨h2, h3⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).1 h1
  exact h t h2 h3

section
variable {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) (hP : P.Monic)
  (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0)
  (hsep : ∀ a, eval a c ≠ 0 → ∀ t, (P.map (eval a)).eval t = 0 →
    (P.map (eval a)).derivative.eval t ≠ 0)
  (F : (Fin m → ℂ) → ℂ → ℂ) (C : ℝ) (D : ℕ)
  (hF : ∀ a t, eval a c ≠ 0 → (P.map (eval a)).eval t = 0 → ‖F a t‖ ≤ C * (1 + ‖a‖) ^ D)
  (hol : ∀ (U : Set (Fin m → ℂ)) (τ : (Fin m → ℂ) → ℂ), IsOpen U → (∀ a ∈ U, eval a c ≠ 0) →
    (∀ a ∈ U, (P.map (eval a)).eval (τ a) = 0) → DifferentiableOn ℂ τ U →
    DifferentiableOn ℂ (fun a => F a (τ a)) U)
include hP hsep hol

theorem diff_sum (j : ℕ) : DifferentiableOn ℂ
    (fun a => ∑ t ∈ (P.map (eval a)).roots.toFinset, F a t * t ^ j) {a | eval a c ≠ 0} := by
  classical
  intro a ha
  refine DifferentiableAt.differentiableWithinAt ?_
  have ho : IsOpen {a : Fin m → ℂ | eval a c ≠ 0} :=
    isOpen_ne_fun (diff_eval c).continuous continuous_const
  have hne : ∀ b, P.map (eval b) ≠ 0 := fun b => (hP.map _).ne_zero
  have hmem : ∀ b t, t ∈ (P.map (eval b)).roots.toFinset ↔ (P.map (eval b)).eval t = 0 :=
    fun b t => by simp [hne b]
  set R := (P.map (eval a)).roots.toFinset with hR
  have : ∀ t, ∃ τ : (Fin m → ℂ) → ℂ, t ∈ R → τ a = t ∧
      ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ τ b ∧ (P.map (eval b)).eval (τ b) = 0 := fun t => by
    by_cases ht : t ∈ R
    · obtain ⟨τ, h⟩ := local_root P a t ((hmem a t).1 ht) (hsep a ha t ((hmem a t).1 ht))
      exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose τ hτ using this
  have hd : ∀ t ∈ R, DifferentiableAt ℂ (τ t) a := fun t ht => (hτ t ht).2.self_of_nhds.1
  have e1 : ∀ᶠ b in 𝓝 a, ∀ t ∈ R, (P.map (eval b)).eval (τ t b) = 0 :=
    (eventually_all_finset R).2 fun t ht => (hτ t ht).2.mono fun _ h => h.2
  have e2 : ∀ᶠ b in 𝓝 a, ∀ t ∈ R, ∀ t' ∈ R, t ≠ t' → τ t b ≠ τ t' b :=
    (eventually_all_finset R).2 fun t ht => (eventually_all_finset R).2 fun t' ht' => by
      by_cases h : t = t'
      · simp [h]
      · have := ((hd t ht).continuousAt.sub (hd t' ht').continuousAt).eventually_ne
          (y := 0) (by rw [Pi.sub_apply, (hτ t ht).1, (hτ t' ht').1]; exact sub_ne_zero.2 h)
        exact this.mono fun b hb _ => sub_ne_zero.1 hb
  have e3 : (fun b => ∑ t ∈ (P.map (eval b)).roots.toFinset, F b t * t ^ j) =ᶠ[𝓝 a]
      fun b => ∑ t ∈ R, F b (τ t b) * τ t b ^ j := by
    filter_upwards [e1, e2, ho.mem_nhds ha] with b h1 h2 h3
    have hinj : Set.InjOn (fun t => τ t b) R := fun t ht t' ht' h => by
      by_contra h'; exact h2 t ht t' ht' h' h
    have : R.image (fun t => τ t b) = (P.map (eval b)).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
        exact (hmem b _).2 (h1 t ht)
      · rw [Finset.card_image_of_injOn hinj, hR, card_roots_simple _ (hne a) (hsep a ha),
          card_roots_simple _ (hne b) (hsep b h3), hP.natDegree_map, hP.natDegree_map]
    rw [← this, Finset.sum_image hinj]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e3
  refine DifferentiableAt.fun_sum fun t ht => DifferentiableAt.mul ?_ ((hd t ht).pow j)
  obtain ⟨U, hU1, hU2, hU3⟩ := eventually_nhds_iff.1 ((hτ t ht).2.and (ho.mem_nhds ha))
  exact (hol U (τ t) hU2 (fun b hb => (hU1 b hb).2) (fun b hb => (hU1 b hb).1.2)
    (fun b hb => (hU1 b hb).1.1.differentiableWithinAt)).differentiableAt (hU2.mem_nhds hU3)

include hc hF
theorem sum_poly (j : ℕ) : ∃ Q : MvPolynomial (Fin m) ℂ, ∀ a, eval a c ≠ 0 →
    ∑ t ∈ (P.map (eval a)).roots.toFinset, F a t * t ^ j = eval a Q := by
  classical
  let ι := {u : (Fin m → ℂ) × ℂ // eval u.1 c ≠ 0 ∧ (P.map (eval u.1)).eval u.2 = 0}
  let π : ι → Fin m → ℂ := fun u => u.1.1
  have h1 : HasPolynomialGrowth₄ π fun u => ‖F u.1.1 u.1.2‖ := HasPolynomialGrowth₄.of_bound C D fun u => hF _ _ u.2.1 u.2.2
  have h2 : HasPolynomialGrowth₄ π fun u => ‖u.1.2‖ := HasPolynomialGrowth₄.root π P hP _ fun u => u.2.2
  obtain ⟨C', D', h0, hb⟩ := h1.mul (h2.pow (fun _ => norm_nonneg _) j) (fun _ => by positivity)
  refine growth_poly D' m c _ (P.natDegree * C') hc (diff_sum P hP c hsep F hol j) fun a ha => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C' * (1 + ‖a‖) ^ D')
    fun t ht => ?_).trans ?_)
  · have ht' : (P.map (eval a)).eval t = 0 := by simpa [(hP.map _).ne_zero] using ht
    simpa using hb ⟨(a, t), ha, ht'⟩
  · rw [card_roots_simple _ (hP.map _).ne_zero (hsep a ha), hP.natDegree_map, nsmul_eq_mul, mul_assoc]

theorem interp : ∃ G : Polynomial (MvPolynomial (Fin m) ℂ), ∀ a, eval a c ≠ 0 → ∀ u,
    (P.map (eval a)).eval u = 0 →
    (G.map (eval a)).eval u = F a u * (P.map (eval a)).derivative.eval u := by
  classical
  choose Q hQ using sum_poly P hP c hc hsep F C D hF hol
  set n := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range n, ∑ k ∈ Finset.range i,
    Polynomial.C (P.coeff i * Q (i - 1 - k)) * Polynomial.X ^ k, fun a ha u hu => ?_⟩
  set p := P.map (eval a) with hp
  have hpn : p ≠ 0 := (hP.map _).ne_zero
  have hpe : ∀ t, p.eval t = ∑ i ∈ Finset.range n, p.coeff i * t ^ i := fun t => by
    rw [Polynomial.eval_eq_sum_range, hp, hP.natDegree_map]
  set Δ : ℂ → ℂ := fun t => ∑ i ∈ Finset.range n, p.coeff i *
    ∑ k ∈ Finset.range i, u ^ k * t ^ (i - 1 - k) with hΔ
  have h1 : ∀ t, Δ t * (u - t) = p.eval u - p.eval t := fun t => by
    rw [hpe, hpe, hΔ, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  have h2 : Δ u = p.derivative.eval u := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n
      (by rw [hp, hP.natDegree_map]; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [geom_sum₂_self, mul_assoc]
  have h3 : ∑ t ∈ p.roots.toFinset, F a t * Δ t = F a u * Δ u := by
    refine Finset.sum_eq_single_of_mem u (by simpa [hpn] using hu) fun t ht htu => ?_
    have ht' : p.eval t = 0 := by simpa [hpn] using ht
    have := h1 t
    rw [hu, ht', sub_zero, mul_eq_zero, sub_eq_zero] at this
    rw [this.resolve_right (Ne.symm htu), mul_zero]
  rw [← h2, ← h3]
  simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, ← hQ _ a ha, hΔ, Finset.mul_sum,
    Finset.sum_mul, ← hp]
  rw [Finset.sum_comm (s := p.roots.toFinset)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := p.roots.toFinset)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  rw [hp, Polynomial.coeff_map]; ring
end
end UnitarySimilitudeShimura.ExtensionOfPoints
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ExtensionOfPoints
section
variable {m : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra (MvPolynomial (Fin m) ℂ) B]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) B]

noncomputable def pt (m : ℕ) {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra (MvPolynomial (Fin m) ℂ) B] (y : B →ₐ[ℂ] ℂ) : Fin m → ℂ :=
  fun i => y (algebraMap (MvPolynomial (Fin m) ℂ) B (X i))

theorem pt_eval (y : B →ₐ[ℂ] ℂ) (r : MvPolynomial (Fin m) ℂ) :
    y (algebraMap _ B r) = eval (pt m y) r := by
  have : y.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) B) = aeval (pt m y) := by
    ext i; simp [pt]
  exact DFunLike.congr_fun this r

theorem pt_aeval (y : B →ₐ[ℂ] ℂ) (θ : B) (Q : Polynomial (MvPolynomial (Fin m) ℂ)) :
    y (Polynomial.aeval θ Q) = (Q.map (eval (pt m y))).eval (y θ) := by
  rw [Polynomial.aeval_def, Polynomial.eval_map, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun r => pt_eval y r

variable [IsDomain B] [FaithfulSMul (MvPolynomial (Fin m) ℂ) B]
  [Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) B]

theorem exists_pt (θ : B) (a : Fin m → ℂ) (t : ℂ)
    (ht : ((minpoly (MvPolynomial (Fin m) ℂ) θ).map (eval a)).eval t = 0) :
    ∃ y : B →ₐ[ℂ] ℂ, pt m y = a ∧ y θ = t := by
  let ψ : Polynomial (MvPolynomial (Fin m) ℂ) →ₐ[ℂ] ℂ :=
    Polynomial.eval₂AlgHom (aeval a) t fun _ => Commute.all _ _
  have hψ : ∀ Q, ψ Q = (Q.map (eval a)).eval t := fun Q => by
    rw [Polynomial.eval_map]; rfl
  let φ : Polynomial (MvPolynomial (Fin m) ℂ) →ₐ[ℂ] B := (Polynomial.aeval θ).restrictScalars ℂ
  obtain ⟨y, hy⟩ := ext_hom φ (by
      refine RingHom.IsIntegral.tower_top Polynomial.C _ ?_
      have : φ.toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin m) ℂ) B :=
        RingHom.ext fun r => by simp [φ]
      rw [this]
      exact Algebra.IsIntegral.isIntegral) ψ (fun Q hQ => by
      obtain ⟨R, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral θ) hQ
      rw [map_mul, hψ, ht, zero_mul])
  refine ⟨y, funext fun i => ?_, ?_⟩
  · simpa [φ, hψ, pt] using hy (Polynomial.C (X i))
  · simpa [φ, hψ] using hy Polynomial.X

theorem eq_zero_of_pts (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0) (g : B)
    (hg : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 → y g = 0) : g = 0 := by
  by_contra h0
  obtain ⟨e, h, he, hh⟩ := exists_mul_eq (A := MvPolynomial (Fin m) ℂ) h0
  obtain ⟨a, ha⟩ := (dense_ne (c * e) (mul_ne_zero hc he)).nonempty
  obtain ⟨y, hy⟩ := ext_hom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) B)
    Algebra.IsIntegral.isIntegral (aeval a) (fun r hr => by
      rw [((FaithfulSMul.algebraMap_eq_zero_iff _ B).1 hr : r = 0), map_zero])
  have hp : pt m y = a := funext fun i => by simpa [pt] using hy (X i)
  simp only [mem_ofPred_eq, map_mul, ne_eq, mul_eq_zero, not_or] at ha
  apply ha.2
  rw [← hp, ← pt_eval, ← hh, map_mul, hg y (hp ▸ ha.1), mul_zero]

theorem differentiableOn_eval_map_eval (Q : Polynomial (MvPolynomial (Fin m) ℂ)) {U : Set (Fin m → ℂ)}
    {τ : (Fin m → ℂ) → ℂ} (h : DifferentiableOn ℂ τ U) :
    DifferentiableOn ℂ (fun a => (Q.map (eval a)).eval (τ a)) U :=
  ((contDiff_eval_map_eval Q).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk h)

theorem key_interp (θ : B) (d c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0)
    (hdc : ∀ a, eval a c ≠ 0 → eval a d ≠ 0)
    (hd : ∀ b, ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), algebraMap _ B d * b = Polynomial.aeval θ Q)
    (hδ : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 →
      y (Polynomial.aeval θ (minpoly (MvPolynomial (Fin m) ℂ) θ).derivative) ≠ 0)
    (f : (B →ₐ[ℂ] ℂ) → ℂ) (C : ℝ) (D : ℕ) (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖pt m y‖) ^ D)
    (hol : ∀ (U : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U →
      (∀ a ∈ U, pt m (s a) = a) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) →
      DifferentiableOn ℂ (fun a => f (s a)) U) :
    ∃ G : B, ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 →
      y G = f y * y (Polynomial.aeval θ (minpoly (MvPolynomial (Fin m) ℂ) θ).derivative) := by
  classical
  set P := minpoly (MvPolynomial (Fin m) ℂ) θ with hP
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  choose Q hQ using hd
  have hval : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 → ∀ b,
      y b = ((Q b).map (eval (pt m y))).eval (y θ) / eval (pt m y) d := fun y hy b => by
    rw [← pt_aeval, ← hQ, map_mul, pt_eval, mul_div_cancel_left₀ _ (hdc _ hy)]
  by_cases hne : IsEmpty (B →ₐ[ℂ] ℂ)
  · exact ⟨0, fun y => hne.elim y⟩
  obtain ⟨y0⟩ := not_isEmpty_iff.1 hne
  have : ∀ a t, ∃ y : B →ₐ[ℂ] ℂ, (P.map (eval a)).eval t = 0 → pt m y = a ∧ y θ = t := fun a t => by
    by_cases h : (P.map (eval a)).eval t = 0
    · obtain ⟨y, hy⟩ := exists_pt θ a t h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y0, fun h' => absurd h' h⟩
  choose Y hY using this
  obtain ⟨G, hG⟩ := interp P hPm c hc (fun a ha t ht => by
      have := hδ (Y a t) (by rwa [(hY a t ht).1])
      rwa [pt_aeval, (hY a t ht).1, (hY a t ht).2, ← Polynomial.derivative_map] at this)
    (fun a t => f (Y a t)) C D (fun a t _ ht => by simpa [(hY a t ht).1] using hb (Y a t))
    (fun U τ hU h1 h2 h3 => hol U (fun a => Y a (τ a)) hU (fun a ha => (hY a _ (h2 a ha)).1)
      fun b => by
        refine ((differentiableOn_eval_map_eval (Q b) h3).mul ((diff_eval d).differentiableOn.inv
          fun a ha => hdc a (h1 a ha))).congr fun a ha => ?_
        have h4 := hY a _ (h2 a ha)
        rw [hval _ (by rw [h4.1]; exact h1 a ha), h4.1, h4.2]; rfl)
  refine ⟨Polynomial.aeval θ G, fun y hy => ?_⟩
  have hr : (P.map (eval (pt m y))).eval (y θ) = 0 := by
    rw [← pt_aeval, hP, minpoly.aeval, map_zero]
  have h4 := hY _ _ hr
  have h5 : Y (pt m y) (y θ) = y := AlgHom.ext fun b => by
    rw [hval _ (by rwa [h4.1]), h4.1, h4.2, ← hval y hy]
  rw [pt_aeval, hG _ hy _ hr, h5, pt_aeval, Polynomial.derivative_map]
end

theorem holReg' {m : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra (MvPolynomial (Fin m) ℂ) B]
    [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) B] [IsDomain B] [IsIntegrallyClosed B]
    [FaithfulSMul (MvPolynomial (Fin m) ℂ) B] [Module.Finite (MvPolynomial (Fin m) ℂ) B]
    (f : (B →ₐ[ℂ] ℂ) → ℂ) (C : ℝ) (D : ℕ) (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖pt m y‖) ^ D)
    (hol : ∀ (U : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U →
      (∀ a ∈ U, pt m (s a) = a) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) →
      DifferentiableOn ℂ (fun a => f (s a)) U) :
    ∃ (b : B) (c : MvPolynomial (Fin m) ℂ), c ≠ 0 ∧
      ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 → f y = y b := by
  obtain ⟨θ, d, hd0, hd⟩ := prim (MvPolynomial (Fin m) ℂ) B
  have hδ0 := deriv_minpoly_ne (A := MvPolynomial (Fin m) ℂ) (Algebra.IsIntegral.isIntegral θ)
  obtain ⟨e, h, he, hh⟩ := exists_mul_eq (A := MvPolynomial (Fin m) ℂ) hδ0
  have hc := mul_ne_zero hd0 he
  have hδ : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) (d * e) ≠ 0 →
      y (Polynomial.aeval θ (minpoly (MvPolynomial (Fin m) ℂ) θ).derivative) ≠ 0 := fun y hy h0 =>
    hy (by rw [map_mul, ← pt_eval y e, ← hh, map_mul, h0, mul_zero, mul_zero])
  have key := fun l : ℕ => key_interp θ d (d * e) hc
    (fun a ha h0 => ha (by rw [map_mul, h0, zero_mul])) hd hδ (fun y => f y ^ l) (C ^ l) (D * l)
    (fun y => by
      rw [norm_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb y) l)
    (fun U s h1 h2 h3 => (hol U s h1 h2 h3).pow l)
  choose G hG using key
  have : IsNoetherianRing B := IsNoetherianRing.of_finite (MvPolynomial (Fin m) ℂ) B
  obtain ⟨b, hb⟩ := div_of_pow (G := G 1) hδ0 fun l => ⟨G l, by
    rw [← sub_eq_zero]
    refine eq_zero_of_pts (d * e) hc _ fun y hy => ?_
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, hG _ y hy, hG _ y hy]; ring⟩
  refine ⟨b, d * e, hc, fun y hy => ?_⟩
  have h1 := hG 1 y hy
  rw [hb, map_mul, pow_one, mul_comm] at h1
  exact (mul_right_cancel₀ (hδ y hy) h1).symm
end UnitarySimilitudeShimura.ExtensionOfPoints
end
