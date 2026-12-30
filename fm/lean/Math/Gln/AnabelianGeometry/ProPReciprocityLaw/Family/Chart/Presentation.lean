import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Nakayama

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Charts
open MvPolynomial

variable {S k σ : Type} [CommRing S] [Field k] {π : S →+* k}

theorem exists_sum_eq_of_eval_eq_zero [Fintype σ] {x : σ → k} {f : MvPolynomial σ k}
    (h : eval x f = 0) : ∃ w : σ → MvPolynomial σ k, ∑ i, w i * (X i - C (x i)) = f := by
  let J := Ideal.span (Set.range fun i => X i - C (x i))
  have e : Ideal.Quotient.mk J = (Ideal.Quotient.mk J).comp (C.comp (eval x)) :=
    ringHom_ext (by simp) fun i => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, by simp⟩)
  refine Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq_zero_iff_mem (I := J).1 ?_)
  simpa [h] using RingHom.congr_fun e f

theorem exists_finset_of_tangent [IsAlgClosed k] [Fintype σ] {I : Ideal (MvPolynomial σ k)}
    (h : ∀ x : σ → k, (∀ f ∈ I, eval x f = 0) → ∀ q : σ → k,
      (∀ f ∈ I, ∑ i, eval x (pderiv i f) * q i = 0) → q = 0) :
    ∃ Z : Finset (σ → k), ∀ f, f ∈ I ↔ ∀ x ∈ Z, eval x f = 0 := by
  classical
  have key (x : σ → k) : ∃ d, eval x d ≠ 0 ∧
      ∀ f, ((∀ f ∈ I, eval x f = 0) → eval x f = 0) → d * f ∈ I := by
    by_cases! hx : ∀ f ∈ I, eval x f = 0
    · obtain ⟨d, hd, hI⟩ := exists_smul_single_mem (π := eval x)
        (Submodule.comap (Fintype.linearCombination _ fun i => X i - C (x i)) I)
        fun q hq => h x hx q fun f hf => by
          obtain ⟨w, rfl⟩ := exists_sum_eq_of_eval_eq_zero (hx f hf)
          simpa [Pi.single_apply, apply_ite] using hq w hf
      refine ⟨d, hd, fun f hf => ?_⟩
      obtain ⟨w, rfl⟩ := exists_sum_eq_of_eval_eq_zero (hf hx)
      rw [Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      rw [mul_left_comm]
      exact I.mul_mem_left _ (by simpa using hI i)
    · obtain ⟨d, hI, hd⟩ := hx
      exact ⟨d, hd, fun f _ => I.mul_mem_right f hI⟩
  choose d hd hI using key
  have htop : Ideal.span (Set.range d) = ⊤ :=
    eq_top_of_forall_exists_eval_ne_zero fun x => ⟨_, Ideal.subset_span ⟨x, rfl⟩, hd x⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1
    ((Ideal.eq_top_iff_one _).1 htop)
  refine ⟨{x ∈ c.support | ∀ f ∈ I, eval x f = 0}, fun f =>
    ⟨fun hf x hx => (Finset.mem_filter.1 hx).2 f hf, fun hf => ?_⟩⟩
  rw [← one_mul f, ← hc, Finsupp.sum, Finset.sum_mul]
  refine sum_mem fun x hx => ?_
  rw [mul_assoc]
  exact I.mul_mem_left _ (hI x f fun h => hf x (Finset.mem_filter.2 ⟨hx, h⟩))

theorem exists_injOn_eval [Infinite k] [Fintype σ] (Z : Finset (σ → k)) :
    ∃ a : MvPolynomial σ k, Set.InjOn (eval · a) Z := by
  classical
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
    (fun z : Z.offDiag => z.1.1 - z.1.2) fun z => sub_ne_zero.2 (Finset.mem_offDiag.1 z.2).2.2
  refine ⟨∑ i, X i * C (φ (Pi.single i 1)), fun x hx y hy e => by_contra fun hne => ?_⟩
  refine hφ ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hne⟩⟩ (?_ : φ (x - y) = 0)
  rw [map_sub, sub_eq_zero, pi_eq_sum_univ' x, pi_eq_sum_univ' y]
  simpa using e

theorem eval₂_polynomial_aeval (x : σ → k) (a : MvPolynomial σ S) (A : Polynomial S) :
    eval₂ π x (Polynomial.aeval a A) = A.eval₂ π (eval₂ π x a) := by
  rw [Polynomial.aeval_def, ← coe_eval₂Hom, Polynomial.hom_eval₂]
  congr 1
  ext
  simp

theorem exists_eq_C_of_separable {A : Polynomial S} (hA : A.Monic) (h : (A.map π).Separable) :
    ∃ d, π d ≠ 0 ∧ ∃ u w, u * A + w * A.derivative = Polynomial.C d := by
  obtain ⟨u, w, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant A A.derivative
    (m := (A.map π).natDegree) (n := (A.map π).derivative.natDegree + (A.derivative.natDegree + 1))
    (hA.natDegree_map π).ge (by omega) (by omega)
  refine ⟨_, ?_, u, w, by rw [mul_comm u, mul_comm w, e]⟩
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, (hA.map π).coeff_natDegree, one_pow,
    one_mul]
  exact Polynomial.resultant_ne_zero _ _ h

variable {I : Ideal (MvPolynomial σ S)} {Z : Finset (σ → k)} {a : MvPolynomial σ S}

theorem IsFiniteAt.exists_polynomial (hI : IsFiniteAt π (I.restrictScalars S))
    (hZ : ∀ f, f ∈ I.map (map π) ↔ ∀ x ∈ Z, eval x f = 0) (ha : Set.InjOn (eval₂ π · a) Z)
    {τ : Type} [Finite τ] (f : τ → MvPolynomial σ S) : ∃ d, π d ≠ 0 ∧
      ∀ i, ∃ P : Polynomial S, P.degree < Z.card ∧ C d * f i - Polynomial.aeval a P ∈ I := by
  classical
  let N := (Polynomial.degreeLT S Z.card).map (Polynomial.aeval a).toLinearMap ⊔ I.restrictScalars S
  have hk (f : MvPolynomial σ k) : f ∈ specialise π N := by
    let L := Lagrange.interpolate Z (eval₂ π · a) (eval · f)
    rw [← sub_add_cancel f (Polynomial.aeval (map π a) L)]
    refine add_mem (mem_specialise_of_mem_map le_sup_right ((hZ _).2 fun x hx => ?_)) ?_
    · rw [map_sub, sub_eq_zero, eq_comm, ← eval₂_id, eval₂_polynomial_aeval, eval₂_id, eval_map]
      exact Lagrange.eval_interpolate_at_node _ ha hx
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      refine sum_mem fun n hn => ?_
      simp only [← Algebra.smul_def, ← map_pow]
      refine Submodule.smul_mem _ _ (map_mem_specialise (Submodule.mem_sup_left
        ⟨Polynomial.X ^ n, Polynomial.mem_degreeLT.2 ?_, by simp⟩))
      exact ((Polynomial.degree_X_pow_le n).trans (Polynomial.le_degree_of_mem_supp n hn)).trans_lt
        (Lagrange.degree_interpolate_lt _ ha)
  obtain ⟨d, hd, h⟩ := exists_common_denominator fun i =>
    (hI.mono le_sup_right).mem_saturation_of_specialise hk (f i)
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨_, ⟨P, hP, rfl⟩, n, hn, e⟩ := Submodule.mem_sup.1 (h i)
  exact ⟨P, Polynomial.mem_degreeLT.1 hP, by simpa [← smul_eq_C_mul, ← e] using hn⟩

theorem IsFiniteAt.exists_monic (hI : IsFiniteAt π (I.restrictScalars S))
    (hZ : ∀ f, f ∈ I.map (map π) ↔ ∀ x ∈ Z, eval x f = 0) (ha : Set.InjOn (eval₂ π · a) Z) :
    ∃ (b : MvPolynomial σ S) (d : S) (A : Polynomial S), Set.InjOn (eval₂ π · b) Z ∧ π d ≠ 0 ∧
      A.Monic ∧ (A.map π).Separable ∧ Polynomial.aeval b A * C d ∈ I := by
  obtain ⟨d, hd, h⟩ := hI.exists_polynomial hZ ha fun _ : Unit => a ^ Z.card
  obtain ⟨P, hP, h⟩ := h ()
  have hd0 : d ≠ 0 := fun e => by simp [e] at hd
  obtain ⟨Q, hdeg, rfl, hQ⟩ : ∃ Q : Polynomial S, Q.degree = Z.card ∧ Q.leadingCoeff = d ∧
      Polynomial.aeval a Q ∈ I := by
    have e := Polynomial.degree_monomial Z.card hd0
    rw [← e] at hP
    exact ⟨_, (Polynomial.degree_sub_eq_left_of_degree_lt hP).trans e,
      by simp [Polynomial.leadingCoeff_sub_of_degree_lt hP], by simpa using h⟩
  have hA := Polynomial.monic_integralNormalization (Polynomial.leadingCoeff_ne_zero.1 hd0)
  have hb : Set.InjOn (eval₂ π · (C Q.leadingCoeff * a)) Z :=
    fun x hx y hy e => ha hx hy (by simpa [hd] using e)
  have hroot : Polynomial.aeval (C Q.leadingCoeff * a) Q.integralNormalization *
      C Q.leadingCoeff ∈ I := by
    have e := Polynomial.scaleRoots_eval₂_mul (p := Q) C a Q.leadingCoeff
    rw [← Polynomial.integralNormalization_mul_C_leadingCoeff, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at e
    rw [Polynomial.aeval_def, algebraMap_eq, e]
    exact I.mul_mem_left _ hQ
  refine ⟨_, _, _, hb, hd, hA, ?_, hroot⟩
  have hdeg' : (Q.integralNormalization.map π).degree = Z.card := by
    rw [hA.degree_map, Polynomial.degree_integralNormalization, hdeg]
  have e : Q.integralNormalization.map π = Lagrange.nodal Z (eval₂ π · (C Q.leadingCoeff * a)) := by
    refine Polynomial.eq_of_degree_le_of_eval_index_eq Z hb hdeg'.le
      (by rw [hdeg', Lagrange.degree_nodal]) (Eq.trans (hA.map π) Lagrange.nodal_monic.symm)
      fun x hx => ?_
    rw [Lagrange.eval_nodal_at_node (v := (eval₂ π · (C Q.leadingCoeff * a))) hx]
    have := (hZ _).1 (Ideal.mem_map_of_mem _ hroot) x hx
    rwa [eval_map, eval₂_mul, eval₂_C, mul_eq_zero_iff_right hd, eval₂_polynomial_aeval,
      ← Polynomial.eval_map] at this
  rw [e]
  exact Polynomial.separable_prod_X_sub_C_iff'.2 fun x hx y hy => hb hx hy

end MainClauses.AnabelianReciprocity.ProP.Family.Charts
