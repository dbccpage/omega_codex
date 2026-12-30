import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Density
open Filter Topology Polynomial

section algebra
variable {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra.FiniteType k B]

theorem exists_ker_eq (I : Ideal B) [I.IsMaximal] : ∃ t : B →ₐ[k] k, RingHom.ker t = I := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ I)
  refine ⟨(IsAlgClosed.lift : B ⧸ I →ₐ[k] k).comp (Ideal.Quotient.mkₐ k I), Ideal.ext fun b => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem]

theorem exists_dvd_pow {a b : B} (h : ∀ t : B →ₐ[k] k, t b = 0 → t a = 0) : ∃ m, b ∣ a ^ m := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  suffices a ∈ (Ideal.span {b}).radical from Exists.imp (fun _ => Ideal.mem_span_singleton.1) this
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun I ⟨hb, hI⟩ => ?_
  obtain ⟨t, rfl⟩ := exists_ker_eq (k := k) I
  exact h t (hb (Ideal.subset_span rfl))

theorem exists_extension (f : A →ₐ[k] B) (hf : f.toRingHom.IsIntegral) (x : A →ₐ[k] k)
    (h : ∀ a, f a = 0 → x a = 0) : ∃ t : B →ₐ[k] k, ∀ a, t (f a) = x a := by
  algebraize [f.toRingHom]
  have := RingHom.ker_isMaximal_of_surjective x fun c => ⟨_, x.commutes c⟩
  obtain ⟨I, _, hI⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker x) h
  obtain ⟨t, rfl⟩ := exists_ker_eq (k := k) I
  refine ⟨t, fun a => ?_⟩
  have : t (f (a - algebraMap k A (x a))) = 0 := hI.ge (by simp)
  simpa [sub_eq_zero] using this

end algebra

section normed
variable {k A B I : Type*} [NormedField k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [Algebra.IsIntegral A B] {l : Filter I} {t₀ : B →ₐ[k] k}

theorem exists_root_near [IsAlgClosed k] {P : k[X]} (hP : P.Monic) (h : 0 < P.natDegree) (c : k) :
    ∃ r, P.IsRoot r ∧ ‖c - r‖ ^ P.natDegree ≤ ‖P.eval c‖ := by
  have hs := IsAlgClosed.splits P
  obtain ⟨r, hr, min⟩ := Multiset.exists_min_image (fun r => ‖c - r‖₊) (hs.roots_ne_zero h.ne')
  refine ⟨r, isRoot_of_mem_roots hr, ?_⟩
  change ‖c - r‖₊ ^ P.natDegree ≤ nnnormHom (P.eval c)
  rw [hs.eval_eq_prod_roots_of_monic hP, map_multiset_prod, Multiset.map_map, hs.natDegree_eq_card_roots,
    ← Multiset.card_map (nnnormHom ∘ (c - ·))]
  exact Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 min)

theorem tendsto_zero_of_pow {u : I → k} {n : ℕ} (h : Tendsto (u · ^ n) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  exact fun ε hε => (h _ (pow_pos hε n)).mono fun i hi => lt_of_pow_lt_pow_left₀ n hε.le (by simpa using hi)

omit [Algebra k A] in
theorem isBoundedUnder {t : I → B →ₐ[k] k}
    (h : ∀ a, Tendsto (t · (algebraMap A B a)) l (𝓝 (t₀ (algebraMap A B a)))) (b : B) :
    IsBoundedUnder (· ≤ ·) l (‖t · b‖) := by
  obtain ⟨P, hP, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  refine ((tendsto_finsetSum (Finset.range P.natDegree) fun j _ => (h (P.coeff j)).norm).add_const
    1).isBoundedUnder_le.mono_le (.of_forall fun i => ?_)
  have hQ := hP.map ((t i : B →+* k).comp (algebraMap A B))
  have := (IsRoot.norm_lt_cauchyBound (a := (t i : B →+* k) b) hQ.ne_zero
    (by rw [IsRoot, eval_map, ← hom_eval₂, hb, map_zero])).le
  rw [cauchyBound, hQ.leadingCoeff, nnnorm_one, div_one, hP.natDegree_map] at this
  grw [Finset.sup_le fun j hj => Finset.single_le_sum (fun _ _ => zero_le) hj] at this
  simpa using NNReal.coe_le_coe.2 this

variable [IsAlgClosed k] [IsScalarTower k A B] [Algebra.FiniteType k B] [IsDomain A] [IsDomain B]
  [IsIntegrallyClosed A] [FaithfulSMul A B] {x : I → A →ₐ[k] k}
  (hx : ∀ a, Tendsto (x · a) l (𝓝 (t₀ (algebraMap A B a))))
include hx

theorem exists_lift_tendsto (b : B) : ∃ t : I → B →ₐ[k] k, (∀ i a, t i (algebraMap A B a) = x i a) ∧
    Tendsto (t · b) l (𝓝 (t₀ b)) := by
  have hb := Algebra.IsIntegral.isIntegral (R := A) b
  have hP := minpoly.monic hb
  choose r root near using fun i => exists_root_near (hP.map (x i : A →+* k))
    (by rw [hP.natDegree_map]; exact minpoly.natDegree_pos hb) (t₀ b)
  simp only [hP.natDegree_map, IsRoot, eval_map] at root near
  choose t ht using fun i => exists_extension ((aeval (R := A) b).restrictScalars k)
    (.tower_top C _ (by convert algebraMap_isIntegral_iff.2 ‹Algebra.IsIntegral A B›; ext; simp))
    (aevalTower (x i) (r i)) fun Q hQ =>
      eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (minpoly.isIntegrallyClosed_dvd hb hQ) (root i)
  refine ⟨t, fun i a => by simpa using ht i (C a), ?_⟩
  have lim (Q : A[X]) : Tendsto (fun i => Q.eval₂ (x i : A →+* k) (t₀ b)) l (𝓝 (t₀ (aeval b Q))) := by
    induction Q using Polynomial.induction_on' with
    | add _ _ h h' => simpa using h.add h'
    | monomial n a => simpa using (hx a).mul_const _
  have hr i : t i b = r i := by simpa using ht i X
  have := tendsto_zero_of_pow (l := l) (squeeze_zero_norm (fun i => (norm_pow _ _).trans_le (near i))
    (by simpa using (lim (minpoly A b)).norm))
  simpa [hr] using this.const_sub (t₀ b)

theorem exists_lift_forall_tendsto (s : Finset B) : ∃ t : I → B →ₐ[k] k,
    (∀ i a, t i (algebraMap A B a) = x i a) ∧ ∀ y ∈ s, Tendsto (t · y) l (𝓝 (t₀ y)) := by
  have := RingHom.ker_isPrime t₀
  set J := ((RingHom.ker t₀).under A).map (algebraMap A B)
  have (y : B) : ∃ b ∉ RingHom.ker t₀, b * (y - algebraMap k B (t₀ y)) ∈ J.radical := by
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff (RingHom.ker t₀).primeCompl
      (Localization.AtPrime (RingHom.ker t₀)) _ _).1 ?_
    rw [IsLocalization.map_radical (RingHom.ker t₀).primeCompl,
      IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ (RingHom.ker t₀) _
        (Ideal.IsIntegral.mem_minimalPrimes_map_under _)]
    exact Ideal.mem_map_of_mem _ (by simp)
  choose b hb mem using this
  obtain ⟨t, ht, lim⟩ := exists_lift_tendsto hx (∏ y ∈ s, b y)
  simp only [← ht] at hx
  have small (c : B) (hc : c ∈ J) : Tendsto (t · c) l (𝓝 0) := by
    induction hc using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha : t₀ _ = 0, rfl⟩ := h
      exact ha ▸ hx a
    | zero => simpa using tendsto_const_nhds
    | add _ _ _ _ h h' => simpa using h.add h'
    | smul c _ _ h => simpa using isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder hx c) h
  refine ⟨t, ht, fun y hy => tendsto_sub_nhds_zero_iff.1 ?_⟩
  obtain ⟨n, hn⟩ := Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem b hy) _) (mem y)
  have ne : t₀ (∏ y ∈ s, b y) ≠ 0 := by simpa [Finset.prod_ne_zero_iff] using fun y _ => hb y
  refine (tendsto_mul_iff_of_ne_zero lim ne).1 ?_
  rw [zero_mul]
  exact tendsto_zero_of_pow (n := n) (by simpa [mul_comm] using small _ hn)

end normed

theorem exists_near {k B : Type*} [NontriviallyNormedField k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (t₀ : B →ₐ[k] k) {h : B} (hh : h ≠ 0) (s : Finset B) :
    ∃ t : B →ₐ[k] k, t h ≠ 0 ∧ ∀ y ∈ s, ‖t y - t₀ y‖ < 1 := by
  obtain ⟨d, f, inj, int⟩ := exists_integral_inj_algHom_of_fg k B
  algebraize [f.toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin d) k) B).2 inj
  obtain ⟨a, ha, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin d) k) h).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hh)
  obtain ⟨u, hu⟩ : ∃ u, MvPolynomial.eval u a ≠ 0 := by
    by_contra! h
    exact ha (MvPolynomial.funext (by simpa using h))
  let line : MvPolynomial (Fin d) k →ₐ[k] k[X] :=
    MvPolynomial.aeval fun i => (1 - X) * C (t₀ (f (.X i))) + X * C (u i)
  have zero : (aeval 0).comp line = t₀.comp f := by ext; simp [line]
  have one : (aeval 1).comp line = MvPolynomial.aeval u := by ext; simp [line]
  have ne : line a ≠ 0 := fun h => hu (by simpa [h] using congr($one a).symm)
  obtain ⟨t, ht, lim⟩ := exists_lift_forall_tendsto (l := 𝓝[≠] 0) (t₀ := t₀)
    (x := fun c : k => (aeval c).comp line)
    (fun a => ((line a).continuous_aeval.tendsto' 0 _ congr($zero a)).mono_left nhdsWithin_le_nhds) s
  obtain ⟨c, hc, near⟩ := (((eventually_cofinite_not_isRoot ne).filter_mono (nhdsNE_le_cofinite 0)).and
    (s.eventually_all.2 fun y hy => Metric.tendsto_nhds.1 (lim y hy) 1 one_pos)).exists
  exact ⟨t c, ne_zero_of_dvd_ne_zero (by simpa [ht] using hc) (map_dvd (t c) dvd),
    by simpa [dist_eq_norm] using near⟩

theorem exists_near_complex {k B : Type*} [Field k] [IsAlgClosed k] (ι : k →+* ℂ) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (t₀ : B →ₐ[k] k) {h : B} (hh : h ≠ 0) (s : Finset B) :
    ∃ t : B →ₐ[k] k, t h ≠ 0 ∧ ∀ y ∈ s, ‖ι (t y - t₀ y)‖ < 1 :=
  letI : NontriviallyNormedField k :=
    { NormedField.induced k ℂ ι ι.injective with non_trivial := ⟨2, show 1 < ‖ι 2‖ by simp [map_ofNat]⟩ }
  exists_near t₀ hh s

end MainClauses.AnabelianReciprocity.Forms.Moduli.Density
