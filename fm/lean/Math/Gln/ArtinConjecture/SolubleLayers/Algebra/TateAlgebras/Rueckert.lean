import Mathlib
noncomputable section
open Polynomial
namespace ArtinSoluble.TateAlg
variable {K Z R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]

structure Good (e : Z → A →ₐ[K] K) : Prop where
  domain : IsDomain A
  noetherian : IsNoetherianRing A
  ufd : UniqueFactorizationMonoid A
  null : ∀ P : Ideal A, P.IsPrime → ∀ f ∉ P, ∃ z, (∀ a ∈ P, e z a = 0) ∧ e z f ≠ 0

variable {e : Z → A →ₐ[K] K} {e' : Z → R →ₐ[K] K}

theorem Good.mem_radical (h : Good e) {I : Ideal A} {f : A} (k : ∀ z, (∀ a ∈ I, e z a = 0) → e z f = 0) : f ∈ I.radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  refine fun P hP => by_contra fun hf => ?_
  obtain ⟨z, h1, h2⟩ := h.null P hP.2 f hf
  exact h2 (k z fun a ha => h1 a (hP.1 ha))

theorem Good.exists_point (h : Good e) {I : Ideal A} (k : I ≠ ⊤) : ∃ z, ∀ a ∈ I, e z a = 0 :=
  by_contra fun n => k (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 (h.mem_radical fun z hz => (n ⟨z, hz⟩).elim)))

theorem Good.isUnit (h : Good e) {f : A} (k : ∀ z, e z f ≠ 0) : IsUnit f := by_contra fun n =>
  (h.exists_point (Ideal.span_singleton_ne_top n)).elim fun z hz => k z (hz _ (Ideal.mem_span_singleton_self f))

theorem Good.dvd_pow (h : Good e) {f g : A} (k : ∀ z, e z g = 0 → e z f = 0) : ∃ n : ℕ, g ∣ f ^ n :=
  (h.mem_radical fun z hz => k z (hz _ (Ideal.mem_span_singleton_self g))).imp fun _ => Ideal.mem_span_singleton.1

theorem surj (φ : A →ₐ[K] K) : Function.Surjective φ := fun c => ⟨_, φ.commutes c⟩

theorem Good.jacobson (h : Good e) : IsJacobsonRing A := isJacobsonRing_iff_prime_eq.2 fun P hP =>
  Ideal.eq_jacobson_iff_notMem.2 fun f hf => (h.null P hP f hf).elim fun z hz =>
    ⟨RingHom.ker (e z), ⟨hz.1, RingHom.ker_isMaximal_of_surjective _ (surj _)⟩, hz.2⟩

theorem Good.of_surjective [IsDomain A] (z : Z) (h : Function.Surjective (algebraMap K A)) : Good e := by
  have := IsPrincipalIdealRing.of_surjective _ h
  refine ⟨‹_›, inferInstance, inferInstance, fun P hP f hf => ⟨z, fun a ha => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := h a
    exact by_contra fun n => hP.ne_top (P.eq_top_of_isUnit_mem ha (.map _ (by simpa using n)))
  · obtain ⟨c, rfl⟩ := h f
    exact fun n => hf (by simp [show c = 0 by simpa using n])

variable [IsAlgClosed K]

theorem Good.null_poly (h : Good e') (P : Ideal R[X]) (hP : P.IsPrime) {f : R[X]} (hf : f ∉ P) :
    ∃ z t, (∀ a ∈ P, eval₂ (e' z : R →+* K) t a = 0) ∧ eval₂ (e' z : R →+* K) t f ≠ 0 := by
  have := h.jacobson
  obtain ⟨M, ⟨le, hM⟩, hf⟩ := Ideal.eq_jacobson_iff_notMem.1 (isJacobsonRing_iff_prime_eq.1 inferInstance P hP) f hf
  have hm := isMaximal_comap_C_of_isJacobsonRing M
  obtain ⟨z, hz⟩ := h.exists_point hm.ne_top
  let φ : R →+* K := e' z
  have ker : RingHom.ker (mapRingHom φ) ≤ M := by
    rw [ker_mapRingHom, ← hm.eq_of_le (RingHom.ker_ne_top φ) hz]; exact Ideal.map_comap_le
  have hp := Ideal.map_isPrime_of_surjective (f := mapRingHom φ) (map_surjective φ (surj _)) ker
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (M.map (mapRingHom φ))).principal
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g fun n => hp.ne_top (hg.trans (Ideal.span_singleton_eq_top.2 (isUnit_iff_degree_eq_zero.2 n)))
  obtain rfl := hM.eq_of_le (RingHom.ker_ne_top (eval₂RingHom φ t)) fun a ha =>
    (eval₂_eq_eval_map _).trans (ht.dvd (Ideal.mem_span_singleton.1 (hg.le (Ideal.mem_map_of_mem _ ha))))
  exact ⟨z, t, le, hf⟩

variable (e e') in
structure IsWeierstrassPolynomial₂ (φ : R[X] →+* A) (ω : R[X]) : Prop where
  monic : ω.Monic
  div : ∀ g, ∃ q r, g = q * φ ω + φ r
  root : ∀ y t, eval₂ (e' y : R →+* K) t ω = 0 → ∃ z, ∀ r, e z (φ r) = eval₂ (e' y : R →+* K) t r

theorem IsWeierstrassPolynomial₂.prime {φ : R[X] →+* A} {ω π : R[X]} (h : IsWeierstrassPolynomial₂ e e' φ ω) (G : Good e') (hπ : Prime π) (d : π ∣ ω) (h0 : φ π ≠ 0) :
    Prime (φ π) := by
  have := G.domain
  have hl := h.monic.isUnit_leadingCoeff_of_dvd d
  have h1 (a : R) (ha : φ π ∣ φ (C a)) : a = 0 := by
    by_contra n
    obtain ⟨y, -, hy⟩ := G.null ⊥ Ideal.isPrime_bot a n
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (π.map (e' y : R →+* K)) (by
      rw [degree_map_eq_of_isUnit_leadingCoeff _ hl]
      exact (degree_pos_of_not_isUnit_of_dvd_monic h.monic hπ.2.1 d).ne')
    rw [IsRoot, eval_map] at ht
    obtain ⟨z, hz⟩ := h.root y t (eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ d ht)
    exact hy (by simpa [hz, ht] using _root_.map_dvd (e z) ha)
  have h2 (r : R[X]) (hr : φ π ∣ φ r) : π ∣ r := by
    by_contra n
    have := AdjoinRoot.isDomain_of_prime hπ
    have hi : IsIntegral R (AdjoinRoot.mk π r) := AdjoinRoot.aeval_eq (f := π) r ▸
      adjoin_le_integralClosure ⟨ω, h.monic, (AdjoinRoot.aeval_eq ω).trans (AdjoinRoot.mk_eq_zero.2 d)⟩ (aeval_mem_adjoin_singleton R _)
    obtain ⟨a, a0, s, hs⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mt AdjoinRoot.mk_eq_zero.1 n))
    obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective s
    have : π ∣ C a - r * s := AdjoinRoot.mk_eq_mk.1 hs
    exact a0 (h1 a (by simpa using (_root_.map_dvd φ this).add (hr.mul_right (φ s))))
  refine ⟨h0, fun u => one_ne_zero (h1 1 u.dvd), fun a b k => ?_⟩
  obtain ⟨q, r, rfl⟩ := h.div a
  obtain ⟨q', r', rfl⟩ := h.div b
  have D := (_root_.map_dvd φ d).mul_left
  rw [add_mul, dvd_add_right ((D _).mul_right _), mul_add, dvd_add_right ((D _).mul_left _), ← map_mul] at k
  exact (hπ.dvd_or_dvd (h2 _ k)).imp (fun k => (D _).add (_root_.map_dvd φ k)) fun k => (D _).add (_root_.map_dvd φ k)

theorem Good.good_of_weierstrassPreparation [IsDomain A] (ext : ∀ f : A, f ≠ 0 → ∃ z, e z f ≠ 0)
    (H : ∀ f : A, f ≠ 0 → ∃ (R : Subalgebra K A) (e' : Z → R →ₐ[K] K) (φ : R[X] →+* A) (ω : R[X]),
      Good e' ∧ IsWeierstrassPolynomial₂ e e' φ ω ∧ Associated f (φ ω)) : Good e := by
  replace H (I : Ideal A) (hI : I ≠ ⊥) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (e' : Z → R →ₐ[K] K) (φ : R[X] →+* A)
      (ω : R[X]), Good e' ∧ IsWeierstrassPolynomial₂ e e' φ ω ∧ φ ω ≠ 0 ∧ φ ω ∈ I := by
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨R, e', φ, ω, G, h, k⟩ := H f f0
    exact ⟨R, _, _, e', φ, ω, G, h, k.ne_zero_iff.1 f0, I.mem_of_dvd k.dvd hf⟩
  refine ⟨‹_›, (isNoetherianRing_iff_ideal_fg _).2 fun I => ?_,
    UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.2 fun I hI hP => ?_, fun I hP f hf => ?_⟩
  · obtain rfl | hI := eq_or_ne I ⊥
    · exact Submodule.fg_bot
    obtain ⟨R, _, _, e', φ, ω, G, h, -, k⟩ := H I hI
    have := G.noetherian
    rw [← show (I.comap φ).map φ = I from Ideal.map_comap_le.antisymm fun g hg => by
      obtain ⟨q, r, rfl⟩ := h.div g
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ k))
        (Ideal.mem_map_of_mem _ ((I.add_mem_iff_right (I.mul_mem_left _ k)).1 hg))]
    exact Ideal.FG.map (IsNoetherian.noetherian _) _
  · obtain ⟨R, _, _, e', φ, ω, G, h, h0, k⟩ := H I hI
    have := G.domain; have := G.ufd
    obtain ⟨π, h1, h2⟩ := ((hP.comap φ).multiset_prod_mem_iff_exists_mem _).1
      ((I.comap φ).mem_of_dvd (UniqueFactorizationMonoid.factors_prod h.monic.ne_zero).symm.dvd k)
    have d := UniqueFactorizationMonoid.dvd_of_mem_factors h1
    exact ⟨φ π, h2, h.prime G (UniqueFactorizationMonoid.prime_of_factor _ h1) d (ne_zero_of_dvd_ne_zero h0 (_root_.map_dvd φ d))⟩
  · obtain rfl | hI := eq_or_ne I ⊥
    · simpa using ext f hf
    obtain ⟨R, _, _, e', φ, ω, G, h, -, k⟩ := H I hI
    obtain ⟨q, r, rfl⟩ := h.div f
    obtain ⟨y, t, h1, h2⟩ := G.null_poly _ (hP.comap φ) (f := r) fun n => hf (add_mem (I.mul_mem_left _ k) n)
    obtain ⟨z, hz⟩ := h.root y t (h1 _ k)
    refine ⟨z, fun a ha => ?_, by simpa [hz, h1 _ k]⟩
    obtain ⟨q, r, rfl⟩ := h.div a
    simpa [hz, h1 _ k] using h1 r ((I.add_mem_iff_right (I.mul_mem_left _ k)).1 ha)

def shear {n : ℕ} (N : ℕ) : MvPolynomial (Fin (n + 1)) R →ₐ[R] (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.aeval fun i => X ^ N ^ i.1 + C (Matrix.vecCons 0 MvPolynomial.X i)

theorem map_shear {n : ℕ} (N : ℕ) (φ : R →+* A) (Q : MvPolynomial (Fin (n + 1)) R) :
    (shear N Q).map (MvPolynomial.map φ) = shear N (Q.map φ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => simp [h, k]
  | mul_X P i h => simp only [map_mul, Polynomial.map_mul, h]; cases i using Fin.cases <;> simp [shear]

omit [IsAlgClosed K] in
theorem exists_shear {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) K} (h : Q ≠ 0) : ∃ (N : ℕ) (c : K), (shear N (.C c * Q)).Monic := by
  let N := Q.totalDegree + 1
  let d (m : Fin (n + 1) →₀ ℕ) := ∑ i, m i * N ^ i.1
  have lt {m} (h : m ∈ Q.support) (i) : m i < N :=
    Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i h).trans (Q.degreeOf_le_totalDegree i))
  have inj {m m'} (h : m ∈ Q.support) (h' : m' ∈ Q.support) (k : d m = d m') : m = m' := by
    have := finFunctionFinEquiv.injective (a₁ := fun i => (⟨_, lt h i⟩ : Fin N)) (a₂ := fun i => ⟨_, lt h' i⟩) (Fin.ext k)
    exact Finsupp.ext fun i => congrArg Fin.val (congrFun this i)
  have key (m) : (shear N (.monomial m (1 : K))).Monic ∧ (shear N (.monomial m (1 : K))).natDegree = d m := by
    have mo (i : Fin (n + 1)) (a : MvPolynomial (Fin n) K) := (monic_X_pow_add_C (n := N ^ i.1) a (by positivity)).pow (m i)
    rw [shear, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_pow, natDegree_prod_of_monic _ _ fun i _ => mo _ _]
    exact ⟨monic_prod_of_monic _ _ fun i _ => mo _ _, by simp [d]⟩
  obtain ⟨m, hm, mx⟩ := Q.support.exists_max_image d (MvPolynomial.support_nonempty.2 h)
  have sum : shear N Q = ∑ m ∈ Q.support, Q.coeff m • shear N (.monomial m (1 : K)) := by
    simp only [← map_smul, ← map_sum, smul_eq_mul, mul_one, ← Q.as_sum]
  refine ⟨N, (Q.coeff m)⁻¹, ?_⟩
  rw [MvPolynomial.C_mul', map_smul, sum]
  refine monic_of_natDegree_le_of_coeff_eq_one (d m) ((natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (natDegree_smul_le _ _).trans ((key a).2.le.trans (mx a ha)))) ?_
  rw [coeff_smul, finset_sum_coeff, Finset.sum_eq_single_of_mem m hm, coeff_smul, inv_smul_smul₀ (by simpa using hm), ← (key m).2]
  · exact (key m).1
  · intro a ha ne
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt ((key a).2.trans_lt ((mx a ha).lt_of_ne (mt (inj ha hm) ne))), smul_zero]

end ArtinSoluble.TateAlg
