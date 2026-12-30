import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Purity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Purity
open scoped Pointwise

variable {k A R G : Type} [Field k] [CommRing A] [CommRing R] [Algebra A R] [Group G] [MulSemiringAction G R]
  [SMulCommClass G A R] [Algebra.IsInvariant A R G] [FaithfulSMul A R] [IsDomain R]

variable (A R G) in
include R G in
theorem isIntegrallyClosed_of_isInvariant [IsIntegrallyClosed R] : IsIntegrallyClosed A := by
  have hinj := FaithfulSMul.algebraMap_injective A R
  have := hinj.isDomain
  let := FractionRing.liftAlgebra A (FractionRing R)
  refine (isIntegrallyClosed_iff (FractionRing A)).2 fun {x} hx => ?_
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := FractionRing R)).1
    (hx.algebraMap (B := FractionRing R)).tower_top
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  replace e : r * algebraMap A R b = algebraMap A R a := IsFractionRing.injective R (FractionRing R) <| by
    simpa only [map_mul, hr, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap _ (FractionRing R)) e
  obtain ⟨c, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) r fun σ =>
    mul_right_cancel₀ ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.coe_ne_zero b)) <| by
      rw [e, ← smul_algebraMap σ a, ← e, smul_mul', smul_algebraMap]
  exact ⟨c, (algebraMap _ (FractionRing R)).injective (by
    simpa only [← IsScalarTower.algebraMap_apply] using hr)⟩

variable (A R G) in
omit [FaithfulSMul A R] in
include G in
theorem finite_of_isInvariant [Finite G] [CharZero R] [IsNoetherianRing A] : Module.Finite A R := by
  classical
  have := Fintype.ofFinite G
  let v : R → G → FractionRing R := fun c σ => algebraMap R _ (σ • c)
  obtain ⟨ι, c, -, hspan, hli⟩ := exists_linearIndependent' (FractionRing R) v
  have := hli.finite
  let tr : R →ₗ[A] LinearMap.range (Algebra.linearMap A R) :=
    (∑ σ : G, DistribSMul.toLinearMap A R σ).codRestrict _ fun x =>
      Algebra.IsInvariant.isInvariant (G := G) _ fun τ => by
        simpa [Finset.smul_sum, mul_smul] using Equiv.sum_comp (Equiv.mulLeft τ) (· • x)
  refine .of_injective (LinearMap.pi fun i => tr ∘ₗ LinearMap.mulLeft A (c i)) <|
    (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have key : ∀ y, v y ∈ LinearMap.ker (Fintype.linearCombination (FractionRing R) (v x)) ↔
      ∑ σ : G, σ • (y * x) = 0 := fun y => by
    simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, v, smul_eq_mul, ← map_mul, ← map_sum,
      smul_mul', IsFractionRing.to_map_eq_zero_iff]
  have h := (key (∏ σ ∈ Finset.univ.erase (1 : G), σ • x)).1 <|
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (key (c i)).2 (by
      have : (∑ σ : G, DistribSMul.toLinearMap A R σ) (c i * x) = 0 := congrArg Subtype.val (congrFun hx i)
      simpa using this)) (hspan.ge (Submodule.subset_span ⟨_, rfl⟩))
  have e := Finset.prod_erase_mul Finset.univ (fun σ : G => σ • x) (Finset.mem_univ 1)
  rw [one_smul] at e
  simp only [e, Finset.smul_prod_perm] at h
  simpa [Finset.prod_eq_zero_iff, smul_eq_zero_iff_eq] using h

theorem exists_divisor_of_finite [CharZero k] [Algebra k A] [Algebra k R] [IsScalarTower k A R] [Finite G]
    [Algebra.FiniteType k A] [IsIntegrallyClosed R] {f : A} (hf : f ≠ 0)
    (free : ∀ Q : Ideal R, Q.IsPrime → ∀ σ : G, σ ≠ 1 → (∀ a : R, σ • a - a ∈ Q) → algebraMap A R f ∈ Q)
    {B : Type} [CommRing B] [Algebra k B] [Algebra.Smooth k B] (i : A →+* B) (j : B →ₐ[k] R)
    (hj : Function.Injective j) (hij : ∀ a, j (i a) = algebraMap A R a) (χ : R →ₐ[k] k) (σ : G)
    (hχ : ∀ a, χ (σ • a) = χ a) (hσ : ∀ b, σ • j b = j b) {a : R} (ha : σ • a ≠ a) :
    ∃ Q ≤ RingHom.ker χ, Q.IsPrime ∧ Q.under A ∈ (Ideal.span {f}).minimalPrimes ∧
      ∀ b, j b ∈ Q → IsReducibleAt Q (j b) := by
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have := Algebra.FiniteType.isNoetherianRing k A
  have := finite_of_isInvariant A R G
  have := isIntegrallyClosed_of_isInvariant A R G
  have : Algebra.FiniteType k R := .trans (S := A) inferInstance inferInstance
  have : SMulCommClass G k R := ⟨fun τ c x => by rw [← algebraMap_smul A, smul_comm, algebraMap_smul]⟩
  let := i.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (hij a).symm
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective B R).2 hj
  have : Algebra.IsIntegral B R := .tower_top A
  obtain ⟨Q, hQχ, hQ, hh, ⟨δ, x, hδ, hx⟩, hr⟩ := exists_isRamifiedDivisor (B := B) χ
    (.ofRingEquiv (f := MulSemiringAction.toRingEquiv G R σ) hσ) hχ ha
  obtain ⟨τ, hτ, h⟩ := exists_inertia (B := A) (G := G) hQ δ (fun a => hij a ▸ hδ (i a)) hx
  refine ⟨Q, hQχ, hQ, ⟨⟨inferInstance, by simpa using free Q hQ τ hτ h⟩, fun P ⟨hP, hfP⟩ hle => ?_⟩, hr⟩
  by_contra hlt
  obtain ⟨Q', hQ', _, ⟨rfl⟩⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q (lt_of_le_not_ge hle hlt)
  have h0 := (Ideal.height_le_iff (n := 1)).1 hh Q' ‹_› hQ'
  obtain rfl : Q' = ⊥ := by simpa [Ideal.height_eq_zero_iff_eq_bot] using h0
  exact hf (by simpa using hfP)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [TopologicalSpace R] [DiscreteTopology R] [ContinuousSMul G R]

omit [FaithfulSMul A R] [IsDomain R] in
theorem mem_of_inertia [IsJacobsonRing A] {f : R}
    (free : ∀ M : Ideal R, M.IsMaximal → ∀ σ : G, σ ≠ 1 → σ • M = M → f ∈ M) (N : OpenSubgroup G)
    {Q : Ideal R} (hQ : Q.IsPrime) {σ : G} (hσ : σ ∉ N)
    (h : ∀ a ∈ FixedPoints.subalgebra A R N.1, σ • a - a ∈ Q) : f ∈ Q := by
  have := Algebra.IsInvariant.isIntegral_of_profinite (A := A) (B := R) (G := G)
  have hR : IsJacobsonRing R := isJacobsonRing_of_isIntegral (R := A)
  rw [← hR.out hQ.isRadical]
  refine Ideal.mem_sInf.2 fun M ⟨hQM, hM⟩ => ?_
  have : CompactSpace N.1 := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  have : Algebra.IsInvariant (FixedPoints.subalgebra A R N.1) R N.1 := ⟨fun a ha => ⟨⟨a, ha⟩, rfl⟩⟩
  obtain ⟨ν, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := FixedPoints.subalgebra A R N.1) (G := N.1) M (σ⁻¹ • M) <| Ideal.ext fun a =>
      (Ideal.mem_inv_pointwise_smul_iff.trans
        (by simpa using M.add_mem_iff_right (b := a.1) (hQM (h a a.2)))).symm
  refine free M hM (σ * ν) (fun e => hσ (eq_inv_of_mul_eq_one_left e ▸ N.1.inv_mem ν.2)) ?_
  rw [mul_smul, eq_comm, ← inv_smul_eq_iff, e]
  rfl

variable [CharZero k] [Algebra k A] [Algebra k R] [IsScalarTower k A R] [Algebra.FiniteType k A]
  [IsIntegrallyClosed R] [FaithfulSMul G R] {f : A}

theorem exists_divisor (hf : f ≠ 0)
    (free : ∀ M : Ideal R, M.IsMaximal → ∀ σ : G, σ ≠ 1 → σ • M = M → algebraMap A R f ∈ M)
    {B : Type} [CommRing B] [Algebra k B] [Algebra.Smooth k B] (i : A →+* B) (j : B →ₐ[k] R)
    (hj : Function.Injective j) (hij : ∀ a, j (i a) = algebraMap A R a) (χ : R →ₐ[k] k) {σ : G} (hne : σ ≠ 1)
    (hχ : ∀ a, χ (σ • a) = χ a) (hσ : ∀ b, σ • j b = j b) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q.under A ∈ (Ideal.span {f}).minimalPrimes ∧
      ∀ b, j b ∈ Q → χ (j b) = 0 ∧ IsReducibleAt Q (j b) := by
  obtain ⟨a, ha⟩ : ∃ a : R, σ • a ≠ a := by
    by_contra! h
    exact hne (eq_of_smul_eq_smul (α := R) (by simpa using h))
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((stabilizer_isOpen G a).inter (isOpen_biInter_finset (s := s) fun b _ => stabilizer_isOpen G (j b)))
    (by simp)
  let C := FixedPoints.subalgebra A R N.1.1
  have hjC : ∀ b, j b ∈ C := fun b =>
    Algebra.adjoin_le (S := (C.restrictScalars k).comap j)
      (fun b hb (ν : N.1.1) => Set.mem_iInter₂.1 (hN ν.2).2 b hb) (hs.ge (Algebra.mem_top (x := b)))
  have : Algebra.IsInvariant C R N.1.1 := ⟨fun a ha => ⟨⟨a, ha⟩, rfl⟩⟩
  have := isIntegrallyClosed_of_isInvariant C R N.1.1
  have := Algebra.IsInvariant.isIntegral_of_profinite (A := A) (B := R) (G := G)
  have : Algebra.IsIntegral C R := .tower_top A
  have : FaithfulSMul A C := .tower_bot A C R
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have up : ∀ Q : Ideal C, Q.IsPrime → ∃ Q' : Ideal R, Q'.IsPrime ∧ Q = Q'.under C := fun Q _ =>
    let ⟨Q', h, e⟩ := Q.nonempty_primesOver (S := R)
    ⟨Q', h, e.1⟩
  let j' : B →ₐ[k] C := j.codRestrict (C.restrictScalars k) hjC
  obtain ⟨Q, hQχ, hQ, hmin, hr⟩ := exists_divisor_of_finite (k := k) (R := C) (G := G ⧸ N.1.1) hf
    (fun Q hQ τ hτ h => by
      obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective τ
      obtain ⟨Q, hQ', rfl⟩ := up Q hQ
      exact mem_of_inertia (A := A) free N.1 hQ' (mt (QuotientGroup.eq_one_iff τ).2 hτ) fun a ha => h ⟨a, ha⟩)
    i j' (fun _ _ e => hj (congrArg Subtype.val e)) (fun a => Subtype.ext (hij a))
    (χ.comp (C.val.restrictScalars k)) (QuotientGroup.mk σ) (fun a => hχ a) (fun b => Subtype.ext (hσ b))
    (a := ⟨a, fun ν => (hN ν.2).1⟩) fun e => ha (congrArg Subtype.val e)
  obtain ⟨Q, hQ', rfl⟩ := up Q hQ
  exact ⟨Q, hQ', hmin, fun b hb => ⟨hQχ (x := j' b) hb, (hr b hb).map⟩⟩

variable (k) in
theorem exists_finite_vanishesTo
    (free : ∀ M : Ideal R, M.IsMaximal → ∀ σ : G, σ ≠ 1 → σ • M = M → algebraMap A R f ∈ M) (n : ℕ) :
    ∃ S : Set R, S.Finite ∧ ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (i : A →+* B)
      (j : B →ₐ[k] R), Function.Injective j → (∀ a, j (i a) = algebraMap A R a) → S ⊆ Set.range j →
      ∀ χ : R →ₐ[k] k, {σ : G | ∀ a, χ (σ • a) = χ a}.Infinite →
        VanishesTo k (RingHom.ker (χ.comp j)) n (i f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨∅, by simp, fun B _ _ _ i j _ _ _ χ _ =>
      vanishesTo_of_mul_mem_pow (RingHom.ker_isPrime _) le_rfl (c := 1) (by simp) (by simp)⟩
  have := Algebra.FiniteType.isNoetherianRing k A
  have := Algebra.IsInvariant.isIntegral_of_profinite (A := A) (B := R) (G := G)
  have := ((Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing).to_subtype
  have up : ∀ P : (Ideal.span {f}).minimalPrimes, ∃ Q : Ideal R, Q.IsPrime ∧ P.1 = Q.under A := fun P =>
    have := P.2.1.1
    let ⟨Q, h, e⟩ := P.1.nonempty_primesOver (S := R)
    ⟨Q, h, e.1⟩
  choose Q hQ hQP using up
  choose S hS h using fun P => exists_finite_forall_mem_pow (hQ P) n
    ((hQP P).le (P.2.1.2 (Ideal.mem_span_singleton_self f)))
  refine ⟨⋃ P, ⋃ x ∈ S P, Set.range fun τ : G => τ • x, Set.finite_iUnion fun P => (hS P).biUnion
    fun x _ => (isCompact_range (by fun_prop)).finite_of_discrete, fun B _ _ _ i j hj hij hSj χ hinf => ?_⟩
  obtain ⟨σ, hne, hχ, hσ⟩ : ∃ σ : G, σ ≠ 1 ∧ (∀ a, χ (σ • a) = χ a) ∧ ∀ b, σ • j b = j b := by
    have : SMulCommClass G k R := ⟨fun τ c x => by rw [← algebraMap_smul A, smul_comm, algebraMap_smul]⟩
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
    obtain ⟨σ, hσ, τ, hτ, hne, e⟩ := hinf.exists_ne_map_eq_of_mapsTo (Set.mapsTo_range _ _)
      (isCompact_range (f := fun (σ : G) (b : s) => σ • j b) (by fun_prop)).finite_of_discrete
    have e : (MulSemiringAction.toAlgHom k R σ).comp j = (MulSemiringAction.toAlgHom k R τ).comp j :=
      AlgHom.ext_of_adjoin_eq_top hs fun b hb => congrFun e ⟨b, hb⟩
    refine ⟨σ⁻¹ * τ, mt inv_mul_eq_one.1 hne, fun a => ?_, fun b => ?_⟩
    · rw [← hσ, mul_smul, smul_inv_smul, hτ]
    · rw [mul_smul, inv_smul_eq_iff]
      exact (DFunLike.congr_fun e b).symm
  obtain ⟨Q', hQ', hmin, hr⟩ := exists_divisor hf free i j hj hij χ hne hχ hσ
  obtain ⟨τ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := G) Q' _ (hQP ⟨_, hmin⟩)
  generalize (⟨_, hmin⟩ : (Ideal.span {f}).minimalPrimes) = P at e
  obtain rfl : Q' = (Q P).comap (MulSemiringAction.toRingHom G R τ) := by ext; simp [e]
  simp only [Set.iUnion_subset_iff, Set.range_subset_iff] at hSj
  obtain ⟨c, hc, hcf⟩ := h P B ((MulSemiringAction.toRingHom G R τ).comp j) ((MulAction.injective τ).comp hj)
    (fun x hx => (hSj P x hx τ⁻¹).imp fun b e => by simp [e]) (fun b hb => (hr b hb).2.map) (i f) (by simp [hij])
  exact vanishesTo_of_mul_mem_pow ((hQ P).comap _) (fun b hb => (hr b hb).1) hc hcf

end MainClauses.AnabelianReciprocity.Forms.Hecke.Purity
