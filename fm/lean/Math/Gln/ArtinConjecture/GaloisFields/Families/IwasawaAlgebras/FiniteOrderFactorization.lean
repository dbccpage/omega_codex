import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinSoluble ArtinSoluble.Iwasawa

section grp
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_open_le [DecidableEq G] (s : Finset G) (hs : Dense (Subgroup.closure (s : Set G) : Set G)) (n : G → ℕ)
    (hn : ∀ g, 0 < n g) : ∃ U : OpenSubgroup G, ∀ U' : OpenSubgroup G,
      ((s.image fun g => g ^ n g : Finset G) : Set G) ⊆ U' → (U : Set G) ⊆ U' := by
  classical
  set t : Finset G := s.image fun g => g ^ n g
  set H : Subgroup G := (Subgroup.closure (t : Set G)).topologicalClosure
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  haveI : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.2 hH
  set q := QuotientGroup.mk' H
  set M : Subgroup (G ⧸ H) := (Subgroup.closure (s : Set G)).map q
  have hMfg : M.FG := ⟨s.image q, by
    rw [Finset.coe_image]; exact (MonoidHom.map_closure _ _).symm⟩
  haveI : Group.FG M := (Group.fg_iff_subgroup_fg M).2 hMfg
  have htor : M ≤ CommGroup.torsion (G ⧸ H) := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro g hg
    refine (isOfFinOrder_iff_pow_eq_one).2 ⟨n g, hn g, ?_⟩
    show q g ^ n g = 1
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image.2 ⟨g, hg, rfl⟩))
  have hMt : IsMulTorsion M := fun m => by
    obtain ⟨k, hk, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 (htor m.2)
    exact (isOfFinOrder_iff_pow_eq_one).2 ⟨k, hk, Subtype.ext (by simpa using e)⟩
  haveI : Finite M := CommGroup.finite_of_fg_isMulTorsion M hMt
  have hMc : IsClosed (M : Set (G ⧸ H)) := (Set.toFinite (M : Set (G ⧸ H))).isClosed
  have hpre : IsClosed (q ⁻¹' (M : Set (G ⧸ H))) := hMc.preimage (QuotientGroup.continuous_mk)
  have hsub : (Subgroup.closure (s : Set G) : Set G) ⊆ q ⁻¹' (M : Set (G ⧸ H)) := fun g hg =>
    Subgroup.mem_map_of_mem q hg
  have huniv : ∀ g : G, q g ∈ M := fun g => by
    have := (hpre.closure_subset_iff.2 hsub) (hs.closure_eq ▸ Set.mem_univ g)
    exact this
  haveI : Finite (G ⧸ H) := by
    have hs : Function.Surjective (fun m : M => (m : G ⧸ H)) := fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨⟨_, huniv g⟩, rfl⟩
    exact Finite.of_surjective _ hs
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⟨H, H.isOpen_of_isClosed_of_finiteIndex hH⟩, fun U' hU' => ?_⟩
  show (H : Set G) ⊆ U'
  refine Subgroup.topologicalClosure_minimal _ ?_ U'.isClosed
  exact (Subgroup.closure_le _).2 hU'
end grp

section iw
variable {A G K : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommRing K]

theorem exists_factor {p : ℕ} [IsFiniteZpModule p G] [PComplete p A] (φ : Iwasawa A G →+* K) (hφ : ∀ g, IsOfFinOrder (φ (of A g))) :
    ∃ U : OpenSubgroup G, ∀ θ : Iwasawa A G →+* K, (∀ g, θ (of A g) = φ (of A g)) →
      ∀ x, proj U x = 0 → θ x = 0 := by
  classical
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  obtain ⟨U, hU⟩ := exists_open_le s hs (fun g => orderOf (φ (of A g))) fun g => (hφ g).orderOf_pos
  refine ⟨U, fun θ hθ x hx => ?_⟩
  have hmem : x ∈ augIdeal A ((s.image fun g => g ^ orderOf (φ (of A g)) : Finset G) : Set G) :=
    mem_augIdeal_iff.2 fun U' hU' => by
      have hle : U ≤ U' := hU U' hU'
      rw [← transition_proj hle x, hx, map_zero]
  have hker : augIdeal A ((s.image fun g => g ^ orderOf (φ (of A g)) : Finset G) : Set G) ≤ RingHom.ker θ :=
    augIdeal_le.2 fun g hg => by
      obtain ⟨g0, _, rfl⟩ := Finset.mem_image.1 hg
      rw [RingHom.mem_ker, map_sub, map_one, map_pow, map_pow, hθ, pow_orderOf_eq_one, sub_self]
  exact hker hmem

theorem exists_lift (U : OpenSubgroup G) (φ ψ : Iwasawa A G →+* K)
    (hA : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a)) (hG : ∀ g, ψ (of A g) = φ (of A g)) (y : Level A U) :
    ∃ z : Iwasawa A G, proj U z = y ∧ φ z = ψ z := by
  induction y using Level.induction with
  | single g a =>
    refine ⟨algebraMap A _ a * of A g, ?_, ?_⟩
    · rw [map_mul, proj_algebraMap, proj_of, MonoidAlgebra.single_mul_single, mul_one, QuotientGroup.mk_one, one_mul]
    · rw [map_mul, map_mul, hA, hG]
  | add y y' hy hy' =>
    obtain ⟨z, h1, h2⟩ := hy
    obtain ⟨z', h1', h2'⟩ := hy'
    exact ⟨z + z', by rw [map_add, h1, h1'], by rw [map_add, map_add, h2, h2']⟩

theorem iwasawa_ringHom_ext_of_finiteOrder {p : ℕ} [IsFiniteZpModule p G] [PComplete p A] (φ ψ : Iwasawa A G →+* K) (hφ : ∀ g, IsOfFinOrder (φ (of A g)))
    (hA : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a)) (hG : ∀ g, ψ (of A g) = φ (of A g)) : φ = ψ := by
  classical
  obtain ⟨U, hU⟩ := exists_factor φ hφ
  ext x
  obtain ⟨z, hz, e⟩ := exists_lift U φ ψ hA hG (proj U x)
  have h : proj U (x - z) = 0 := by rw [map_sub, hz, sub_self]
  have e1 := hU φ (fun _ => rfl) _ h
  have e2 := hU ψ hG _ h
  rw [map_sub, sub_eq_zero] at e1 e2
  rw [e1, e2, e]
theorem mem_of_factor {p : ℕ} [IsFiniteZpModule p G] [PComplete p A] (φ : Iwasawa A G →+* K)
    (hφ : ∀ g, IsOfFinOrder (φ (of A g))) (R : Subring K) (hA : ∀ a, φ (algebraMap A _ a) ∈ R)
    (hG : ∀ g, φ (of A g) ∈ R) (x : Iwasawa A G) : φ x ∈ R := by
  obtain ⟨U, hU⟩ := exists_factor φ hφ
  have key : ∀ y : Level A U, ∃ z : Iwasawa A G, proj U z = y ∧ φ z ∈ R := fun y => by
    induction y using Level.induction with
    | single g a =>
      refine ⟨algebraMap A _ a * of A g, ?_, by rw [map_mul]; exact R.mul_mem (hA a) (hG g)⟩
      rw [map_mul, proj_algebraMap, proj_of, MonoidAlgebra.single_mul_single, mul_one, QuotientGroup.mk_one, one_mul]
    | add y y' hy hy' =>
      obtain ⟨z, h1, h2⟩ := hy
      obtain ⟨z', h1', h2'⟩ := hy'
      exact ⟨z + z', by rw [map_add, h1, h1'], by rw [map_add]; exact R.add_mem h2 h2'⟩
  obtain ⟨z, hz, hR⟩ := key (proj U x)
  have h : proj U (x - z) = 0 := by rw [map_sub, hz, sub_self]
  have e := hU φ (fun _ => rfl) _ h
  rw [map_sub, sub_eq_zero] at e
  rw [e]; exact hR

theorem exists_eval {p : ℕ} [IsFiniteZpModule p G] [PComplete p A] {A' : Type} [CommRing A'] (f : A →+* A')
    (ψ : Iwasawa A G →+* K) (hψ : ∀ g, IsOfFinOrder (ψ (of A g))) (ι : A' →+* K)
    (hι : ∀ a, ι (f a) = ψ (algebraMap A _ a)) :
    ∃ ev : Iwasawa A' G →+* K, (∀ a', ev (algebraMap A' _ a') = ι a') ∧ (∀ g, ev (of A' g) = ψ (of A g)) ∧
      ev.comp (mapCoeff G f) = ψ := by
  obtain ⟨U, hU⟩ := exists_factor ψ hψ
  have hker : U.toSubgroup ≤ (ψ.toMonoidHom.comp (of A)).ker := fun u hu => by
    have h0 : proj U (of A u - 1) = 0 := by
      rw [map_sub, proj_of, map_one, MonoidAlgebra.one_def, (QuotientGroup.eq_one_iff u).2 hu, sub_self]
    have := hU ψ (fun _ => rfl) _ h0
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  set κ : G ⧸ U.toSubgroup →* K := QuotientGroup.lift U.toSubgroup (ψ.toMonoidHom.comp (of A)) hker
  set ev : Iwasawa A' G →+* K :=
    (MonoidAlgebra.liftNCRingHom ι κ fun _ _ => Commute.all _ _).comp (proj (A := A') U).toRingHom
  have hev1 : ∀ a', ev (algebraMap A' _ a') = ι a' := fun a' => by
    simp [ev, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]
  have hev2 : ∀ g, ev (of A' g) = ψ (of A g) := fun g => by
    simp [ev, proj_of, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single, κ]
  refine ⟨ev, hev1, hev2, (iwasawa_ringHom_ext_of_finiteOrder ψ (ev.comp (mapCoeff G f)) hψ (fun a => ?_) fun g => ?_).symm⟩
  · rw [RingHom.comp_apply, mapCoeff_algebraMap, hev1, hι]
  · rw [RingHom.comp_apply, mapCoeff_of, hev2]
end iw

section roots
open Polynomial
variable {F K : Type} [Field F] [IsAlgClosed F] [CommRing K] [IsDomain K]

theorem root_mem_range (c : F →+* K) (Q : F[X]) (hQ : Q ≠ 0) {α : K} (h : (Q.map c).eval α = 0) : α ∈ c.range := by
  classical
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  rw [← e, Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map, eval_mul, eval_multiset_prod,
    Multiset.map_map] at h
  have hl : c Q.leadingCoeff ≠ 0 := (map_ne_zero c).2 (leadingCoeff_ne_zero.2 hQ)
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left (by simpa using hl)))
  refine ⟨r, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hr
  exact (sub_eq_zero.1 hr).symm

theorem integral_mem_range (c : F →+* K) (P : K[X]) (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ c.range) {α : K}
    (h : P.eval α = 0) : α ∈ c.range := by
  obtain ⟨Q, hQ⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => hc n)
  refine root_mem_range c Q (fun h0 => hP.ne_zero ?_) (hQ ▸ h)
  rw [← hQ, h0, Polynomial.map_zero]
theorem exists_lift_integral {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) {M : Type} [Field M] [IsAlgClosed M] (f : R →+* M) :
    ∃ g : S →+* M, g.comp (algebraMap R S) = f := by
  classical
  haveI hP : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact Ideal.zero_mem _)
  haveI := hQ
  haveI : Q.LiesOver (RingHom.ker f) := ⟨hQP.symm⟩
  letI : Algebra (R ⧸ RingHom.ker f) M := (RingHom.kerLift f).toAlgebra
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker f) M :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective f)
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker f) (S ⧸ Q) :=
    (Module.isTorsionFree_iff_faithfulSMul).2 inferInstance
  haveI : Algebra.IsAlgebraic (R ⧸ RingHom.ker f) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g := IsAlgClosed.lift (R := R ⧸ RingHom.ker f) (S := S ⧸ Q) (M := M)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ?_⟩
  change g (algebraMap (R ⧸ RingHom.ker f) (S ⧸ Q) (Ideal.Quotient.mk _ r)) = f r
  rw [g.commutes]
  rfl
end roots
end ArtinGaloisProofs.IwasawaFiniteOrderFactorization
