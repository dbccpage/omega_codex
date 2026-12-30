module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.BoundaryRadical
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.TranscendenceDegree
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Boundary
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.LowerBound
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.PolynomialSimple
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

section Dimension

private theorem ringKrullDim_le_of_isIntegral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem ringKrullDim_le_of_isIntegral_of_injective (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem ringKrullDim_le_of_trdeg_le (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := ringKrullDim_le_of_isIntegral _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem le_ringKrullDim_of_le_trdeg (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have htr := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at htr
  have hs : m ≤ s := by
    have := h.trans htr.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := ringKrullDim_le_of_isIntegral_of_injective _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem derivation_aeval [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem algebraicIndependent_of_det_ne_zero [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (hdet : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra hne
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with hJ
    set v : ι → H := fun s => aeval x (pderiv s p) with hv
    have hvJ : Matrix.vecMul v J = 0 := by
      funext t
      have h := derivation_aeval (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, hJ, Matrix.of_apply, Pi.zero_apply, hv]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) hvJ
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left hdet
  have h1 := (Ideal.eq_top_iff_one _).mp (SmoothFamily.eq_top_of_pderiv_mem _ hstab hne)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section Forms

variable {g : ℕ}

private theorem isFormOfDegree_zero' (d : ℕ) : IsFormOfDegree d (0 : BaseRing g) :=
  ⟨0, fun x => by simp⟩

private theorem isFormOfDegree_one' : IsFormOfDegree 0 (1 : BaseRing g) := by
  simpa using isFormOfDegree_algebraMap (g := g) 1

private theorem isFormOfDegree_pow' {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (n : ℕ) :
    IsFormOfDegree (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using isFormOfDegree_one' (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem isFormOfDegree_aeval_monomial' {σ : Type*} {w : σ → ℕ} {v : σ → BaseRing g}
    (hv : ∀ s, IsFormOfDegree (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    IsFormOfDegree (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : IsFormOfDegree (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using isFormOfDegree_one' (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (isFormOfDegree_pow' (hv a) (u a)).mul ih
  have hc : IsFormOfDegree 0 (algebraMap ℚ (BaseRing g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (BaseRing g)]
    exact isFormOfDegree_algebraMap _
  simpa using hc.mul h

private theorem isFormOfDegree_aeval' {σ : Type*} {w : σ → ℕ} {v : σ → BaseRing g}
    (hv : ∀ s, IsFormOfDegree (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : IsFormOfDegree m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (IsFormOfDegree m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (isFormOfDegree_zero' m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact isFormOfDegree_aeval_monomial' hv u _

private theorem sum_weightedHomogeneousComponent_image {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_weightedHomogeneousComponent_eq_zero' {σ : Type*} {w : σ → ℕ}
    {v : σ → BaseRing g} (hv : ∀ s, IsFormOfDegree (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, sum_weightedHomogeneousComponent_image, hp]
    exact IsFormOfDegree.eq_zero_of_sum_eq_zero
      (fun k _ => isFormOfDegree_aeval' hv (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end Forms

section Degenerate

variable {g' M : ℕ}

private theorem isFormOfDegree_degenerateEval_thetaSubst (s : SubstData (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (Characteristic (g' + 1) M)) :
    IsFormOfDegree (thetaPolyWeight (g' + 1) M o) (degenerateEval M j (thetaSubst s (X o))) := by
  cases o with
  | none =>
    simpa [thetaSubst, degenerateEval, thetaPolyWeight] using isFormOfDegree_algebraMap (g := g') (levelRoot M)
  | some a =>
    have h1 : IsFormOfDegree 0 (algebraMap ℂ (BaseRing g') (levelRoot M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact isFormOfDegree_algebraMap _
    have h2 : IsFormOfDegree 1 (if ((s.1 a).1 j : ℕ) = 0 then thetaNull M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact isFormOfDegree_thetaNull M _
      · exact isFormOfDegree_zero' 1
    simpa [thetaSubst, degenerateEval, thetaPolyWeight] using h1.mul h2

private theorem degenerateEval_thetaSubst_component (s : SubstData (g' + 1) M) (j : Fin (g' + 1))
    {r : ThetaPoly (g' + 1) M} (hr : degenerateEval M j (thetaSubst s r) = 0) (m : ℕ) :
    degenerateEval M j (thetaSubst s (weightedHomogeneousComponent (thetaPolyWeight (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((degenerateEval M j).comp (thetaSubst s))
  have hr' : ((degenerateEval M j).comp (thetaSubst s)) r = 0 := hr
  rw [hφ] at hr'
  have := aeval_weightedHomogeneousComponent_eq_zero'
    (fun o => isFormOfDegree_degenerateEval_thetaSubst s j o) hr' m
  change ((degenerateEval M j).comp (thetaSubst s)) _ = 0
  rw [hφ]
  exact this

private theorem degenerateEval_eq_thetaEval (j : Fin (g' + 1)) :
    degenerateEval M j = (thetaEval g' M).comp (aeval fun o : Option (Characteristic (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [degenerateEval, thetaEval]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [degenerateEval, thetaEval, h]

private theorem degenerateEval_mem_modularRing (j : Fin (g' + 1)) (r : ThetaPoly (g' + 1) M) :
    degenerateEval M j r ∈ modularRing g' M := by
  rw [degenerateEval_eq_thetaEval]
  exact thetaEval_mem_modularRing M _

end Degenerate

private theorem card_siegelIndex' (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_baseIndex_succ (g' : ℕ) :
    Fintype.card (BaseIndex (g' + 1)) = Fintype.card (BaseIndex g') + (g' + 1) := by
  simp only [Fintype.card_option, card_siegelIndex']
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem exists_frameForm_ne_zero_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∃ f : Frame g M, frameForm M f ≠ 0 := by
  obtain ⟨K, -, hJ⟩ := exists_exp_le_norm_frameJacobian_of_analyticGood g hL.pos_c
  obtain ⟨C, hC, hCJ⟩ := hJ M hL.pos hL.analyticGood
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reducesTo le_rfl (siegelMatrix t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hCJ _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, frameJacobian M (Γ.act (siegelMatrix t)) f ≠ 0 := by
    by_contra! h0
    have h0' : frameJacobian M (Γ.act (siegelMatrix t)) = 0 := funext h0
    rw [h0', norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_baseOpen hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := frameForm_apply M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem algebraicIndependent_thetaNull {g M : ℕ} (f : Frame g M) (hf : frameForm M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => thetaNull M (f t) := by
  classical
  refine algebraicIndependent_of_det_ne_zero (L := ℂ) _
    (fun t => Preliminaries₃.smoothRing.derivation (baseOpen g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : Preliminaries₃.smoothRing.jacobian (fun t => thetaNull M (f t)) = 0 := by
    rw [Preliminaries₃.smoothRing.jacobian]
    convert h0
  simp [frameForm, modularJacobian, h1]

private theorem two_le_height_of (hB : Ring.CodimTwoOfBoundary) {g' M : ℕ} (hg' : 1 ≤ g')
    (hrad : ∀ r : SubstData (g' + 1) M → Fin (g' + 1) → ThetaPoly (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) →
        (∀ s j, degenerateEval M j (thetaSubst s (r s j)) = 0) →
        (⟨thetaEval (g' + 1) M (∏ s, ∏ j, r s j), thetaEval_mem_modularRing M _⟩ : modularRing (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M //
            IsParityTransversal σ} => transversalElement M σ.1)).radical)
    (htr : ModularTranscendence (g' + 1) M) (htr' : ModularTranscendence g' M)
    (f : Frame (g' + 1) M) (hf : frameForm M f ≠ 0) (P : ThetaPresentation (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (hQσ : ∀ σ, IsParityTransversal σ → ∀ x : P.ring,
      (x : BaseField (g' + 1)) = algebraMap (BaseRing (g' + 1)) (BaseField (g' + 1)) (transversalElement M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (BaseRing (g' + 1)) (BaseField (g' + 1)) with hι
  have hmod : ∀ F ∈ modularRing (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.le_adjoin (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : ThetaPoly (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (thetaEval (g' + 1) M)).codRestrict P.ring fun r => hmod _ (thetaEval_mem_modularRing M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let Θs : ThetaPoly (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have hΘs : Function.Surjective Θs := Θ.rangeRestrict_surjective
  have hθmem : ∀ a : Characteristic (g' + 1) M, thetaField M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : Characteristic (g' + 1) M → P.ring := fun a => ⟨thetaField M a, hθmem a⟩
  have hθS : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', thetaEval, thetaField, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.allGen)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective Θs hΘs
  have hevS : ∀ p : MvPolynomial (Characteristic (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (hθS a)
  let φ : MvPolynomial (Characteristic (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S hevS
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (BaseField (g' + 1))) (thetaField M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.allGen) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, hθS a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, hq0⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.allGen (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans hq0
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => Θs (X (some (f t))) := by
    have h := (algebraicIndependent_thetaNull f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (thetaEval (g' + 1) M (X (some (f t)))) = ι (thetaNull M (f t))
    simp [thetaEval]
  have hlow : (Fintype.card (BaseIndex (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine le_ringKrullDim_of_le_trdeg ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have hup : ringKrullDim S ≤ Fintype.card (BaseIndex (g' + 1)) :=
    ringKrullDim_le_of_trdeg_le ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.trdeg_ring_le htr))
  have := hQ
  have key : ∃ (s : SubstData (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, degenerateEval M j (thetaSubst s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : ThetaPoly (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) ∧
        degenerateEval M j (thetaSubst s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, hrQ⟩ := hcon s j
      by_contra! hall
      apply hrQ
      rw [← sum_weightedHomogeneousComponent_image (thetaPolyWeight (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        hall _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (degenerateEval_thetaSubst_component s j hr0 m)
    choose r hrh hr0 hrQ using hhom
    obtain ⟨n, hn⟩ := hrad r hrh hr0
    let ψ : modularRing (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (modularRing (g' + 1) M).val).codRestrict P.ring fun F => hmod _ F.2
    have hspan : Ideal.span (Set.range fun σ : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M //
        IsParityTransversal σ} => transversalElement M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact hQσ σ.1 σ.2 _ rfl
    have hpow := hspan hn
    rw [Ideal.mem_comap, map_pow] at hpow
    have hprod := hQ.mem_of_pow_mem n hpow
    have heq : ψ ⟨thetaEval (g' + 1) M (∏ s, ∏ j, r s j), thetaEval_mem_modularRing M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at hprod
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact hrQ s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (degenerateEval M j).comp (thetaSubst s)
  let I : Ideal S := (RingHom.ker Ψ).map Θs
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map Θs).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (ThetaPoly (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp Θs.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp hΘs))
  have hΨmem : ∀ q : ThetaPoly (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ modularRing g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact degenerateEval_mem_modularRing j _
  let Ψ' := (Ideal.kerLiftAlg Ψ).codRestrict (modularRing g' M) hΨmem
  have hΨ' : Function.Injective Ψ' := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (ThetaPoly (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial Ψ'.toRingHom
  have hdimq : ringKrullDim (ThetaPoly (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (BaseIndex g') :=
    ringKrullDim_le_of_trdeg_le ℚ _ ((trdeg_le_of_injective Ψ' hΨ').trans htr')
  have hcard := card_baseIndex_succ g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (BaseIndex g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans hdimq
      _ ≤ Fintype.card (BaseIndex (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := hlow
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (BaseIndex (g' + 1)) := le_antisymm hup hlow
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem ThetaPresentation.two_le_height_of_levelGood (hB : Ring.CodimTwoOfBoundary) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : LevelGood g c M) (hF : ∀ g' ≤ g, ModularFactsAt g' M) :
    ∀ (P : ThetaPresentation g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, IsParityTransversal σ → ∀ x : P.ring,
        (x : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ hQσ
  obtain ⟨f, hf0⟩ := exists_frameForm_ne_zero_of_levelGood hL
  exact two_le_height_of hB (by omega) (thetaEval_prod_mem_radical_of_levelGood (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f hf0 P Q hQ hQσ

theorem ThetaPresentation.two_le_height (hB : Ring.CodimTwoOfBoundary) (hr : ExactReduction) (hf : ModularFacts)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : ThetaPresentation g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, IsParityTransversal σ → ∀ x : P.ring,
          (x : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := exists_levelGood hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM hM₀ h4 => ?_⟩
  refine ThetaPresentation.two_le_height_of_levelGood hB hg (hM₁ M (le_of_max_le_left hM₀) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right hM₀)

end AbcNumberFields.ThetaHeights
