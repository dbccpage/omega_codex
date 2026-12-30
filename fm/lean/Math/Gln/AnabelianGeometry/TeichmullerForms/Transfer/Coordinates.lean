import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer

variable {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F} {f : F} {d : ℕ}

theorem formallyEtale_of_isAlgebraic (A L : Type) [CommRing A] [IsDomain A] [Field L] [CharZero L]
    [Algebra A L] [FaithfulSMul A L] [Algebra.IsAlgebraic A L] : Algebra.FormallyEtale A L := by
  let _ := FractionRing.liftAlgebra A L
  have : CharZero (FractionRing A) := (algebraMap (FractionRing A) L).charZero
  have : Algebra.IsAlgebraic (FractionRing A) L :=
    .extendScalars (IsFractionRing.injective A (FractionRing A))
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing A) L
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing A) (nonZeroDivisors A)
  exact .comp A (FractionRing A) L

theorem exists_basis_differentials {x : Fin d → F} (hx : IsTranscendenceBasis Qbar x) :
    ∃ b : Module.Basis (Fin d) F Ω[F⁄Qbar], ∀ i, b i = KaehlerDifferential.D Qbar F (x i) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  let _ := (MvPolynomial.aeval (R := Qbar) x).toRingHom.toAlgebra
  have : IsScalarTower Qbar (MvPolynomial (Fin d) Qbar) F := .of_algHom (MvPolynomial.aeval x)
  have : FaithfulSMul (MvPolynomial (Fin d) Qbar) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hx.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin d) Qbar) F :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hx.1.aevalEquiv (RingEquiv.refl F) rfl).1 hx.isAlgebraic
  have := formallyEtale_of_isAlgebraic (MvPolynomial (Fin d) Qbar) F
  refine ⟨(KaehlerDifferential.isBaseChange_of_formallyEtale Qbar (MvPolynomial (Fin d) Qbar) F).basis
    (KaehlerDifferential.mvPolynomialBasis Qbar (Fin d)), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  exact congrArg _ (MvPolynomial.aeval_X x i)

theorem exists_coordinates {x : Fin d → F} (hx : IsTranscendenceBasis Qbar x) :
    ∃ C : Coordinates F d, C.x = x := by
  obtain ⟨b, hb⟩ := exists_basis_differentials hx
  refine ⟨⟨x, fun i => (b.coord i).compDer (KaehlerDifferential.D Qbar F), hx.isAlgebraic_field,
    fun i j => ?_⟩, rfl⟩
  change b.coord i (KaehlerDifferential.D Qbar F (x j)) = _
  simp [← hb, Finsupp.single_apply, eq_comm]

theorem one_mem_of_pderiv_mem {I : Ideal (MvPolynomial (Fin d) Qbar)}
    (h : ∀ i, ∀ P ∈ I, MvPolynomial.pderiv i P ∈ I) {P} (hP : P ∈ I) (h₀ : P ≠ 0) : 1 ∈ I := by
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with | _ n ih
  by_cases hd : P.totalDegree = 0
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd] at hP h₀
    exact I.eq_top_iff_one.1 (I.eq_top_of_isUnit_mem hP ((Ne.isUnit (by simpa using h₀)).map _))
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ P.support, ∃ i, m i ≠ 0 := by
    simpa only [MvPolynomial.totalDegree_eq_zero_iff, not_forall, exists_prop] using hd
  refine ih _ ?_ (h i P hP) (fun hz => ?_) rfl
  · refine (Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)).2 fun k hk => ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hk
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hk))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
    omega
  · have := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at this
    exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) this.symm

theorem derivation_aeval {x : Fin d → F} {D : Fin d → Derivation Qbar F F}
    (h : ∀ i j, D i (x j) = if i = j then 1 else 0) (i : Fin d) (P : MvPolynomial (Fin d) Qbar) :
    D i (MvPolynomial.aeval x P) = MvPolynomial.aeval x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => by_cases hij : i = j <;> simp_all [eq_comm (a := j)]

theorem algebraicIndependent_of_dual {x : Fin d → F} {D : Fin d → Derivation Qbar F F}
    (h : ∀ i j, D i (x j) = if i = j then 1 else 0) : AlgebraicIndependent Qbar x := by
  refine algebraicIndependent_iff.2 fun P hP => by_contra fun h₀ => ?_
  have := one_mem_of_pderiv_mem (I := RingHom.ker (MvPolynomial.aeval x)) (fun i Q hQ => by
    rw [RingHom.mem_ker] at hQ ⊢
    rw [← derivation_aeval h, hQ, map_zero]) hP h₀
  simp at this

theorem derivation_eval (E : Derivation Qbar F F) {A : Type} [CommRing A] [Algebra A F] (P : Polynomial A)
    (f : F) : E (Polynomial.aeval f P) =
      Polynomial.aeval f P.derivative * E f + P.sum fun n a => E (algebraMap A F a) * f ^ n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul])]
    simp only [map_add, hP, hQ]
    ring
  | monomial n a =>
    rw [Polynomial.sum_monomial_index _ _ (by simp)]
    simp [Polynomial.derivative_monomial]
    ring

namespace Coordinates
variable (C C' : Coordinates F d)

theorem isAlgebraic_adjoin : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range C.x)) F :=
  IntermediateField.isAlgebraic_adjoin_iff_top.1 C.isAlgebraic

theorem isAlgebraic_of_mem {A : Subalgebra Qbar F} (hx : ∀ i, C.x i ∈ A) : Algebra.IsAlgebraic A F :=
  ⟨fun f => (C.isAlgebraic_adjoin.1 f).tower_top_of_subalgebra_le
    (Algebra.adjoin_le (Set.range_subset_iff.2 hx))⟩

theorem isTranscendenceBasis : IsTranscendenceBasis Qbar C.x :=
  (algebraicIndependent_of_dual C.D_x).isTranscendenceBasis_iff_isAlgebraic.2 C.isAlgebraic_adjoin

theorem derivation_ext {E E' : Derivation Qbar F F} (h : ∀ i, E (C.x i) = E' (C.x i)) (f : F) :
    E f = E' f := by
  obtain ⟨b, hb⟩ := exists_basis_differentials C.isTranscendenceBasis
  have : E.liftKaehlerDifferential = E'.liftKaehlerDifferential := b.ext fun i => by simp [hb, h]
  simpa using congr($this (KaehlerDifferential.D Qbar F f))

theorem derivation_apply (E : Derivation Qbar F F) (f : F) : E f = ∑ i, E (C.x i) * C.D i f := by
  simpa using C.derivation_ext (E := E) (E' := ∑ i, E (C.x i) • C.D i)
    (by simp [C.D_x]) f

include C in
theorem countable : Countable F := by
  have step (A B : Type) [CommRing A] [IsDomain A] [Countable A] [Field B] [Algebra A B]
      [Module.IsTorsionFree A B] [Algebra.IsAlgebraic A B] : Countable B :=
    Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max A B).trans (by simp))
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Countable ℚ := Encodable.countable
  have := step ℚ Qbar
  have : Countable (MvPolynomial (Fin d) Qbar) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have := C.isTranscendenceBasis.1.aevalEquiv.surjective.countable
  have := C.isAlgebraic_adjoin
  exact step (Algebra.adjoin Qbar (Set.range C.x)) F

theorem D_mem (hx : ∀ i, C.x i ∈ K) (i : Fin d) (hf : f ∈ K) : C.D i f ∈ K := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  have := C.isAlgebraic
  set L := IntermediateField.adjoin Qbar (Set.range C.x)
  have hL : L ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hx)
  have hD (a : F) (ha : a ∈ L) : C.D i a ∈ K := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      rw [C.D_x]
      split_ifs <;> simp
    | algebraMap c => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | inv a h ha =>
      rw [Derivation.leibniz_inv]
      exact mul_mem (neg_mem (pow_mem (inv_mem (hL h)) _)) ha
    | mul a b h h' ha hb => simpa using add_mem (mul_mem (hL h) hb) (mul_mem (hL h') ha)
  have h := derivation_eval (C.D i) (minpoly L f) f
  have hne := (Algebra.IsSeparable.isSeparable L f).aeval_derivative_ne_zero (minpoly.aeval L f)
  rw [minpoly.aeval, map_zero, eq_comm, add_eq_zero_iff_eq_neg, mul_comm, ← eq_div_iff hne] at h
  rw [h, Polynomial.aeval_eq_sum_range]
  exact div_mem (neg_mem (sum_mem fun n _ => mul_mem (hD _ (Subtype.prop _)) (pow_mem hf n)))
    (sum_mem fun n _ => mul_mem (hL (Subtype.prop _)) (pow_mem hf n))

theorem D_comm (i j : Fin d) (f : F) : C.D i (C.D j f) = C.D j (C.D i f) :=
  sub_eq_zero.1 (C.derivation_ext (E := ⁅C.D i, C.D j⁆) (E' := 0) (fun k => by
    rw [Derivation.commutator_apply, C.D_x, C.D_x]
    split_ifs <;> simp) f)

theorem map_D (σ : F ≃+* F) (hσ : ∀ i, σ (C.x i) = C.x i) (i : Fin d) (f : F) :
    σ (C.D i f) = C.D i (σ f) := by
  let E : Derivation Qbar F F := Derivation.mk'
    { toFun := fun f => σ.symm (C.D i (σ f))
      map_add' := by simp
      map_smul' := fun c f => σ.injective (by simp [Algebra.smul_def, apply_algebraMap σ]) } (by simp)
  rw [C.derivation_ext (E' := E) fun j => by simp [E, hσ, C.D_x]]
  simp [E]

@[simp] theorem jacobian_x : C.jacobian C.x = 1 := by
  simp only [jacobian, C.D_x]
  exact Matrix.det_one

theorem jacobian_eq_mul (y : Fin d → F) : C.jacobian y = C.jacobian C'.x * C'.jacobian y := by
  simp only [jacobian, ← Matrix.det_mul]
  congr 1
  ext i j
  exact C'.derivation_apply _ _

theorem jacobian_ne_zero : C.jacobian C'.x ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((C.jacobian_eq_mul C' C.x).symm.trans C.jacobian_x)

theorem jacobian_mem_of_forall {A : Subalgebra Qbar F} {y : Fin d → F} (h : ∀ i j, C.D i (y j) ∈ A) :
    C.jacobian y ∈ A := by
  rw [jacobian, Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem jacobian_mem (hx : ∀ i, C.x i ∈ K) {y : Fin d → F} (hy : ∀ i, y i ∈ K) : C.jacobian y ∈ K :=
  C.jacobian_mem_of_forall (A := K.toSubalgebra) fun i j => C.D_mem hx i (hy j)

theorem jacobian_update (i : Fin d) (f : F) :
    C.jacobian (Function.update C'.x i f) = C.jacobian C'.x * C'.D i f := by
  rw [C.jacobian_eq_mul C']
  congr 1
  have := Matrix.cramer_apply (1 : Matrix (Fin d) (Fin d) F) (fun j => C'.D j f) i
  rw [Matrix.cramer_one] at this
  refine Eq.trans (congrArg Matrix.det ?_) this.symm
  ext j k
  by_cases h : k = i <;> simp [h, C'.D_x, Matrix.one_apply]

include C in
theorem exists_of_dual {y : Fin d → F} {D : Fin d → Derivation Qbar F F}
    (h : ∀ i j, D i (y j) = if i = j then 1 else 0) : ∃ C' : Coordinates F d, C'.x = y ∧ C'.D = D :=
  ⟨⟨y, D, ((algebraicIndependent_of_dual h).isTranscendenceBasis_of_trdeg_le_of_finite
    C.isTranscendenceBasis.cardinalMk_eq_trdeg.ge).isAlgebraic_field, h⟩, rfl, rfl⟩

theorem exists_of_jacobian_ne_zero {y : Fin d → F} (h : C.jacobian y ≠ 0) :
    ∃ C' : Coordinates F d, C'.x = y := by
  refine (C.exists_of_dual (D := fun i => ∑ k, (Matrix.of fun i j => C.D i (y j))⁻¹ i k • C.D k)
    fun i j => ?_).imp fun _ => And.left
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr($(Matrix.nonsing_inv_mul _ h.isUnit) i j)

theorem one_mem_of_D_mem {A : Subalgebra Qbar F} (hx : ∀ i, C.x i ∈ A) (hD : ∀ i, ∀ f ∈ A, C.D i f ∈ A)
    {I : Ideal A} (hI : ∀ i, ∀ a ∈ I, ⟨C.D i a, hD i a a.2⟩ ∈ I) {a : A} (ha : a ∈ I) (h₀ : a ≠ 0) :
    1 ∈ I := by
  let φ := MvPolynomial.aeval (R := Qbar) fun i => (⟨C.x i, hx i⟩ : A)
  have hφ (P) : (φ P : F) = MvPolynomial.aeval C.x P := MvPolynomial.comp_aeval_apply _ A.val P
  let _ := φ.toRingHom.toAlgebra
  have halg : IsAlgebraic (MvPolynomial (Fin d) Qbar) a :=
    .of_ringHom_of_comp_eq C.isTranscendenceBasis.1.aevalEquiv A.val (C.isAlgebraic_adjoin.1 _)
      (AlgEquiv.surjective _) Subtype.val_injective (RingHom.ext fun P => (hφ P).symm)
  obtain ⟨P, hP, hdvd⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h₀)
  have := one_mem_of_pderiv_mem (I := I.comap φ) (fun i Q hQ => by
    rw [Ideal.mem_comap] at hQ ⊢
    convert hI i _ hQ using 1
    exact Subtype.ext (by simp only [hφ, derivation_aeval C.D_x])) (I.mem_of_dvd hdvd ha) hP
  simpa using this

end Coordinates
end MainClauses.AnabelianReciprocity.Forms.Transfer
