import Gln.ForMathlib.CommutativeAlgebra.Localization.Specialization
import Gln.ForMathlib.Field.Transcendence.Dimension
import Gln.ForMathlib.Field.Embedding

open Cardinal IntermediateField MvPolynomial Set

universe u

theorem AlgebraicIndependent.specializesOver {R A B σ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {x : σ → A} (hx : AlgebraicIndependent R x)
    (y : σ → B) : SpecializesOver R x y := fun q hq => by
  rw [hx.eq_zero_of_aeval_eq_zero q hq, map_zero]

theorem SpecializesOver.aeval_div {R K L σ τ : Type*} [CommRing R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] {x : σ → K} {y : σ → L} (hxy : SpecializesOver R x y)
    (a b : τ → MvPolynomial σ R) (hb : ∀ t, MvPolynomial.aeval y (b t) ≠ 0) :
    SpecializesOver R (fun t => MvPolynomial.aeval x (a t) / MvPolynomial.aeval x (b t))
      fun t => MvPolynomial.aeval y (a t) / MvPolynomial.aeval y (b t) := by
  have quotient (q : MvPolynomial τ R) : ∃ A B : MvPolynomial σ R, B.aeval y ≠ 0 ∧
      q.aeval (fun t ↦ (a t).aeval x / (b t).aeval x) = A.aeval x / B.aeval x ∧
      q.aeval (fun t ↦ (a t).aeval y / (b t).aeval y) = A.aeval y / B.aeval y := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 1, by simp⟩
    | add q q' hq hq' =>
      obtain ⟨A, B, ne, at_x, at_y⟩ := hq
      obtain ⟨A', B', ne', at_x', at_y'⟩ := hq'
      exact ⟨A * B' + B * A', B * B', by simp [*, div_add_div, mt (hxy B) ne, mt (hxy B') ne']⟩
    | mul_X q t hq =>
      obtain ⟨A, B, ne, at_x, at_y⟩ := hq
      exact ⟨A * a t, B * b t, by simp [*, div_mul_div_comm]⟩
  intro q hq
  obtain ⟨A, B, ne, at_x, at_y⟩ := quotient q
  have numerator : A.aeval x = 0 := by simpa [at_x, mt (hxy B) ne] using hq
  rw [at_y, hxy A numerator, zero_div]

theorem IsIntegrallyClosedIn.of_forall_specializesOver_conjugate (C : Type*) {K L M σ : Type*}
    [Field K] [CharZero K] [Field C] [Field L] [Field M] [Algebra K C] [Algebra K L] [Algebra K M]
    [Algebra C M] [IsScalarTower K C M] [IsIntegrallyClosedIn C M] (i : L →ₐ[K] M) {x : σ → L}
    (top : adjoin K (range x) = ⊤)
    (h : ∀ g : M →ₐ[K] AlgebraicClosure M, SpecializesOver C (i ∘ x) (g ∘ i ∘ x)) :
    IsIntegrallyClosedIn K L := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K L).injective, fun {a} ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := algebraMap_eq_of_integral (R := C) (ha.map i).tower_top
  obtain ⟨p, q, ne, eq⟩ := exists_aeval_ne_zero_eq_div (top.ge (mem_top (x := a)))
  let j := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  have value {N} [Field N] [Algebra K N] [Algebra C N] [IsScalarTower K C N] (f : L →ₐ[K] N) :
      aeval (f ∘ x) (p.map (algebraMap K C) - .C c * q.map (algebraMap K C)) = 0 ↔
        f a = algebraMap C N c := by
    simp [aeval_map_algebraMap, Function.comp_def, ← comp_aeval_apply,
      ← (eq_div_iff ne).1 eq, ne, sub_eq_zero]
  have fixed (g : M →ₐ[K] AlgebraicClosure M) : g (i a) = j (algebraMap C M c) :=
    (value (g.comp i)).1 (h g _ ((value i).2 hc.symm))
  rw [hc] at fixed
  obtain ⟨b, eq : j (algebraMap K M b) = j (i a)⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun g ↦ fixed (g.toAlgHom.comp j)
  exact ⟨b, i.injective ((i.commutes b).trans (j.injective eq))⟩

theorem SpecializesOver.of_sumElim {k K L β σ : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] {c : β → K} {x y : σ → L}
    (h : SpecializesOver k (Sum.elim x (algebraMap K L ∘ c)) (Sum.elim y (algebraMap K L ∘ c)))
    (top : adjoin k (range c) = ⊤) : SpecializesOver K x y := by
  let φ := MvPolynomial.aeval (R := k) c
  have : IsFractionRing φ.range K := φ.range.val.isFractionRing_of_adjoin_eq_top
    Subtype.val_injective top (range_subset_iff.2 fun b ↦ ⟨⟨_, X b, rfl⟩, aeval_X ..⟩)
  refine extendScalars_of_isLocalization (fun P ↦ ?_) (nonZeroDivisors φ.range) K
  obtain ⟨Q, rfl⟩ := ((map_surjective φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective).comp
    (sumAlgEquiv k σ β).surjective) P
  have value (z : σ → L) : MvPolynomial.aeval (Sum.elim z (algebraMap K L ∘ c)) Q =
      MvPolynomial.aeval z ((sumAlgEquiv k σ β Q).map φ.rangeRestrict.toRingHom) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [← IsScalarTower.algebraMap_apply]
    | add => simp [*]
    | mul_X _ i => cases i <;> simp [*, φ, IsScalarTower.algebraMap_apply φ.range K L]
  simpa only [value] using! h Q

variable {K L M : Type u} {σ τ : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

theorem SpecializesOver.exists_algHom_comp_eq {x : σ → L} {y : σ → M} (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) (top : adjoin K (range x) = ⊤) : ∃ f : L →ₐ[K] M, f ∘ x = y := by
  obtain ⟨f, hf⟩ := AlgHom.exists_comp_eq_of_ker_eq (Ideal.ext fun q ↦ ⟨hxy q, hyx q⟩) top
    (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X x i⟩)
  exact ⟨f, funext fun i ↦ by simpa using hf (X i)⟩

theorem SpecializesOver.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hxy : SpecializesOver K x y) (hyx : SpecializesOver K y x) : ∃ τ : Gal(L/K), τ ∘ x = y := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType
    (Ideal.ext fun q ↦ ⟨hxy q, hyx q⟩)
  exact ⟨τ, funext fun i ↦ by simpa using hτ (X i)⟩

theorem SpecializesOver.symm_of_pointDim_le [Finite σ] {x : σ → L} {y : σ → M}
    (hxy : SpecializesOver K x y) (hdim : pointDim K x ≤ pointDim K y) :
    SpecializesOver K y x := by
  obtain ⟨φ, hφ⟩ := hxy.exists_algHom
  let x' (i : σ) : Algebra.adjoin K (range x) := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain rfl : φ ∘ x' = y := funext hφ
  obtain ⟨T, card_eq, independent, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) (φ ∘ x')
  have basis : IsTranscendenceBasis K fun t : T ↦ x' t :=
    (AlgebraicIndependent.of_comp φ independent).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simpa [trdeg_algebraAdjoin_eq_pointDim, card_eq])
  have injective : Function.Injective φ := basis.injective_of_algebraicIndependent_comp independent
  exact (of_injective x' φ injective).trans (algHom_comp x' (Subalgebra.val _))

theorem aeval_eq_zero_of_forall_specializesOver (L : Type*) {R : Type*} [Field L] [IsAlgClosed L]
    [Algebra K L] [CommRing R] [IsDomain R] [Algebra K R] [Finite σ] {x : σ → R}
    {q : MvPolynomial σ K} (hq : ∀ a : σ → L, SpecializesOver K x a → aeval a q = 0) :
    aeval x q = 0 := by
  let P : Ideal (MvPolynomial σ K) := RingHom.ker (aeval x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have mem : q ∈ vanishingIdeal K (zeroLocus L P) := hq
  rwa [IsPrime.vanishingIdeal_zeroLocus] at mem

namespace IntermediateField.LinearDisjoint

variable {E W : IntermediateField K L} {x : σ → L} {y : τ → L}

open Algebra.TensorProduct in
theorem specializesOver_sumElim {C M : Type*} [Field C] [CommRing M] [Algebra K C] [Algebra C L]
    [IsScalarTower K C L] [Algebra K M] [Algebra C M] [IsScalarTower K C M] (h : E.LinearDisjoint W)
    (hx : ∀ i, x i ∈ E) (hC : ∀ c, algebraMap C L c ∈ W) (hy : ∀ j, y j ∈ W) {a : σ → M} {b : τ → M}
    (hxa : SpecializesOver K x a) (hyb : SpecializesOver C y b) :
    SpecializesOver C (Sum.elim x y) (Sum.elim a b) := by
  obtain ⟨φ, hφ⟩ := hxa.exists_algHom
  obtain ⟨ψ, hψ⟩ := hyb.exists_algHom
  let A := Algebra.adjoin K (range x)
  let B := Algebra.adjoin C (range y)
  have B_le : B.restrictScalars K ≤ W.toSubalgebra :=
    Algebra.adjoin_le (S := ⟨W.toSubsemiring, hC⟩) (range_subset_iff.2 hy)
  have disjoint : (B.restrictScalars K).LinearDisjoint A :=
    (linearDisjoint_iff'.1 h).symm.of_le_of_flat_right B_le
      (Algebra.adjoin_le (range_subset_iff.2 hx))
  let z : σ ⊕ τ → TensorProduct K B A :=
    Sum.elim (fun i => 1 ⊗ₜ ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
      fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ ⊗ₜ 1
  have hzxy : productLeftAlgHom B.val A.val ∘ z = Sum.elim x y := by
    ext (i | j) <;> simp [z]
  have hzab : productLeftAlgHom ψ φ ∘ z = Sum.elim a b := by
    ext (i | j) <;> simp [z, hφ, hψ]
  rw [← hzxy, ← hzab]
  exact (SpecializesOver.of_injective z _ disjoint.injective).trans (.algHom_comp z _)

end IntermediateField.LinearDisjoint
