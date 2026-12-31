import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement
section

namespace CellEstimates.HeckeCongruences
open scoped ComplexConjugate IntermediateField

lemma conj_eq_pow {z : ℂ} {N : ℕ} (hN : N ≠ 0) (h : z ^ N = 1) : conj z = z ^ (N - 1) := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hN
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  apply mul_left_cancel₀ h0
  rw [Complex.mul_conj', h1, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hN), h]; simp

lemma exists_conj {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) (x : cyc ζ) :
    ∃ y : cyc ζ, ∀ s : cyc ζ →+* ℂ, s y = conj (s x) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = ζ := hx
    refine ⟨(⟨x, Algebra.subset_adjoin rfl⟩ : cyc x) ^ (N - 1), fun s => ?_⟩
    rw [map_pow, conj_eq_pow hN]
    rw [← map_pow, ← s.map_one]; congr 1; exact Subtype.ext h
  | algebraMap r =>
    refine ⟨(r : cyc ζ), fun s => ?_⟩
    have : (⟨algebraMap ℤ ℂ r, Subalgebra.algebraMap_mem _ r⟩ : cyc ζ) = (r : cyc ζ) :=
      Subtype.ext (by simp)
    rw [this]; simp
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨a + b, fun s => ?_⟩
    rw [map_add, ha, hb, ← map_add, ← map_add]; rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨a * b, fun s => ?_⟩
    rw [map_mul, ha, hb, ← map_mul, ← map_mul]; rfl

lemma zeta_int {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) : IsIntegral ℤ ζ :=
  IsIntegral.of_pow (Nat.pos_of_ne_zero hN) (h ▸ isIntegral_one)

lemma cyc_int {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) (x : cyc ζ) :
    IsIntegral ℤ (x : ℂ) :=
  adjoin_le_integralClosure (zeta_int hN h) x.2

lemma cyc_mem {ζ : ℂ} (x : cyc ζ) : (x : ℂ) ∈ ℚ⟮ζ⟯ := by
  have : cyc ζ ≤ (ℚ⟮ζ⟯).toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (by
      rintro _ rfl; exact IntermediateField.mem_adjoin_simple_self ℚ _)
  exact this x.2

lemma eq_zero_of_small {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) (z : cyc ζ)
    (hz : ∀ s : cyc ζ →+* ℂ, ‖s z‖ < 1) : z = 0 := by
  haveI : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (zeta_int hN h).tower_top
  haveI : NumberField ℚ⟮ζ⟯ := {}
  let i : cyc ζ →+* ℚ⟮ζ⟯ := (cyc ζ).val.toRingHom.codRestrict ℚ⟮ζ⟯ cyc_mem
  by_contra h0
  have h1 : i z ≠ 0 := fun hh => h0 (Subtype.ext (congrArg (fun u : ℚ⟮ζ⟯ => (u : ℂ)) hh))
  have h2 : IsIntegral ℤ (i z) :=
    (isIntegral_algebraMap_iff (A := ℚ⟮ζ⟯) (B := ℂ)).mp (cyc_int hN h z)
  obtain ⟨n, hn, h3⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one ℚ⟮ζ⟯ ℂ h1 h2
    fun φ => (hz (φ.comp i)).le
  have h4 : (z : ℂ) ^ n = 1 := congrArg Subtype.val h3
  exact (hz (cyc ζ).val.toRingHom).ne (Complex.norm_eq_one_of_pow_eq_one h4 hn.ne')

lemma cyc_finite {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) : Module.Finite ℤ (cyc ζ) :=
  Module.Finite.iff_fg.mpr (zeta_int hN h).fg_adjoin_singleton

lemma cyc_dedekind {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (h : IsPrimitiveRoot ζ N) :
    IsDedekindDomain (cyc ζ) := by
  haveI : NeZero N := ⟨hN⟩
  haveI : IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯ := by
    change IsCyclotomicExtension {N} ℚ (ℚ⟮ζ⟯).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((zeta_int hN h.pow_eq_one).tower_top (A := ℚ)).isAlgebraic]
    exact h.adjoin_isCyclotomicExtension ℚ
  haveI : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (zeta_int hN h.pow_eq_one).tower_top
  let ζ' : ℚ⟮ζ⟯ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h' : IsPrimitiveRoot ζ' N := IsPrimitiveRoot.coe_submonoidClass_iff.mp h
  haveI := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton h'
  haveI : IsDedekindDomain (Algebra.adjoin ℤ {ζ'}) :=
    IsIntegralClosure.isDedekindDomain ℤ ℚ ℚ⟮ζ⟯ _
  let v : ℚ⟮ζ⟯ →ₐ[ℤ] ℂ := (ℚ⟮ζ⟯).val.restrictScalars ℤ
  have e := (Algebra.adjoin ℤ {ζ'}).equivMapOfInjective v Subtype.val_injective
  have he : (Algebra.adjoin ℤ {ζ'}).map v = cyc ζ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
  rw [he] at e
  haveI := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  haveI := IsIntegrallyClosed.of_equiv e.toRingEquiv
  haveI := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  exact {}

end CellEstimates.HeckeCongruences
end
section

namespace CellEstimates.HeckeCongruences
open scoped TensorProduct

lemma inj_of_int {A B : Type} [CommRing A] [IsDomain A] [Algebra.IsIntegral ℤ A] [Field B]
    [CharZero B] (f : A →+* B) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (eq_bot_iff.mpr fun n hn => ?_)
  simpa [Ideal.mem_comap, RingHom.mem_ker] using hn

lemma exists_algEquiv (A M N : Type) [CommRing A] [IsDomain A] [Algebra.IsIntegral ℤ A]
    [Field M] [Field N] [IsAlgClosed M] [IsAlgClosed N] [CharZero M] [CharZero N] [Algebra A M]
    [Algebra A N] (e₀ : M ≃+* N) :
    ∃ σ : M ≃+* N, ∀ a, σ (algebraMap A M a) = algebraMap A N a := by
  haveI : FaithfulSMul A M := (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj_of_int _)
  haveI : FaithfulSMul A N := (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj_of_int _)
  haveI : CharZero A := RingHom.charZero (algebraMap A M)
  obtain ⟨s, hv⟩ := exists_isTranscendenceBasis ℤ M
  have hw := e₀.toIntAlgEquiv.isTranscendenceBasis hv
  rw [Algebra.IsIntegral.isTranscendenceBasis_iff ℤ A] at hv hw
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let e := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv M N e.toRingEquiv, fun a => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap M N e.toRingEquiv (algebraMap A _ a)
  rw [← IsScalarTower.algebraMap_apply] at this
  rw [this]
  exact congrArg Subtype.val (e.commutes a)

lemma exists_aut {A : Type} [CommRing A] [IsDomain A] [Algebra.IsIntegral ℤ A]
    (i j : A →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (i a) = j a :=
  @exists_algEquiv A ℂ ℂ _ _ _ _ _ _ _ _ _ i.toAlgebra j.toAlgebra (RingEquiv.refl ℂ)

section
variable {O : Type} [CommRing O] [IsDomain O] [Algebra.IsIntegral ℤ O] [Algebra O ℂ]

lemma exists_aut_alg {A : Type} [CommRing A] [IsDomain A] [Algebra O A]
    (hA : (Int.castRingHom A).IsIntegral)
    (i j : A →ₐ[O] ℂ) : ∃ σ : ℂ ≃ₐ[O] ℂ, ∀ a, σ (i a) = j a := by
  haveI : Algebra.IsIntegral ℤ A := ⟨hA⟩
  obtain ⟨σ, h⟩ := exists_aut i.toRingHom j.toRingHom
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun x => ?_, h⟩
  rw [← i.commutes]; exact (h _).trans ((j.commutes x).trans (i.commutes x).symm)

lemma dom_lift {D : Type} [CommRing D] [IsDomain D] [Algebra O D]
    (hint : (Int.castRingHom D).IsIntegral) (h0 : ∀ n : ℤ, (n : D) = 0 → n = 0) :
    ∃ χ : D →ₐ[O] ℂ, Function.Injective χ := by
  haveI : Algebra.IsIntegral ℤ D := ⟨hint⟩
  haveI : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj_of_int _)
  haveI : FaithfulSMul O D := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (eq_bot_iff.mpr fun n hn => h0 n ?_)
    simpa [Ideal.mem_comap, RingHom.mem_ker] using hn
  haveI : Algebra.IsIntegral O D := Algebra.IsIntegral.tower_top (R := ℤ)
  let χ : D →ₐ[O] ℂ := IsAlgClosed.lift
  exact ⟨χ, inj_of_int χ.toRingHom⟩

lemma int_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {x : A}
    (h : (Int.castRingHom A).IsIntegralElem x) : (Int.castRingHom B).IsIntegralElem (f x) :=
  map_isIntegral_int f h

lemma min_prime_lift {R : Type} [CommRing R] [Algebra O R]
    (hint : (Int.castRingHom R).IsIntegral)
    (htf : ∀ n : ℤ, n ≠ 0 → (n : R) ∈ nonZeroDivisors R) {q : Ideal R}
    (hq : q ∈ minimalPrimes R) : ∃ χ : R →ₐ[O] ℂ, ∀ x, χ x = 0 ↔ x ∈ q := by
  haveI : q.IsPrime := hq.1.1
  obtain ⟨χ, hχ⟩ := dom_lift (O := O) (D := R ⧸ q)
    (fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact int_map _ (hint y))
    (fun n hn => by
      by_contra h0
      refine notMem_nonZeroDivisors_of_mem_mem_minimalPrimes ?_ hq (htf n h0)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using hn)
  refine ⟨χ.comp (Ideal.Quotient.mkₐ O q), fun x => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ hχ

omit [IsDomain O] [Algebra.IsIntegral ℤ O] in
lemma lies_over {R : Type} [CommRing R] [Algebra O R] (hint : (Int.castRingHom R).IsIntegral)
    (χ : R →ₐ[O] ℂ) (P : Ideal R) [P.IsPrime] (h : ∀ x, χ x = 0 → x ∈ P) :
    ∃ l : Ideal (integralClosure ℤ ℂ), l.IsMaximal ∧ ∀ x ∈ P, ∃ z ∈ l, (z : ℂ) = χ x := by
  let χ₀ : R →+* integralClosure ℤ ℂ := χ.toRingHom.codRestrict _ fun x =>
    int_map χ.toRingHom (hint x)
  letI := χ₀.toAlgebra
  haveI : Algebra.IsIntegral R (integralClosure ℤ ℂ) := ⟨fun z =>
    RingHom.IsIntegralElem.of_comp (f := Int.castRingHom R) (g := χ₀) (by
      rw [RingHom.ext_int (χ₀.comp _) (algebraMap ℤ _)]
      exact integralClosure.isIntegral z)⟩
  obtain ⟨Q, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure ℤ ℂ) P fun x hx => h x (congrArg Subtype.val hx)
  obtain ⟨l, hl, hQl⟩ := Q.exists_le_maximal hQ.ne_top
  refine ⟨l, hl, fun x hx => ⟨χ₀ x, hQl ?_, rfl⟩⟩
  rw [← hQ'] at hx
  exact hx

end

lemma glue {O : Type} [CommRing O] [IsDedekindDomain O] [Algebra.IsIntegral ℤ O] [Algebra O ℂ]
    {A A' k : Type} [CommRing A] [CommRing A'] [Field k] [Algebra O A] [Algebra O A']
    [Algebra O k] (hA : (Int.castRingHom A).IsIntegral) (hA' : (Int.castRingHom A').IsIntegral)
    [Module.IsTorsionFree O A] [Module.IsTorsionFree O A'] (α : A →ₐ[O] k) (α' : A' →ₐ[O] k) :
    ∃ (χ : A →ₐ[O] ℂ) (χ' : A' →ₐ[O] ℂ) (l : Ideal (integralClosure ℤ ℂ)), l.IsMaximal ∧
      ∀ a a', α a = α' a' → ∃ z ∈ l, (z : ℂ) = χ a - χ' a' := by
  haveI : CharZero O := RingHom.charZero (algebraMap O ℂ)
  have hint : (Int.castRingHom (A ⊗[O] A')).IsIntegral := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact RingHom.isIntegralElem_zero _
    | add x y hx hy => exact hx.add _ hy
    | tmul a b =>
      have h1 := int_map (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := A)
        (B := A')).toRingHom (hA a)
      have h2 := int_map (Algebra.TensorProduct.includeRight (R := O) (A := A)
        (B := A')).toRingHom (hA' b)
      simpa using h1.mul _ h2
  let π : A ⊗[O] A' →ₐ[O] k := Algebra.TensorProduct.lift α α' fun _ _ => Commute.all _ _
  haveI : (RingHom.ker π).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker π) bot_le
  obtain ⟨χ, hχ⟩ := min_prime_lift (O := O) hint (fun n hn => by
    have h1 : IsSMulRegular (A ⊗[O] A') (n : O) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn))
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    refine h1.right_eq_zero_of_smul ?_
    rw [Algebra.smul_def, map_intCast, hx]) hq
  obtain ⟨l, hl, h⟩ := lies_over hint χ (RingHom.ker π) fun x hx => hle ((hχ x).mp hx)
  refine ⟨χ.comp Algebra.TensorProduct.includeLeft, χ.comp Algebra.TensorProduct.includeRight,
    l, hl, fun a a' e => ?_⟩
  obtain ⟨z, hz, e'⟩ := h (a ⊗ₜ 1 - 1 ⊗ₜ a') (by simp [RingHom.mem_ker, π, e])
  exact ⟨z, hz, e'.trans (map_sub χ _ _)⟩

end CellEstimates.HeckeCongruences
end
