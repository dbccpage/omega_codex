module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Fiber.ValuePolynomial
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Rational
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private def degreeSpan (g M D : ℕ) : Submodule ℂ (BaseRing g) :=
  Submodule.span ℂ {F | F ∈ modularRing g M ∧ ∃ e < D, IsFormOfDegree e F}

private theorem degreeSpan_mono {M A B : ℕ} (h : A ≤ B) : degreeSpan g M A ≤ degreeSpan g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_degreeSpan {M D e : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M)
    (hd : IsFormOfDegree e F) (he : e < D) : F ∈ degreeSpan g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem degreeSpan_zero (g M : ℕ) : degreeSpan g M 0 = ⊥ := by
  rw [degreeSpan, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem degreeSpan_succ (g M D : ℕ) : degreeSpan g M (D + 1) = degreeSpan g M D ⊔ formSpan g M D := by
  rw [degreeSpan, degreeSpan, formSpan, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem finrank_degreeSpan_le {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (degreeSpan g M D) ∧ Module.finrank ℂ (degreeSpan g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [degreeSpan_zero]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hfin', hle'⟩ := hC D
    rw [degreeSpan_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (degreeSpan g M D) + Module.finrank ℂ (formSpan g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem mul_mem_degreeSpan {M A B : ℕ} {F G : BaseRing g} (hF : F ∈ degreeSpan g M A)
    (hG : G ∈ degreeSpan g M B) : F * G ∈ degreeSpan g M (A + B) := by
  have h : degreeSpan g M A * degreeSpan g M B ≤ degreeSpan g M (A + B) := by
    rw [degreeSpan, degreeSpan, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', he', hd'⟩, rfl⟩
    exact mem_degreeSpan (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_degreeSpan (g M : ℕ) : (1 : BaseRing g) ∈ degreeSpan g M 1 :=
  mem_degreeSpan (one_mem _) (by simpa using isFormOfDegree_algebraMap (g := g) 1) Nat.zero_lt_one

private theorem pow_mem_degreeSpan {M D : ℕ} {F : BaseRing g} (hF : F ∈ degreeSpan g M D) (a : ℕ) :
    F ^ a ∈ degreeSpan g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_degreeSpan g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_degreeSpan ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_mem_degreeSpan {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRingC g M) :
    ∃ D, F ∈ degreeSpan g M D := by
  rw [modularRingC] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := modularGraded g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => mem_degreeSpan (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_degreeSpan g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (degreeSpan_mono (Nat.le_add_right A B) hA)
      (degreeSpan_mono (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mul_mem_degreeSpan hA hB⟩

private theorem form_mem_degreeSpan {M : ℕ} (N : ThetaNormalization g M) (i : BaseIndex g) :
    N.form i ∈ degreeSpan g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (mem_degreeSpan (thetaNull_mem_modularRing M a) (isFormOfDegree_thetaNull M a) one_lt_two)

private theorem monomial_mem_degreeSpan {M : ℕ} (N : ThetaNormalization g M) (k : ℕ)
    (f : BaseIndex g → Fin (k + 1)) :
    ∏ i, N.form i ^ (f i : ℕ) ∈ degreeSpan g M (Fintype.card (BaseIndex g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (BaseIndex g),
      ∏ i ∈ s, N.form i ^ (f i : ℕ) ∈ degreeSpan g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_degreeSpan g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hpow : N.form a ^ (f a : ℕ) ∈ degreeSpan g M (2 * k + 1) :=
        degreeSpan_mono (by have := (f a).is_lt; omega) (pow_mem_degreeSpan (form_mem_degreeSpan N a) (f a))
      have h := mul_mem_degreeSpan hpow ih
      refine degreeSpan_mono (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem card_le_of_independent {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ Fintype.card (SiegelIndex g))
    (N : ThetaNormalization g M) {ι : Type*} [Fintype ι] (y : ι → BaseRing g)
    (hy : ∀ i, y i ∈ modularRingC g M)
    (hind : ∀ p : ι → MvPolynomial (BaseIndex g) ℂ,
      ∑ i, MvPolynomial.aeval N.form (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (BaseIndex g) + 1) ^ Fintype.card (BaseIndex g) := by
  classical
  choose D hD using fun i => exists_mem_degreeSpan (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (BaseIndex g) with hm
  set n := Fintype.card (SiegelIndex g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (BaseIndex g → Fin (k + 1)) × ι → BaseRing g := fun p => (∏ i, N.form i ^ (p.1 i : ℕ)) * y p.2
  have hv : ∀ p, v p ∈ degreeSpan g M L := fun p =>
    mul_mem_degreeSpan (monomial_mem_degreeSpan N k p.1)
      (degreeSpan_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (BaseIndex g → Fin (k + 1)) → (BaseIndex g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (BaseIndex g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.form (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (BaseIndex g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := finrank_degreeSpan_le hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, hv p⟩ : degreeSpan g M L)) :=
    LinearIndependent.of_comp (degreeSpan g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hLk : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem finite_of_card_le {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (hcount : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have hAL : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact hAL.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have hb0 : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := hcount s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ hb0
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => hAL (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem finiteType_of_normalization {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ Fintype.card (SiegelIndex g))
    (N : ThetaNormalization g M)
    (hν : ∀ y ∈ modularRingC g M, ∃ ν : Polynomial (MvPolynomial (BaseIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (modularRingC g M) := by
  classical
  have hformA : ∀ i, N.form i ∈ modularRingC g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (thetaNull_mem_modularRing M a)) _
  let φ : MvPolynomial (BaseIndex g) ℂ →ₐ[ℂ] modularRingC g M :=
    MvPolynomial.aeval fun i => (⟨N.form i, hformA i⟩ : modularRingC g M)
  have hcomp : (modularRingC g M).val.comp φ = MvPolynomial.aeval N.form :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have hφval : ∀ p, (φ p : BaseRing g) = MvPolynomial.aeval N.form p := fun p =>
    congrArg (fun ψ : MvPolynomial (BaseIndex g) ℂ →ₐ[ℂ] BaseRing g => ψ p) hcomp
  have hφinj : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : modularRingC g M => (a : BaseRing g)) hpq
    simp only [hφval] at h
    exact N.algebraicIndependent h
  let _ : Algebra (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : modularRingC g M, IsIntegral (MvPolynomial (BaseIndex g) ℂ) a := by
    intro a
    obtain ⟨ν, hmon, hev⟩ := hν a a.2
    refine ⟨ν, hmon, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M))
      (modularRingC g M).val.toRingHom a
    have hrh : (modularRingC g M).val.toRingHom.comp (algebraMap (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M)) =
        (MvPolynomial.aeval N.form).toRingHom :=
      RingHom.ext hφval
    change (modularRingC g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M)) a ν) = 0
    rw [h1, hrh]
    exact hev
  have : Module.Finite (MvPolynomial (BaseIndex g) ℂ) (modularRingC g M) :=
    finite_of_card_le hφinj hint _ fun ι _ y hy => by
      refine card_le_of_independent hC N (fun i => (y i : BaseRing g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : BaseRing g)) (hφval (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (BaseIndex g) ℂ) inferInstance inferInstance

theorem finiteType_modularRingC_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    Algebra.FiniteType ℂ (modularRingC g M) := by
  obtain ⟨N⟩ := nonempty_thetaNormalization_of_levelGood hL
  obtain ⟨C, hC⟩ := exists_finrank_formSpan_le_of_levelGood hL
  refine finiteType_of_normalization hC N fun y hy => ?_
  obtain ⟨ν, δ, hmon, -, hev, -⟩ := ThetaNormalization.exists_valuePolynomial_of_levelGood hL N y hy
  exact ⟨ν, hmon, hev⟩

theorem finiteType_modularRingC (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (modularRingC g M) := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => finiteType_modularRingC_of_levelGood (hM₀ M hM hM0 h4)⟩

private abbrev thetaAlgebra (g M : ℕ) : Subalgebra ℚ (BaseRing g) :=
  Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))

private theorem isPrimitiveRoot_levelRoot {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (levelRoot M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [levelRoot]
  convert h using 3
  push_cast
  ring

private theorem mem_adjoin_levelRoot {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {levelRoot M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {levelRoot M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((isPrimitiveRoot_levelRoot hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem algebraMap_mem_of_mem_adjoin {M : ℕ} {S : Subalgebra ℚ (BaseRing g)}
    (hS : algebraMap ℂ (BaseRing g) (levelRoot M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {levelRoot M}) :
    algebraMap ℂ (BaseRing g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem mem_span_levelField {M : ℕ} (hM : 0 < M) {T : Set (BaseRing g)} (hT : T ⊆ modularRing g M)
    {y : BaseRing g} (hy : y ∈ modularRing g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {levelRoot M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {levelRoot M}
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← hspan] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have hli' : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (BaseRing g)), (x : BaseRing g) ∈ modularRing g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (hbT hx)
  have hC : LinearIndepOn ℂ id (insert y b) := modularRational hM _ _ hmem hli'
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := hspan ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem isIntegral_of_pow_eq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem mem_integralClosure {M : ℕ} (hM : 0 < M) (N : ThetaNormalization g M)
    (hν : ∀ y ∈ modularRingC g M, ∃ ν : Polynomial (MvPolynomial (BaseIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν = 0)
    {y : BaseRing g} (hy : y ∈ modularRing g M) : y ∈ integralClosure (thetaAlgebra g M) (BaseRing g) := by
  classical
  obtain ⟨ν, hmon, hev⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have hRmod : (thetaAlgebra g M : Set (BaseRing g)) ⊆ modularRing g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact thetaNull_mem_modularRing M a)
  have hform : ∀ p : MvPolynomial (BaseIndex g) ℂ,
      MvPolynomial.aeval N.form p ∈ Submodule.span ℂ (thetaAlgebra g M : Set (BaseRing g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.form i ∈ Submodule.span ℂ (thetaAlgebra g M : Set (BaseRing g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (BaseRing g) := {z | ∃ r ∈ thetaAlgebra g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ modularRing g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (hRmod hr) (pow_mem hy i)
  have hmulT : ∀ z ∈ Submodule.span ℂ (thetaAlgebra g M : Set (BaseRing g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [hmon.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hev
    rw [eq_neg_of_add_eq_zero_left hev]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact hmulT _ (hform _) i (Finset.mem_range.1 hi)
  have hyK := mem_span_levelField hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ thetaAlgebra g M, r ∈ integralClosure (thetaAlgebra g M) (BaseRing g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : thetaAlgebra g M))
  have hζA : algebraMap ℂ (BaseRing g) (levelRoot M) ∈ integralClosure (thetaAlgebra g M) (BaseRing g) := by
    have h := ((isPrimitiveRoot_levelRoot hM).isIntegral (by positivity)).map
      (algebraMap ℂ (BaseRing g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {levelRoot M}) T,
      ∃ c : ℕ → BaseRing g, (∀ i, c i ∈ integralClosure (thetaAlgebra g M) (BaseRing g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (thetaAlgebra g M) (BaseRing g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (BaseRing g) (k : ℂ) ∈ integralClosure (thetaAlgebra g M) (BaseRing g) :=
        algebraMap_mem_of_mem_adjoin (S := (integralClosure (thetaAlgebra g M) (BaseRing g)).restrictScalars ℚ) hζA
          (mem_adjoin_levelRoot hM k)
      refine ⟨fun i => algebraMap ℂ (BaseRing g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (BaseRing g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, hcy⟩ := hsum _ hyK
  exact isIntegral_of_pow_eq c hc hcy

private theorem exists_finset_eq_adjoin {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (modularRingC g M)) :
    ∃ G : Finset (BaseRing g), (G : Set (BaseRing g)) ⊆ modularRing g M ∧
      modularRing g M ≤ Algebra.adjoin ℚ (G : Set (BaseRing g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have hspan : ∀ a : modularRingC g M, ∃ T : Finset (BaseRing g), (T : Set (BaseRing g)) ⊆ modularRing g M ∧
      (a : BaseRing g) ∈ Submodule.span ℂ (T : Set (BaseRing g)) := by
    intro a
    have ha : (a : BaseRing g) ∈ Algebra.adjoin ℂ (modularRing g M : Set (BaseRing g)) := a.2
    have hcl : Submonoid.closure (modularRing g M : Set (BaseRing g)) = (modularRing g M).toSubmonoid :=
      Submonoid.closure_eq (modularRing g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, hcl] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT hTa using hspan
  set S := t.biUnion T
  have hS : (S : Set (BaseRing g)) ⊆ modularRing g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : modularRingC g M ≤ Algebra.adjoin ℂ (S : Set (BaseRing g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : modularRingC g M) ∈ Algebra.adjoin ℂ (t : Set (modularRingC g M)) :=
      ht ▸ Algebra.mem_top
    have hmap : y ∈ (Algebra.adjoin ℂ (t : Set (modularRingC g M))).map (modularRingC g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    refine Algebra.adjoin_le ?_ hmap
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (BaseRing g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (hTa a)
  set ζ := algebraMap ℂ (BaseRing g) (levelRoot M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (levelRoot_mem_modularRing M) hS
  have hclos' : Submonoid.closure (S : Set (BaseRing g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (BaseRing g)) : Set (BaseRing g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (BaseRing g)) : Set (BaseRing g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have hyC : y ∈ Algebra.adjoin ℂ (S : Set (BaseRing g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hyC
  obtain ⟨U, hUsub, hyU⟩ := Submodule.mem_span_finite_of_mem_span hyC
  have hUR : (U : Set (BaseRing g)) ⊆ modularRing g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (BaseRing g)) ≤ (modularRing g M).toSubmonoid) (hUsub hx)
  have hyK := mem_span_levelField hM hUR hy hyU
  clear hy hyC hyU
  induction hyK using Submodule.span_induction with
  | mem x hx => exact hclos' (hUsub hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (BaseRing g) (k : ℂ) * x ∈ _
    exact mul_mem (algebraMap_mem_of_mem_adjoin hζ (mem_adjoin_levelRoot hM k)) hx

theorem modularFinite_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) : ModularFinite g M := by
  classical
  have hM0 : 0 < M := hL.pos
  obtain ⟨N⟩ := nonempty_thetaNormalization_of_levelGood hL
  have hν : ∀ y ∈ modularRingC g M, ∃ ν : Polynomial (MvPolynomial (BaseIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, hmon, -, hev, -⟩ := ThetaNormalization.exists_valuePolynomial_of_levelGood hL N y hy
    exact ⟨ν, hmon, hev⟩
  obtain ⟨G, hGR, hRG⟩ := exists_finset_eq_adjoin hM0 (finiteType_modularRingC_of_levelGood hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := thetaAlgebra g M) G.finite_toSet
    fun x hx => mem_integralClosure hM0 N hν (hGR hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (BaseRing g)) ⊆
        ((Algebra.adjoin (thetaAlgebra g M) (G : Set (BaseRing g))).restrictScalars ℚ : Set (BaseRing g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (hRG hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hGR hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact thetaNull_mem_modularRing M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem modularFinite_of (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ModularFinite g M := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => modularFinite_of_levelGood (hM₀ M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
