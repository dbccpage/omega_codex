import Gln.ForMathlib.LinearAlgebra.BaseChange.Basic
import Gln.ForMathlib.Hermitian.Adele.ProfiniteIntegers
import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Complex Module

noncomputable section

theorem RingEquiv.exists_pow_apply_eq (g : ℂ ≃+* ℂ) (k : IntermediateField ℚ ℂ) [NumberField k] :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ k, (g ^ n) a = a := by
  obtain ⟨i, j, lt, eq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => ((g ^ i : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (algebraMap k ℂ)) Set.mem_univ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  refine ⟨n, by omega, fun a ha => (g ^ i).injective ?_⟩
  simpa [pow_add] using (RingHom.congr_fun eq ⟨a, ha⟩).symm

open IntermediateField in
theorem Complex.exists_numberField_finrank_le_card_mul {ι : Type*} {x : ι → ℂ}
    {k : IntermediateField ℚ ℂ} [NumberField k] {T : Finset (ι → ℂ)}
    (mem : ∀ τ : ℂ ≃+* ℂ, (∀ c ∈ k, τ c = c) → τ ∘ x ∈ T) :
    ∃ k' : IntermediateField ℚ ℂ, NumberField k' ∧ k' = k ⊔ adjoin ℚ (Set.range x) ∧
      finrank ℚ k' ≤ T.card * finrank ℚ k ∧ ∀ i, x i ∈ k' := by
  let E := adjoin k (Set.range x)
  obtain ⟨finite, degree⟩ : FiniteDimensional k E ∧ finrank k E ≤ T.card :=
    finrank_adjoin_le_card_of_forall_smul_mem k fun σ : Gal(ℂ/k) => mem σ fun c hc => σ.commutes ⟨c,
      hc⟩
  have : Free k E := Free.of_divisionRing k E
  refine ⟨E.restrictScalars ℚ, NumberField.of_module_finite k E,
    k.restrictScalars_adjoin_eq_sup .., ?_, fun i => subset_adjoin k _ (Set.mem_range_self i)⟩
  calc finrank ℚ E = finrank k E * finrank ℚ k := by rw [mul_comm, finrank_mul_finrank]
    _ ≤ T.card * finrank ℚ k := by gcongr

section FiniteIndex

open IntermediateField

variable {k : Type*} [Field k] [Algebra k ℂ] (H : Subgroup (ℂ ≃ₐ[k] ℂ)) [H.FiniteIndex]

theorem IntermediateField.finrank_fixedField_le_index : finrank k (fixedField H) ≤ H.index :=
  Nat.le_of_dvd H.index_ne_zero_of_finite.bot_lt (finrank_fixedPoints_dvd_index H)

instance IntermediateField.finiteDimensional_fixedField_of_finiteIndex :
    FiniteDimensional k (fixedField H) :=
  .of_finrank_pos <|
    Nat.pos_of_dvd_of_pos (finrank_fixedPoints_dvd_index H) H.index_ne_zero_of_finite.bot_lt

instance IntermediateField.isGalois_fixedField_of_finiteIndex [H.Normal] :
    IsGalois k (fixedField H) := by
  refine .of_fixedField_eq_bot k _ (eq_bot_iff.2 fun x fixed => ?_)
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_forall_algEquiv (k := k) (z := x) fun σ =>
    congrArg Subtype.val <| fixed
      ⟨MulSemiringAction.toAlgEquiv k (FixedPoints.subalgebra k ℂ H) (σ : Gal(ℂ/k) ⧸ H), trivial⟩
  exact ⟨a, Subtype.ext ha⟩

end FiniteIndex

def rootOfUnity (p j : ℕ) [Fact p.Prime] : algebraicClosure ℚ ℂ :=
  ⟨_, ((Complex.isPrimitiveRoot_exp (p ^ j) (NeZero.ne _)).isIntegral (NeZero.pos _)).tower_top⟩

theorem isPrimitiveRoot_rootOfUnity (p j : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (rootOfUnity p j) (p ^ j) :=
  (Complex.isPrimitiveRoot_exp _ (NeZero.ne _)).of_map_of_injective
    (algebraicClosure ℚ ℂ).val.injective

theorem rootOfUnity_add_pow (p l j : ℕ) [Fact p.Prime] :
    rootOfUnity p (l + j) ^ p ^ l = rootOfUnity p j :=
  Subtype.ext <| (Complex.exp_nat_mul ..).symm.trans <| congrArg _ <| by
    have : (p : ℂ) ≠ 0 := NeZero.ne _
    push_cast
    field

namespace ProfiniteInt

variable {N : ℕ} [NeZero N] {ζ : ℂ}

def cyclotomic : (ℂ ≃+* ℂ) →* ProfiniteInt :=
  MonoidHom.pi fun l : Nat.Primes ↦ (Units.coeHom ℤ_[l]).comp (cyclotomicCharacter ℂ l)

theorem map_eq_pow_cyclotomic (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ (reduce N (cyclotomic σ)).val := by
  have ne : ζ ≠ 0 := (IsUnit.of_pow_eq_one hζ (NeZero.ne N)).ne_zero
  rw [← div_eq_one_iff_eq (pow_ne_zero _ ne), ← orderOf_eq_one_iff,
    Nat.eq_one_iff_not_exists_prime_dvd]
  refine fun l hl dvd ↦
    Nat.not_dvd_ordCompl hl (NeZero.ne N) (dvd.trans (orderOf_dvd_of_pow_eq_one ?_))
  have := Fact.mk hl
  have root : (ζ ^ ordCompl[l] N) ^ ordProj[l] N = 1 := by
    rw [← pow_mul', Nat.ordProj_mul_ordCompl_eq_self, hζ]
  have congr : ((toPadicInt l (cyclotomic σ)).toZModPow (N.factorization l)).val ≡
      (reduce N (cyclotomic σ)).val [MOD ordProj[l] N] := by
    rw [← ZMod.natCast_eq_natCast_iff, natCast_val_reduce (Nat.ordProj_dvd N l),
      ZMod.natCast_zmod_val, toZModPow_toPadicInt]
  rw [div_pow, div_eq_one_iff_eq (by simp [ne]), ← map_pow, pow_right_comm,
    cyclotomicCharacter.spec l σ _ root]
  exact pow_eq_pow_of_modEq congr root

theorem map_zpow_eq_zpow_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) (a a' : ℤ) :
    σ (ζ ^ a) = ζ ^ a' ↔ reduce N (cyclotomic σ) * a = a' := by
  have ne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne N)
  have quotient : σ (ζ ^ a) / ζ ^ a' = ζ ^ ((reduce N (cyclotomic σ)).val * a - a') := by
    rw [map_zpow₀, map_eq_pow_cyclotomic σ hζ.pow_eq_one, zpow_sub₀ ne, zpow_mul, zpow_natCast]
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ ne), quotient, hζ.zpow_eq_one_iff_dvd]
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]

theorem reduce_cyclotomic_eq_one_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) :
    reduce N (cyclotomic σ) = 1 ↔ σ ζ = ζ := by
  simpa using (map_zpow_eq_zpow_iff hζ 1 1).symm

theorem cyclotomic_starRingAut : cyclotomic starRingAut = -1 := ext_reduce fun N _ ↦ by
  have hζ := isPrimitiveRoot_exp N (NeZero.ne N)
  simpa [inv_eq_conj (hζ.norm'_eq_one (NeZero.ne N))] using
    map_zpow_eq_zpow_iff (σ := starRingAut) hζ 1 (-1)

theorem isUnit_cyclotomic (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomic σ) :=
  (Group.isUnit σ).map cyclotomic

open Complex Real in
theorem exists_map_exp_eq (σ : ℂ ≃+* ℂ) {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ t : ℕ, ∀ i, σ (cexp (2 * π * I * a i)) = cexp (2 * π * I * (t * a i)) := by
  let N : ℕ+ := ∏ i, ⟨_, (a i).den_pos⟩
  have order (i) : cexp (2 * π * I * a i) ^ (N : ℕ) = 1 :=
    ((isPrimitiveRoot_exp_rat _).pow_eq_one_iff_dvd N).2
      (PNat.dvd_iff.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  exact ⟨_, fun i => by
    rw [map_eq_pow_cyclotomic σ (order i), ← Complex.exp_nat_mul, mul_left_comm]⟩

theorem map_zpow_of_reduce_cyclotomic_mul_eq (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) {a a' : ℤ}
    (congr : reduce N (cyclotomic σ) * a = a') : σ (ζ ^ a) = ζ ^ a' := by
  have root := isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨i, -, rfl⟩ := root.eq_pow_of_pow_eq_one hζ
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, map_zpow_eq_zpow_iff root]
  simp [← congr, mul_left_comm]

end ProfiniteInt

end
