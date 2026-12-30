import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli
open GeneralLinearForms.PrimeOrderCharacters

theorem eval_prod {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] {ι : Type*} (s : Finset ι)
    (g : ι → MulChar R R') (a : Rˣ) : (∏ i ∈ s, g i) (a : R) = ∏ i ∈ s, g i a := by
  induction s using Finset.induction_on with
  | empty => simp [MulChar.one_apply_coe]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, MulChar.coeToFun_mul, Pi.mul_apply, ih]

theorem root_p {p : ℕ} (hp : p.Prime) {ω : ℂ} (h3 : ω ^ p = 1) (h1 : ω ≠ 1) (k : ℕ) (hk : k < p)
    (h : ω ^ k = 1) : k = 0 := by
  have := Fact.mk hp
  have ho : orderOf ω = p := orderOf_eq_prime h3 h1
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [ho] at hd
  exact Nat.eq_zero_of_dvd_of_lt hd hk

theorem multiplicative_pi_zmod_pow_eq_one {ι : Type*} (p : ℕ) (x : Multiplicative (ι → ZMod p)) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [ZMod.natCast_self, zero_mul]

theorem chp (p : ℕ) (hp : p.Prime) : ∀ P : Finset ℕ, (∀ ℓ ∈ P, ℓ.Prime ∧ ℓ % p = 1) →
    ∃ G : Subgroup (DirichletCharacter ℂ (∏ ℓ ∈ P, ℓ)), Nat.card G = p ^ P.card ∧ ∀ χ ∈ G, χ ^ p = 1 := by
  have hpf := Fact.mk hp
  intro P hP
  set m := ∏ ℓ ∈ P, ℓ with hm
  have hdvd : ∀ i : P, i.1 ∣ m := fun i => Finset.dvd_prod_of_mem _ i.2
  have hχ : ∀ i : P, ∃ χ : DirichletCharacter ℂ i.1, orderOf χ = p := by
    intro i
    have := Fact.mk (hP i.1 i.2).1
    refine MulChar.exists_mulChar_orderOf (ZMod i.1) ?_ (Complex.isPrimitiveRoot_exp p hp.ne_zero)
    rw [ZMod.card]
    have h1 := (hP i.1 i.2).2
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [h1, Nat.mod_eq_of_lt hp.one_lt]))
  choose χ hχo using hχ
  have hχ3 : ∀ i, χ i ^ p = 1 := fun i => by rw [← hχo i]; exact pow_orderOf_eq_one _
  have hχ1 : ∀ i, χ i ≠ 1 := fun i h => by
    have := hχo i
    rw [h, orderOf_one] at this
    exact hp.one_lt.ne this
  choose a ha using fun i => MulChar.ne_one_iff.1 (hχ1 i)
  let ψ : P → DirichletCharacter ℂ m := fun i => DirichletCharacter.changeLevel (hdvd i) (χ i)
  have hψ3 : ∀ i, ψ i ^ p = 1 := fun i => by simp only [ψ, ← map_pow, hχ3, map_one]
  let f : P → (ZMod p →+ Additive (DirichletCharacter ℂ m)) := fun i =>
    ZMod.lift p ⟨zmultiplesHom _ (Additive.ofMul (ψ i)), by
      rw [zmultiplesHom_apply, ← ofMul_zpow]
      simp [hψ3]⟩
  have hf : ∀ i (z : ZMod p), f i z = ((z.val : ℤ)) • Additive.ofMul (ψ i) := by
    intro i z
    conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast]
    rw [ZMod.lift_coe]
    rfl
  let Φ' : (P → ZMod p) →+ Additive (DirichletCharacter ℂ m) :=
    ∑ i, (f i).comp (Pi.evalAddMonoidHom (fun _ => ZMod p) i)
  let Φ : Multiplicative (P → ZMod p) →* DirichletCharacter ℂ m :=
    MonoidHom.mk' (fun x => Additive.toMul (Φ' (Multiplicative.toAdd x))) (fun x y => by
      simp only [toAdd_mul, map_add, toMul_add])
  have hΦ : ∀ x, Φ x = ∏ i, ψ i ^ (Multiplicative.toAdd x i).val := by
    intro x
    show Additive.toMul (Φ' (Multiplicative.toAdd x)) = _
    simp only [Φ', AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
      toMul_sum, hf, toMul_zsmul, toMul_ofMul, zpow_natCast]
  have hinjΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [hΦ] at hx
    suffices h : ∀ j, (Multiplicative.toAdd x j).val = 0 by
      apply Multiplicative.toAdd.injective
      funext j
      rw [toAdd_one]
      exact (ZMod.val_eq_zero _).1 (h j)
    intro j
    have := Fact.mk (hP j.1 j.2).1
    set M := ∏ i ∈ (Finset.univ : Finset P).erase j, i.1 with hMdef
    have hcop : Nat.Coprime j.1 M := Nat.Coprime.prod_right fun i hi =>
      (Nat.coprime_primes (hP j.1 j.2).1 (hP i.1 i.2).1).2
        (fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h.symm))
    obtain ⟨K, hKa, hKb⟩ := Nat.chineseRemainder hcop ((a j : ZMod j.1).val) 1
    have hK1 : ∀ i, i ≠ j → (K : ZMod i.1) = 1 := fun i hij => by
      have hd : i.1 ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.of_dvd hd hKb
    have hKj : (K : ZMod j.1) = a j := by
      rw [← ZMod.natCast_zmod_val (a j : ZMod j.1), ZMod.natCast_eq_natCast_iff]
      exact hKa
    have hmM : m = j.1 * M := by
      rw [hm, ← Finset.prod_coe_sort, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hKcop : Nat.Coprime K m := by
      rw [hmM]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hP j.1 j.2).1]
        intro hdv
        have h0 : (K : ZMod j.1) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdv
        rw [hKj] at h0
        exact (a j).ne_zero h0
      · have := Nat.ModEq.gcd_eq hKb
        rw [Nat.gcd_one_left] at this
        exact this
    have hco : IsCoprime (K : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hKcop
    let u := ZMod.unitOfIsCoprime (K : ℤ) hco
    have hev : ∀ i, ψ i u = χ i ((K : ℤ) : ZMod i.1) := fun i => by
      simp only [ψ, u, ZMod.coe_unitOfIsCoprime]
      exact DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ i) (hdvd i) hco
    have h1 := congrArg (fun χ : DirichletCharacter ℂ m => χ u) hx
    simp only [GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli.eval_prod, MulChar.pow_apply_coe, MulChar.one_apply_coe] at h1
    rw [Finset.prod_eq_single j] at h1
    · rw [hev j, Int.cast_natCast, hKj] at h1
      have hω3 : (χ j (a j)) ^ p = 1 := by
        rw [← MulChar.pow_apply_coe, hχ3, MulChar.one_apply_coe]
      exact root_p hp hω3 (ha j) _ (ZMod.val_lt _) h1
    · intro i _ hij
      rw [hev i, Int.cast_natCast, hK1 i hij, map_one, one_pow]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨Φ.range, ?_, ?_⟩
  · rw [Nat.card_congr (MonoidHom.ofInjective hinjΦ).toEquiv.symm, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rintro χ ⟨x, rfl⟩
    rw [← map_pow, multiplicative_pi_zmod_pow_eq_one, map_one]

end GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli
