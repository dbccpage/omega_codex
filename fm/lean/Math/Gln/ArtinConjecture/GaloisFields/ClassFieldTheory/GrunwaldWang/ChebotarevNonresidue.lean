import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.KummerExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField CharactersWithLocalConditions Polynomial
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem

theorem chebT : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂

attribute [local instance] Ideal.Quotient.field

theorem coe_inj {x y : Zb} (h : (x : Qb) = (y : Qb)) : x = y := RingOfIntegers.ext h

theorem exists_prime_not_pth_power_mod {p : ℕ} (hp : p.Prime) (k : Fld) [NumberField k] (a : 𝓞 k) (ha : a ≠ 0)
    (hna : ∀ y : k, y ^ p ≠ (a : k)) (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ l ∈ B, (l : Zb) ∉ P) ∧ algebraMap (𝓞 k) Zb a ∉ P ∧
      ∀ r : 𝓞 k, algebraMap (𝓞 k) Zb (r ^ p - a) ∉ P := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (((a : k) : Qb)) hp.pos
  have a0 : (a : k) ≠ 0 := fun e => ha (RingOfIntegers.ext e)
  obtain ⟨σ, hσk, hσζ, hσα⟩ := exists_sigma hp k hζ (a : k) a0 hna hα
  obtain ⟨fdN, gN⟩ := galOver hp k hζ (a : k) a0 hα
  obtain ⟨hkN, αN, ζN⟩ := le_and_mem_kummerField k α ζ
  obtain ⟨n, harderNarasimhan_def⟩ : ∃ n, n = (Algebra.intNorm ℤ (𝓞 k) a).natAbs := ⟨_, rfl⟩
  let B' : Finset ℕ := insert p (B ∪ n.primeFactors)
  have hB' : ∀ l ∈ B', l.Prime := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hp
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact hB l hl
      · exact Nat.prime_of_mem_primeFactors hl
  obtain ⟨P, hPm, hPB, -, φ, hφ, hφσ⟩ := chebT k (KummerAdjoinField k α ζ) fdN gN σ hσk B' hB'
  have hPp : (p : Zb) ∉ P := hPB p (Finset.mem_insert_self _ _)
  have hPB2 : ∀ l ∈ B, (l : Zb) ∉ P := fun l hl => hPB l (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl))
  have hP : P.IsPrime := hPm.isPrime
  have haP : algebraMap (𝓞 k) Zb a ∉ P := by
    intro h
    have hd := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 k) a
    have h1 : algebraMap (𝓞 k) Zb (algebraMap ℤ (𝓞 k) (Algebra.intNorm ℤ (𝓞 k) a)) ∈ P :=
      Ideal.mem_of_dvd _ (map_dvd _ hd) h
    rw [eq_intCast, map_intCast] at h1
    have hn : (n : Zb) ∈ P := by
      rcases Int.natAbs_eq (Algebra.intNorm ℤ (𝓞 k) a) with e | e
      · rw [← harderNarasimhan_def] at e; rw [e, Int.cast_natCast] at h1; exact h1
      · rw [← harderNarasimhan_def] at e; rw [e, Int.cast_neg, Int.cast_natCast] at h1; exact neg_mem_iff.1 h1
    have hn0 : n ≠ 0 := harderNarasimhan_def ▸ Int.natAbs_ne_zero.2 (Algebra.intNorm_ne_zero.2 ha)
    rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.cast_prod] at hn
    obtain ⟨q, hq, hq'⟩ := Ideal.IsPrime.prod_mem_iff.1 hn
    rw [Nat.cast_pow] at hq'
    rw [Nat.support_factorization] at hq
    exact hPB q (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)) (hP.mem_of_pow_mem _ hq')
  refine ⟨P, hPm, hPB2, haP, fun r hr => ?_⟩
  have iα : IsIntegral ℤ α := IsIntegral.of_pow hp.pos (by rw [hα]; exact (algebraMap (𝓞 k) Zb a).2)
  have iζ : IsIntegral ℤ ζ := IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let A : Zb := ⟨α, iα⟩
  let Z : Zb := ⟨ζ, iζ⟩
  have finj : Function.Injective (algebraMap Zb Qb) := fun x y h => RingOfIntegers.ext h
  have fA : algebraMap Zb Qb A = α := rfl
  have fZ : algebraMap Zb Qb Z = ζ := rfl
  have fa : algebraMap Zb Qb (algebraMap (𝓞 k) Zb a) = ((a : k) : Qb) := rfl
  have hA : A ^ p = algebraMap (𝓞 k) Zb a := finj (by rw [map_pow, fA, fa, hα])
  have hZ : IsPrimitiveRoot Z p := IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) hζ finj
  set R := algebraMap (𝓞 k) Zb r
  have hr' : R ^ p - algebraMap (𝓞 k) Zb a ∈ P := by simpa [R, map_sub, map_pow] using hr
  have hfac : R ^ p - algebraMap (𝓞 k) Zb a = ∏ i ∈ Finset.range p, (R - Z ^ i * A) := by
    have := congrArg (Polynomial.eval R) (X_pow_sub_C_eq_prod hZ hp.pos hA)
    simpa only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] using this
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 (hfac ▸ hr')
  set β := Z ^ i * A
  have hfin : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  have hRq : R ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - R ∈ P := by
    have e := FiniteField.pow_card (Ideal.Quotient.mk (P.under (𝓞 k)) r)
    rw [← map_pow, ← Nat.card_eq_fintype_card, Ideal.Quotient.eq] at e
    have e' : algebraMap (𝓞 k) Zb (r ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - r) ∈ P := e
    simpa [R, map_sub, map_pow] using e'
  set q := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
  have h1 : R ^ q - β ^ q ∈ P := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow R β q) hi
  have h2 := hφ.2 β
  have h3 : φ • β - β ∈ P := by
    have e : φ • β - β = (φ • β - β ^ q) - (R ^ q - β ^ q) + (R ^ q - R) + (R - β) := by ring
    rw [e]; exact add_mem (add_mem (sub_mem h2 h1) hRq) hi
  have α0 : α ≠ 0 := fun e => a0 (by rw [e, zero_pow hp.ne_zero] at hα; exact_mod_cast hα.symm)
  have e1 : (σ α / α) ^ p = 1 := by
    rw [div_pow, ← map_pow, hα, mem_Gal.1 hσk _ (a : k).2, div_self (by rw [← hα]; exact pow_ne_zero _ α0)]
  obtain ⟨j, hj, hj'⟩ := hζ.eq_pow_of_pow_eq_one e1
  have hσα' : σ α = ζ ^ j * α := by rw [hj', div_mul_cancel₀ _ α0]
  have j0 : j ≠ 0 := fun e => hσα (by rw [hσα', e, pow_zero, one_mul])
  have hφx : ∀ x ∈ KummerAdjoinField k α ζ, φ x = σ x := fun x hx => by
    have e := mem_Gal.1 hφσ x hx
    rw [AlgEquiv.mul_apply] at e
    conv_rhs => rw [← AlgEquiv.apply_symm_apply φ (σ x)]
    exact congrArg φ e.symm
  have hφβ : φ • β = Z ^ i * A * Z ^ j := finj (by
    show φ (algebraMap Zb Qb β) = _
    rw [show algebraMap Zb Qb β = ζ ^ i * α by simp [β, fA, fZ], hφx _ (mul_mem (pow_mem ζN i) αN),
      map_mul, map_pow, hσζ, hσα', map_mul, map_mul, map_pow, map_pow, fA, fZ]
    ring)
  have h4 : Z ^ i * A * (Z ^ j - 1) ∈ P := by
    have e : Z ^ i * A * (Z ^ j - 1) = φ • β - β := by rw [hφβ]; ring
    rw [e]; exact h3
  rcases hP.mem_or_mem h4 with h5 | h5
  · rcases hP.mem_or_mem h5 with h6 | h6
    · exact hPm.ne_top (Ideal.eq_top_of_isUnit_mem _ h6 ((hZ.isUnit hp.ne_zero).pow i))
    · exact haP (hA ▸ Ideal.pow_mem_of_mem _ h6 _ hp.pos)
  · have hω : IsPrimitiveRoot (Z ^ j) p := hZ.pow_of_coprime j
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero j0) hj)))
    have h6 : (1 - Z ^ j) ∈ P := by rw [← neg_sub]; exact neg_mem h5
    exact hPp (Ideal.mem_of_dvd _ (one_sub_dvd hp.one_lt hω) h6)

end ArtinGaloisProofs.GrunwaldWangTheorem
