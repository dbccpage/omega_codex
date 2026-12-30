import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PowerNonResidue
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

attribute [local instance] Ideal.Quotient.field

section
variable {k N : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal]

lemma key {r : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∉ P) (hN : Dec P ⊓ Gal k ≤ Gal N)
    (hrq : r ∣ qq k P - 1) (g₀ : 𝓞 k) (hg0 : g₀ ∉ P.under (𝓞 k))
    (hge : g₀ ^ ((qq k P - 1) / r) - 1 ∉ P.under (𝓞 k)) (g : kˣ) (hg : (g : k) = (g₀ : k))
    (u : kˣ) (y : Qb) (hyN : y ∈ N) (hy : y ^ r = ((u : k) : Qb)) (n : ℕ) (hn : n < r)
    (z : ((placeUnderMaximalIdeal₃ k P).adicCompletion k)ˣ)
    (h : loc (placeUnderMaximalIdeal₃ k P) g ^ n = loc (placeUnderMaximalIdeal₃ k P) u * z ^ r) : n = 0 := by
  by_contra hn0
  let us : kˣ := g ^ n * u⁻¹
  have hloc : loc (placeUnderMaximalIdeal₃ k P) us = z ^ r := by
    show loc _ (g ^ n * u⁻¹) = _
    rw [map_mul, map_pow, h, map_inv, mul_comm (loc _ u), mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨c, hc⟩ := approx (placeUnderMaximalIdeal₃ k P) us z hloc
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₃ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₃ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₃ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₃ k P).valuation k) hab
    rw [map_mul] at h2
    rw [← h2, h1, mul_one]; exact hc
  have hu0 : (u : k) ≠ 0 := u.ne_zero
  have hg0' : (g : k) ≠ 0 := g.ne_zero
  have hk : c ^ r * (u : k) * ((b : 𝓞 k) : k) = (g : k) ^ n * ((a : k) + ((b : 𝓞 k) : k)) := by
    have e : (c ^ r / (us : k) - 1) * ((b : 𝓞 k) : k) = (a : k) := hab
    have eu : (us : k) = (g : k) ^ n / (u : k) := by simp [us, div_eq_mul_inv]
    rw [eu] at e
    field_simp at e
    linear_combination e
  set A : Zb := algebraMap (𝓞 k) Zb a
  set B : Zb := algebraMap (𝓞 k) Zb b
  set G0 : Zb := algebraMap (𝓞 k) Zb g₀
  have hA : A ∈ P := ha
  have hB : B ∉ P := hb
  have hG : G0 ∉ P := hg0
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hk' := congrArg (fun x : k => (x : Qb)) hk
  simp only [IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_add] at hk'
  have eR : ((B ^ (r - 1) * G0 ^ n * (A + B) : Zb) : Qb) =
      (((b : 𝓞 k) : k) : Qb) ^ (r - 1) * (((g : k)) : Qb) ^ n * ((((a : 𝓞 k) : k) : Qb) + (((b : 𝓞 k) : k) : Qb)) := by
    rw [hg]; rfl
  have hT : ((((b : 𝓞 k) : k) : Qb) * (c : Qb) * y) ^ r = ((B ^ (r - 1) * G0 ^ n * (A + B) : Zb) : Qb) := by
    rw [eR, mul_pow, mul_pow, hy]
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [hs] at hk' ⊢
    rw [Nat.add_sub_cancel, pow_succ]
    linear_combination (((b : 𝓞 k) : k) : Qb) ^ s * hk'
  have hint : IsIntegral ℤ ((((b : 𝓞 k) : k) : Qb) * (c : Qb) * y) :=
    IsIntegral.of_pow hr.pos (hT ▸ (B ^ (r - 1) * G0 ^ n * (A + B)).2)
  let T : Zb := ⟨_, hint⟩
  have hT' : T ^ r = B ^ (r - 1) * G0 ^ n * (A + B) := NumberField.RingOfIntegers.ext hT
  have hAB : A + B ∉ P := fun h => hB (by simpa using P.sub_mem h hA)
  have hTP : T ∉ P := by
    intro h
    have := P.pow_mem_of_mem h r hr.pos
    rw [hT'] at this
    rcases hP.isPrime.mem_or_mem this with h1 | h1
    · rcases hP.isPrime.mem_or_mem h1 with h2 | h2
      · exact hB (hP.isPrime.mem_of_pow_mem _ h2)
      · exact hG (hP.isPrime.mem_of_pow_mem _ h2)
    · exact hAB h1
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have hφN : φ ∈ Gal N := hN ⟨frob_Dec hφ, hφ.1⟩
  have fixk : ∀ x : 𝓞 k, φ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb x := fun x => smul_alg hφ.1 x
  have hfT : φ • T = T := by
    apply NumberField.RingOfIntegers.ext
    change φ ((((b : 𝓞 k) : k) : Qb) * (c : Qb) * y) = (((b : 𝓞 k) : k) : Qb) * (c : Qb) * y
    rw [map_mul, map_mul, mem_Gal.1 hφN y hyN, mem_Gal.1 hφ.1 c c.2,
      mem_Gal.1 hφ.1 _ ((b : 𝓞 k) : k).2]
  set q := qq k P
  set e := (q - 1) / r
  have hre : r * e = q - 1 := Nat.mul_div_cancel' hrq
  have t1 := frob_mk hφ hfT hTP
  have b1 := frob_mk hφ (fixk b) hB
  have g1 := frob_mk hφ (fixk g₀) hG
  have hmk : Ideal.Quotient.mk P (T ^ r) =
      Ideal.Quotient.mk P B ^ r * Ideal.Quotient.mk P G0 ^ n := by
    rw [hT', map_mul, map_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hA, zero_add, map_pow, map_pow]
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel, pow_succ]; ring
  have hne : Ideal.Quotient.mk P G0 ^ (n * e) = 1 := by
    have := t1
    rw [← hre, pow_mul, ← map_pow, hmk, mul_pow, ← pow_mul, hre, b1, one_mul, ← pow_mul] at this
    exact this
  have hre' : Ideal.Quotient.mk P G0 ^ (r * e) = 1 := by rw [hre]; exact g1
  have hcop : Nat.Coprime n r :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).2 (Nat.not_dvd_of_pos_of_lt (by omega) hn))
  have hgcd : (n * e).gcd (r * e) = e := by rw [Nat.gcd_mul_right, hcop, one_mul]
  have : Ideal.Quotient.mk P G0 ^ e = 1 := by
    rw [← hgcd]; exact pow_gcd_eq_one.2 ⟨hne, hre'⟩
  apply hge
  change algebraMap (𝓞 k) Zb (g₀ ^ e - 1) ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sub, map_pow, map_one]
  rw [this, sub_self]
lemma exists_psi {r : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∉ P) (hN : Dec P ⊓ Gal k ≤ Gal N)
    (hμ : ∀ z : Qb, z ^ r = 1 → z ∈ N) :
    ∃ ψ : ((placeUnderMaximalIdeal₃ k P).adicCompletion k)ˣ →* Multiplicative (ZMod r),
      (∀ u : kˣ, ∀ y ∈ N, y ^ r = ((u : k) : Qb) → ψ (loc (placeUnderMaximalIdeal₃ k P) u) = 1) ∧
      ∃ x : ((placeUnderMaximalIdeal₃ k P).adicCompletion k)ˣ, Valued.v (x : (placeUnderMaximalIdeal₃ k P).adicCompletion k) = 1 ∧ ψ x ≠ 1 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  have hrq := dvd_q hr hrP hN hμ
  obtain ⟨g₀, hg0, hge⟩ := exists_g0 (k := k) (P := P) hr hrq
  have hg0k : ((g₀ : 𝓞 k) : k) ≠ 0 := fun h => hg0 (by
    have : g₀ = 0 := by exact_mod_cast h
    rw [this]; exact Ideal.zero_mem _)
  let g : kˣ := Units.mk0 _ hg0k
  let A : Subgroup kˣ :=
    { carrier := {u | ∃ y ∈ N, y ^ r = ((u : k) : Qb)}
      mul_mem' := fun {a b} ⟨y, hy, ey⟩ ⟨y', hy', ey'⟩ => ⟨y * y', N.mul_mem hy hy', by
        rw [mul_pow, ey, ey']; simp⟩
      one_mem' := ⟨1, N.one_mem, by simp⟩
      inv_mem' := fun {a} ⟨y, hy, ey⟩ => ⟨y⁻¹, N.inv_mem hy, by rw [inv_pow, ey]; simp⟩ }
  let f : A × Multiplicative ℤ →* ((placeUnderMaximalIdeal₃ k P).adicCompletion k)ˣ :=
    ((loc (placeUnderMaximalIdeal₃ k P)).comp A.subtype).coprod (zpowersHom _ (loc (placeUnderMaximalIdeal₃ k P) g))
  let l : A × Multiplicative ℤ →* Multiplicative (ZMod r) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod r))).comp (MonoidHom.snd _ _)
  obtain ⟨ψ, hψ⟩ := CharactersWithLocalConditions.extend_mul hr f l (by
    rintro ⟨⟨u, y, hyN, hy⟩, m⟩ ⟨z, hz⟩
    simp only [f, MonoidHom.coprod_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      zpowersHom_apply] at hz
    set n : ℤ := Multiplicative.toAdd m with hn
    have hdiv : (r : ℤ) ∣ n := by
      have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.pos
      have hn0 : 0 ≤ n % r := Int.emod_nonneg _ hr0.ne'
      have hnr : n % r < r := Int.emod_lt_of_pos _ hr0
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = n % r := ⟨(n % r).toNat, Int.toNat_of_nonneg hn0⟩
      have hsplit : n = r * (n / r) + t := by rw [ht]; linarith [Int.emod_add_mul_ediv n r]
      set X := loc (placeUnderMaximalIdeal₃ k P) g ^ (n / r)
      have e1 : loc (placeUnderMaximalIdeal₃ k P) g ^ n = X ^ r * loc (placeUnderMaximalIdeal₃ k P) g ^ t := by
        rw [← zpow_natCast X, ← zpow_natCast (loc (placeUnderMaximalIdeal₃ k P) g), ← zpow_mul, ← zpow_add]
        congr 1; linear_combination hsplit
      rw [e1] at hz
      have key' : loc (placeUnderMaximalIdeal₃ k P) g ^ t = loc (placeUnderMaximalIdeal₃ k P) u⁻¹ * (z * X⁻¹) ^ r := by
        rw [mul_pow, inv_pow, ← hz, map_inv, mul_assoc, inv_mul_cancel_left, mul_comm (X ^ r),
          mul_inv_cancel_right]
      have ht0 := key hr hrP hN hrq g₀ hg0 hge g rfl u⁻¹ y⁻¹ (N.inv_mem hyN)
        (by rw [inv_pow, hy]; simp) t (by omega) _ key'
      rw [hsplit, ht0]; simp
    change Multiplicative.ofAdd ((n : ZMod r)) = 1
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n r).2 hdiv]; rfl)
  refine ⟨ψ, fun u y hyN hy => ?_, loc (placeUnderMaximalIdeal₃ k P) g, ?_, ?_⟩
  · have := hψ (⟨u, y, hyN, hy⟩, 1)
    simpa [f, l] using this
  · change Valued.v (algebraMap k _ (g : k)) = 1
    rw [valued_loc]
    exact ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hg0
  · have := hψ (1, Multiplicative.ofAdd 1)
    simp only [f, l, MonoidHom.coprod_apply, MonoidHom.comp_apply, map_one, one_mul,
      zpowersHom_apply, toAdd_ofAdd, zpow_one] at this
    rw [this]
    change Multiplicative.ofAdd ((1 : ℤ) : ZMod r) ≠ 1
    rw [Int.cast_one]
    exact fun h => one_ne_zero (Multiplicative.ofAdd.injective h)
end
end ArtinGaloisProofs.DihedralFieldConstruction
