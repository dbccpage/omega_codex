import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.NormalGenerators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem three_le (F : Fld E) : 3 ≤ p := by
  have := F.odd
  have := hp.out.two_le
  omega

theorem exists_two (F : Fld E) (a b : ZMod p) : ∃ c : ZMod p, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (ZMod p)) ⊆ {a, b} := fun c _ => by
    by_cases hc : c = a
    · simp [hc]
    · simp [h c hc]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_univ, ZMod.card] at this
  have := three_le F
  omega

theorem down_of (h : S ≤ T) (g : F.G) : down h (of ℤ_[p] (T.toCl g)) = of ℤ_[p] (S.toCl g) := by
  refine (push_of (A := ℤ_[p]) (Lev.lower h) (T.toCl g)).trans ?_
  rw [show Lev.lower h (T.toCl g) = S.toCl g from congrArg S.toCl (Subtype.ext (by simp))]

theorem of_mem_down {𝔭 : Ideal S.Λ} (h : S ≤ T) (g : F.G) :
    of ℤ_[p] (T.toCl g) - 1 ∈ 𝔭.comap (down h) ↔ of ℤ_[p] (S.toCl g) - 1 ∈ 𝔭 := by
  rw [Ideal.mem_comap, map_sub, map_one, down_of]

theorem root_mem {𝔭 : Ideal S.Λ} (h𝔭 : 𝔭.IsPrime) (hp' : (p : S.Λ) ∈ 𝔭) {g : F.G} {m : ℕ} (hm : m ≠ 0)
    (h : of ℤ_[p] (S.toCl (g ^ m)) - 1 ∈ 𝔭) : of ℤ_[p] (S.toCl g) - 1 ∈ 𝔭 := by
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.out.ne_one
  set u := of ℤ_[p] (S.toCl g) with hu
  rw [map_pow, map_pow, ← hu, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
  have : CharP (S.Λ ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact hp')
  rw [mul_comm, pow_mul, ← one_pow (p ^ a), ← sub_pow_char_pow (p := p)] at h
  have e := eq_zero_of_pow_eq_zero h
  rw [← geom_sum_mul] at e
  refine (mul_eq_zero.1 e).resolve_left fun z => ?_
  simp only [← map_pow, ← map_sum, Ideal.Quotient.eq_zero_iff_mem] at z
  have zm := IsLocalRing.le_maximalIdeal h𝔭.ne_top z
  have pm : (p : S.Λ) ∈ IsLocalRing.maximalIdeal S.Λ := IsLocalRing.le_maximalIdeal h𝔭.ne_top hp'
  have hmax : RingHom.ker (aug ℤ_[p] S.LevelClassGroup).toRingHom ≤ IsLocalRing.maximalIdeal S.Λ :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have hu1 : u - 1 ∈ IsLocalRing.maximalIdeal S.Λ := hmax (by simp [RingHom.mem_ker, hu])
  have hm1 : (m' : S.Λ) ∈ IsLocalRing.maximalIdeal S.Λ := by
    have : ∑ i ∈ Finset.range m', (u ^ i - 1) ∈ IsLocalRing.maximalIdeal S.Λ := Ideal.sum_mem _ fun i _ => by
      obtain ⟨d, hd⟩ := sub_one_dvd_pow_sub_one u i
      rw [hd]; exact Ideal.mul_mem_right _ _ hu1
    rw [Finset.sum_sub_distrib] at this
    simpa using sub_mem zm this
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (p : ℤ) (m' : ℤ) = 1 by
    simpa [Int.gcd_natCast_natCast] using (hp.out.coprime_iff_not_dvd.2 hm'))
  have one : (1 : S.Λ) ∈ IsLocalRing.maximalIdeal S.Λ := by
    have := congrArg (fun z : ℤ => (z : S.Λ)) hxy
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
    rw [← this]
    exact add_mem (Ideal.mul_mem_left _ _ pm) (Ideal.mul_mem_left _ _ hm1)
  exact (IsLocalRing.maximalIdeal.isMaximal S.Λ).ne_top ((Ideal.eq_top_iff_one _).2 one)

theorem exists_good {η : F.G → ZMod p} (hη : ∀ a b, η (a * b) = η a + η b) {𝓝 : Set (Ideal S.Λ)} (hf : 𝓝.Finite)
    (h𝓝 : ∀ 𝔭 ∈ 𝓝, 𝔭.IsPrime ∧ (p : S.Λ) ∈ 𝔭) {g : F.G} (hg : η g ≠ 0) (hg' : ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭) (x : F.G) :
    ∃ k : ℕ, (η (x * g ^ k) ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl (x * g ^ k)) - 1 ∉ 𝔭) ∧
      η (g ^ k) ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl (g ^ k)) - 1 ∉ 𝔭 := by
  obtain ⟨c, hc, hc'⟩ := exists_two F 0 (-(η x) * (η g)⁻¹)
  let bad : Set ℕ := ⋃ 𝔭 ∈ 𝓝, {j | of ℤ_[p] (S.toCl (x * g ^ (c.val + p * j))) - 1 ∈ 𝔭}
  have : bad.Finite := hf.biUnion fun 𝔭 h𝔭 => Set.Subsingleton.finite (by
    suffices H : ∀ i j : ℕ, i < j → of ℤ_[p] (S.toCl (x * g ^ (c.val + p * i))) - 1 ∈ 𝔭 →
        of ℤ_[p] (S.toCl (x * g ^ (c.val + p * j))) - 1 ∉ 𝔭 from fun i hi j hj => by
      rcases lt_trichotomy i j with l | e | l
      exacts [(H i j l hi hj).elim, e, (H j i l hj hi).elim]
    intro i j l hi hj
    obtain ⟨d, rfl⟩ := exists_add_of_le l.le
    refine hg' 𝔭 h𝔭 (root_mem (h𝓝 𝔭 h𝔭).1 (h𝓝 𝔭 h𝔭).2 (m := p * d) (Nat.mul_ne_zero hp.out.ne_zero (by omega)) ?_)
    rw [show c.val + p * (i + d) = c.val + p * i + p * d by ring, pow_add, ← mul_assoc, map_mul, map_mul] at hj
    rw [← Ideal.Quotient.eq] at hi hj ⊢
    rw [map_mul, hi, map_one, one_mul] at hj
    rw [hj, map_one])
  obtain ⟨j, hj⟩ := this.exists_notMem
  have hk : ((c.val + p * j : ℕ) : ZMod p) = c := by simp
  refine ⟨c.val + p * j, ⟨?_, fun 𝔭 h𝔭 h => hj (Set.mem_biUnion h𝔭 h)⟩, ?_, fun 𝔭 h𝔭 h => hg' 𝔭 h𝔭 ?_⟩
  · rw [hη, hom_pow hη, nsmul_eq_mul, hk]
    intro e
    refine hc' ?_
    field_simp
    linear_combination e
  · rw [hom_pow hη, nsmul_eq_mul, hk]; exact mul_ne_zero hc hg
  · refine root_mem (h𝓝 𝔭 h𝔭).1 (h𝓝 𝔭 h𝔭).2 (fun e => hc ?_) h
    rw [← hk, e, Nat.cast_zero]

end ArtinAllFieldsProofs.TowerMarkedPrimes
