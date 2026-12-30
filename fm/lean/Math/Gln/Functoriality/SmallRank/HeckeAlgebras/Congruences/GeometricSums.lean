import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement

namespace CellEstimates.HeckeCongruences
open Finset

lemma geom_Ico (x : ℂ) (t : ℕ) (ht : 0 < t) (hx : x ^ t = 1) :
    ∑ i ∈ Ico 1 t, x ^ i = if x = 1 then (t : ℂ) - 1 else -1 := by
  have h : ∑ i ∈ range t, x ^ i = 1 + ∑ i ∈ Ico 1 t, x ^ i := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot ht]; simp
  split_ifs with h1
  · subst h1; simp [Nat.cast_sub ht]
  · have h2 := mul_geom_sum x t
    rw [hx, sub_self] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)
    rw [h3] at h
    linear_combination -h

lemma sum_pow_coprime {N : ℕ} (hN : N ≠ 0) {J : Type} (s : Finset J) (ξ : J → ℂ)
    (hξ : ∀ j ∈ s, ξ j ^ N = 1) (h0 : ∑ j ∈ s, ξ j = 0) (k : ℕ) (hk : k.Coprime N) :
    ∑ j ∈ s, ξ j ^ k = 0 := by
  haveI : NeZero N := ⟨hN⟩
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have ha : ∀ j ∈ s, ∃ a : ℕ, ζ ^ a = ξ j := fun j hj => by
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (hξ j hj); exact ⟨a, ha⟩
  choose! a ha using ha
  let P : Polynomial ℚ := ∑ j ∈ s, Polynomial.X ^ a j
  have hP : Polynomial.aeval ζ P = 0 := by
    rw [← h0]; simp only [P, map_sum, map_pow, Polynomial.aeval_X]
    exact sum_congr rfl ha
  have hd := minpoly.dvd ℚ ζ hP
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hpos,
    Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime k hk) hpos] at hd
  have h2 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ (ζ ^ k))
  rw [← h2]; simp only [P, map_sum, map_pow, Polynomial.aeval_X]
  refine sum_congr rfl fun j hj => ?_
  rw [← ha j hj, ← pow_mul, ← pow_mul, mul_comm]

theorem shortSum : ShortSum := by
  intro t₁ t₂ h1 h2 hne J s ξ hξ hpos hlt h0
  classical
  obtain ⟨j₀, hj₀⟩ := card_pos.mp hpos
  have hN : t₁ * t₂ ≠ 0 := mul_ne_zero h1.ne_zero h2.ne_zero
  have hne0 : ξ j₀ ≠ 0 := by
    intro h; have := hξ j₀ hj₀; rw [h, zero_pow hN] at this; exact zero_ne_one this
  let η : J → ℂ := fun j => ξ j / ξ j₀
  have hη : ∀ j ∈ s, η j ^ (t₁ * t₂) = 1 := fun j hj => by
    simp only [η, div_pow, hξ j hj, hξ j₀ hj₀, div_one]
  have hη0 : ∑ j ∈ s, η j = 0 := by simp only [η, ← sum_div, h0, zero_div]
  have hcop : t₁.Coprime t₂ := (Nat.coprime_primes h1 h2).mpr hne
  have key : ∀ a ∈ Ico 1 t₁, ∀ b ∈ Ico 1 t₂, ∑ j ∈ s, (η j ^ t₂) ^ a * (η j ^ t₁) ^ b = 0 := by
    intro a ha b hb
    rw [mem_Ico] at ha hb
    have hc : (t₂ * a + t₁ * b).Coprime (t₁ * t₂) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.coprime_add_mul_left_left]
        exact Nat.Coprime.mul_left hcop.symm
          ((Nat.coprime_of_lt_prime (by omega) ha.2 h1).symm)
      · rw [add_comm, Nat.coprime_add_mul_left_left]
        exact Nat.Coprime.mul_left hcop ((Nat.coprime_of_lt_prime (by omega) hb.2 h2).symm)
    rw [← sum_pow_coprime hN s η hη hη0 _ hc]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul, pow_mul]
  let c : J → ℤ := fun j =>
    (if η j ^ t₂ = 1 then (t₁ : ℤ) - 1 else -1) * (if η j ^ t₁ = 1 then (t₂ : ℤ) - 1 else -1)
  have hc : ((∑ j ∈ s, c j : ℤ) : ℂ) = 0 := by
    have : ∑ a ∈ Ico 1 t₁, ∑ b ∈ Ico 1 t₂, ∑ j ∈ s, (η j ^ t₂) ^ a * (η j ^ t₁) ^ b = 0 :=
      sum_eq_zero fun a ha => sum_eq_zero fun b hb => key a ha b hb
    rw [← this]
    simp_rw [sum_comm (s := Ico 1 t₂) (t := s)]
    rw [sum_comm, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul_sum, geom_Ico _ _ h1.pos (by rw [← pow_mul, mul_comm]; exact hη j hj),
      geom_Ico _ _ h2.pos (by rw [← pow_mul]; exact hη j hj)]
    simp only [c]; split_ifs <;> push_cast <;> ring
  have hc' : ∑ j ∈ s, c j = 0 := by exact_mod_cast hc
  rw [← add_sum_erase s c hj₀] at hc'
  have hj : c j₀ = ((t₁ : ℤ) - 1) * ((t₂ : ℤ) - 1) := by simp [c, η, hne0]
  have p1 : (2 : ℤ) ≤ t₁ := by exact_mod_cast h1.two_le
  have p2 : (2 : ℤ) ≤ t₂ := by exact_mod_cast h2.two_le
  set M : ℤ := max (t₁ : ℤ) t₂ - 1 with hM
  have hM1 : (t₁ : ℤ) - 1 ≤ M := by have := le_max_left (t₁ : ℤ) t₂; omega
  have hM2 : (t₂ : ℤ) - 1 ≤ M := by have := le_max_right (t₁ : ℤ) t₂; omega
  have hlow : ∀ j ∈ s.erase j₀, -M ≤ c j := by
    intro j _; simp only [c]; split_ifs <;> nlinarith
  have hs := card_nsmul_le_sum _ _ _ hlow
  rw [card_erase_of_mem hj₀, nsmul_eq_mul, Nat.cast_sub hpos] at hs
  have l1 : (s.card : ℤ) < t₁ := by exact_mod_cast lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : (s.card : ℤ) < t₂ := by exact_mod_cast lt_of_lt_of_le hlt (min_le_right _ _)
  have l0 : (0 : ℤ) < s.card := by exact_mod_cast hpos
  rcases max_choice (t₁ : ℤ) t₂ with h | h <;> rw [h] at hM <;> push_cast at hs <;> nlinarith

theorem remark59Two : TwistedSatakeCounterexampleTwo := by
  refine ⟨fun _ => -1, fun _ => 1, fun _ _ => 1, fun v => by norm_num, fun r => ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨0, 0, le_rfl, ?_⟩
  rw [not_not, one_mul, mul_one, ← mul_pow]; simp

theorem remark59 : TwistedSatakeNonvanishing := by
  intro n ℓ hp hn h2 V _ z ε α h
  classical
  have one : ∀ v, ∃ r : Fin ℓ, ∀ i j, i ≤ j →
      (ε v * z v ^ (r : ℕ) * α v i) * (ε v * z v ^ (r : ℕ) * α v j) ≠ 1 := by
    intro v
    obtain ⟨hz, hz1, he⟩ := h v
    haveI := Fact.mk hp
    have hprim : IsPrimitiveRoot (z v) ℓ := by
      have := orderOf_eq_prime hz hz1
      exact this ▸ IsPrimitiveRoot.orderOf (z v)
    have hprim2 := hprim.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp).mpr h2.symm)
    by_contra hcon
    push Not at hcon
    choose i j hij hr using hcon
    have hinj : Function.Injective fun r => (i r, j r) := by
      intro r r' hrr
      simp only [Prod.mk.injEq] at hrr
      have e1 := hr r
      have e2 := hr r'
      rw [← hrr.1, ← hrr.2] at e2
      have e3 : (z v ^ 2) ^ (r : ℕ) * (α v (i r) * α v (j r)) = 1 := by
        rw [← e1, ← pow_mul, mul_comm 2, pow_mul]; linear_combination
          (-(z v ^ (r : ℕ)) ^ 2 * α v (i r) * α v (j r)) * he
      have e4 : (z v ^ 2) ^ (r' : ℕ) * (α v (i r) * α v (j r)) = 1 := by
        rw [← e2, ← pow_mul, mul_comm 2, pow_mul]; linear_combination
          (-(z v ^ (r' : ℕ)) ^ 2 * α v (i r) * α v (j r)) * he
      have hne : α v (i r) * α v (j r) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at e3; exact zero_ne_one e3
      exact Fin.ext (hprim2.pow_inj r.2 r'.2 (mul_right_cancel₀ hne (e3.trans e4.symm)))
    have hc := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_prod] at hc
    have : n * n ≤ n ^ 4 := by
      rw [← sq]; rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    omega
  choose r hr using one
  obtain ⟨r₀, hr₀⟩ := Finite.exists_infinite_fiber r
  refine ⟨r₀, (Set.infinite_coe_iff.mp hr₀).mono fun v hv => ?_⟩
  have : r v = r₀ := hv
  exact this ▸ hr v

theorem lemma11 : ConjugateInertiaRestrictions := by
  intro R E L _ _ _ _ _ _ _ _ _ ϖ hϖ h2
  have A : ∀ (y : R) (u : E), u ^ 2 = algebraMap R E (1 + ϖ * y) → ϖ ∣ y := by
    intro y u hu
    have hint : IsIntegral R u := IsIntegral.of_pow two_pos (hu ▸ isIntegral_algebraMap)
    obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← map_pow] at hu
    have hv := IsFractionRing.injective R E hu
    obtain ⟨c, hc⟩ := h2
    have h3 : ϖ ∣ (v - 1) ^ 2 := ⟨y + c * (1 - v), by linear_combination hv + (1 - v) * hc⟩
    obtain ⟨d, hd⟩ := hϖ.dvd_of_dvd_pow h3
    refine ⟨c * d + d ^ 2, mul_left_cancel₀ hϖ.ne_zero ?_⟩
    have : v = 1 + ϖ * d := by linear_combination hd
    subst this
    linear_combination -hv + ϖ * d * hc
  refine ⟨A, fun x x' α β hα hβ hg => ?_⟩
  have nz : ∀ (x : R) (α : L), α ^ 2 = algebraMap E L (algebraMap R E (1 + ϖ * x)) → α ≠ 0 := by
    rintro x α h rfl
    have h1 : (1 + ϖ * x : R) = 0 := by
      apply IsFractionRing.injective R E; apply (algebraMap E L).injective
      rw [← h]; simp
    exact hϖ.not_unit (IsUnit.of_mul_eq_one (-x) (by linear_combination -h1))
  have hα0 := nz x α hα
  have hβ0 := nz x' β hβ
  have hfix : ∀ g : L ≃ₐ[E] L, g (α * β) = α * β := by
    intro g
    have h1 := hg g
    have h2 : g β ^ 2 = β ^ 2 := by rw [← map_pow, hβ, AlgEquiv.commutes]
    rw [div_eq_div_iff hα0 hβ0] at h1
    apply mul_right_cancel₀ hβ0
    rw [map_mul]; linear_combination (g β) * h1 + α * h2
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have h4 : ϖ ∣ x + x' + ϖ * (x * x') := by
    refine A _ u ((algebraMap E L).injective ?_)
    rw [map_pow, hu, mul_pow, hα, hβ, ← map_mul, ← map_mul]; congr 2; ring
  have h5 : x - x' = (x + x' + ϖ * (x * x')) - ϖ * (x * x') - 2 * x' := by ring
  rw [h5]
  exact dvd_sub (dvd_sub h4 (dvd_mul_right _ _)) (h2.mul_right _)

end CellEstimates.HeckeCongruences
