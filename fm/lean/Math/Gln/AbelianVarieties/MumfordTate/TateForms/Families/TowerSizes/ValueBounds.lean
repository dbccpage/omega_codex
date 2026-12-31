import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Defs

noncomputable section
namespace MumfordTateTateForms.LG

theorem valuation_sum_le_of_card_le_two_pow {F : Type} [Field F] (γ : ScaledAbsoluteValue F) {J : Type} (f : J → F) (M : γ.Γ) :
    ∀ (k : ℕ) (s : Finset J), s.card ≤ 2 ^ k → (∀ j ∈ s, γ.w (f j) ≤ M) → γ.w (∑ j ∈ s, f j) ≤ γ.W ^ k * M := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs hf
    rw [pow_zero] at hs
    rw [pow_zero, one_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with h | h
    · rw [Finset.card_eq_zero.1 h, Finset.sum_empty, map_zero]; exact zero_le'
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.sum_singleton]; exact hf a (Finset.mem_singleton_self a)
  | succ k ih =>
    intro s hs hf
    by_cases h : s.card ≤ 2 ^ k
    · exact (ih s h hf).trans (mul_le_mul' (pow_le_pow_right' γ.one_le (Nat.le_succ k)) le_rfl)
    · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 2 ^ k ≤ s.card by omega)
      have h1 : (s \ t).card ≤ 2 ^ k := by
        have := Finset.card_sdiff_add_card_eq_card hts
        rw [pow_succ] at hs; omega
      rw [← Finset.sum_sdiff hts]
      refine (γ.add _ _).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul' le_rfl (max_le (ih _ h1 fun j hj => hf j (Finset.mem_sdiff.1 hj).1)
        (ih _ htc.le fun j hj => hf j (hts hj)))

theorem valuation_sum_zsmul_le {F : Type} [Field F] (γ : ScaledAbsoluteValue F) {J : Type} (A : Finset J) (c : J → ℤ) (f : J → F) (M : γ.Γ)
    (k : ℕ) (hf : ∀ j ∈ A, γ.w (f j) ≤ M) (hc : ∑ j ∈ A, |c j| ≤ 2 ^ k) :
    γ.w (∑ j ∈ A, c j • f j) ≤ γ.W ^ k * M := by
  have hneg : γ.w (-1) = 1 := by
    have h2 : γ.w (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    exact le_antisymm ((pow_le_one_iff two_ne_zero).1 h2.le) ((one_le_pow_iff two_ne_zero).1 h2.ge)
  have hsg : ∀ z : ℤ, γ.w (z.sign : F) ≤ 1 := by
    intro z
    rcases lt_trichotomy z 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, Int.cast_neg, Int.cast_one, hneg]
    · rw [h, Int.sign_zero, Int.cast_zero, map_zero]; exact zero_le'
    · rw [Int.sign_eq_one_of_pos h, Int.cast_one, map_one]
  have heq : ∑ j ∈ A, c j • f j =
      ∑ x ∈ A.sigma (fun j => Finset.range (c j).natAbs), ((c x.1).sign : F) * f x.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, zsmul_eq_mul]
    conv_lhs => rw [← Int.sign_mul_natAbs (c j)]
    rw [Int.cast_mul, Int.cast_natCast]; ring
  rw [heq]
  apply valuation_sum_le_of_card_le_two_pow γ _ M k
  · rw [Finset.card_sigma]
    simp only [Finset.card_range]
    have e : ((∑ j ∈ A, (c j).natAbs : ℕ) : ℤ) = ∑ j ∈ A, |c j| := by push_cast [Int.natCast_natAbs]; rfl
    have h := hc
    rw [← e] at h
    exact_mod_cast h
  · intro x hx
    rw [map_mul, ← one_mul M]
    exact mul_le_mul' (hsg _) (hf x.1 (Finset.mem_sigma.1 hx).1)

theorem value_le_of_pow_four_le_mul {F : Type} [Field F] (γ : ScaledAbsoluteValue F) (x X : γ.Γ) (hx : x ≠ 0) (hX : 1 ≤ X)
    (h : x * x * (x * x) ≤ X * x) : x ≤ X := by
  have h3 : x * (x * x) ≤ X := by
    have := mul_le_mul' h (le_refl x⁻¹)
    simpa only [mul_assoc, mul_inv_cancel₀ hx, mul_one] using this
  rcases le_total x 1 with h1 | h1
  · exact h1.trans hX
  · calc x = x * (1 * 1) := by rw [one_mul, mul_one]
      _ ≤ x * (x * x) := mul_le_mul' le_rfl (mul_le_mul' h1 h1)
      _ ≤ X := h3

theorem value_inv_le_of_le_mul_pow_four {F : Type} [Field F] (γ : ScaledAbsoluteValue F) (x X : γ.Γ) (hx : x ≠ 0) (hX : 1 ≤ X)
    (h : x ≤ X * (x * x * (x * x))) : x⁻¹ ≤ X := by
  have h3 : x⁻¹ * (x⁻¹ * x⁻¹) ≤ X := by
    have := mul_le_mul' h (le_refl (x⁻¹ * x⁻¹ * (x⁻¹ * x⁻¹)))
    simpa only [mul_assoc, mul_inv_cancel_left₀ hx, mul_inv_cancel₀ hx, mul_one] using this
  rcases le_total x⁻¹ 1 with h1 | h1
  · exact h1.trans hX
  · calc x⁻¹ = x⁻¹ * (1 * 1) := by rw [one_mul, mul_one]
      _ ≤ x⁻¹ * (x⁻¹ * x⁻¹) := mul_le_mul' le_rfl (mul_le_mul' h1 h1)
      _ ≤ X := h3

theorem value_inv_le_inv_of_le {F : Type} [Field F] (γ : ScaledAbsoluteValue F) (b y : γ.Γ) (hb : b ≠ 0) (hy : y ≠ 0) (h : b ≤ y) :
    y⁻¹ ≤ b⁻¹ := by
  have := mul_le_mul' (mul_le_mul' h (le_refl b⁻¹)) (le_refl y⁻¹)
  rwa [mul_inv_cancel₀ hb, one_mul, mul_right_comm, mul_inv_cancel₀ hy, one_mul] at this

theorem ScaledAbsoluteValue.isSz {F : Type} [Field F] (γ : ScaledAbsoluteValue F) : IsSz γ.Bd where
  mono := fun {s s' f} h hs =>
    show γ.w f ≤ γ.W ^ s' from le_trans (show γ.w f ≤ γ.W ^ s from h) (pow_le_pow_right' γ.one_le hs)
  mul := fun {s s' f f'} h h' => by
    show γ.w (f * f') ≤ γ.W ^ (s + s')
    rw [map_mul, pow_add]; exact mul_le_mul' h h'
  one := by
    show γ.w 1 ≤ γ.W ^ 0
    rw [map_one, pow_zero]
  sum := fun A c f s k hf hc => by
    show γ.w (∑ j ∈ A, c j • f j) ≤ γ.W ^ (s + k)
    rw [pow_add, mul_comm (γ.W ^ s)]
    exact valuation_sum_zsmul_le γ A c f _ k hf hc

theorem ScaledAbsoluteValue.ofNorm (F : Type) [NormedField F] (W : ℝ) (hW : 2 ≤ W) : ∃ γ : ScaledAbsoluteValue F, ∀ s x, γ.Bd s x ↔ ‖x‖ ≤ W ^ s := by
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨W', hW'⟩ : ∃ W' : NNReal, (W' : ℝ) = W := ⟨⟨W, hW0⟩, rfl⟩
  refine ⟨{ Γ := NNReal, w := nnnormHom, W := W', one_le := ?_, add := ?_ }, ?_⟩
  · show (1 : NNReal) ≤ W'
    exact NNReal.coe_le_coe.1 (show ((1 : NNReal) : ℝ) ≤ (W' : ℝ) by rw [NNReal.coe_one, hW']; linarith)
  · intro a b
    show ‖a + b‖₊ ≤ W' * max ‖a‖₊ ‖b‖₊
    rcases le_total ‖a‖₊ ‖b‖₊ with h | h
    · rw [max_eq_right h]
      have h' : ‖a‖ ≤ ‖b‖ := by
        have := NNReal.coe_le_coe.2 h
        rwa [coe_nnnorm, coe_nnnorm] at this
      have h2 := mul_le_mul_of_nonneg_right hW (norm_nonneg b)
      exact NNReal.coe_le_coe.1 (show ((‖a + b‖₊ : NNReal) : ℝ) ≤ ((W' * ‖b‖₊ : NNReal) : ℝ) by
        rw [NNReal.coe_mul, hW', coe_nnnorm, coe_nnnorm]; linarith [norm_add_le a b])
    · rw [max_eq_left h]
      have h' : ‖b‖ ≤ ‖a‖ := by
        have := NNReal.coe_le_coe.2 h
        rwa [coe_nnnorm, coe_nnnorm] at this
      have h2 := mul_le_mul_of_nonneg_right hW (norm_nonneg a)
      exact NNReal.coe_le_coe.1 (show ((‖a + b‖₊ : NNReal) : ℝ) ≤ ((W' * ‖a‖₊ : NNReal) : ℝ) by
        rw [NNReal.coe_mul, hW', coe_nnnorm, coe_nnnorm]; linarith [norm_add_le a b])
  · intro s x
    show ‖x‖₊ ≤ W' ^ s ↔ ‖x‖ ≤ W ^ s
    constructor
    · intro h
      have h2 := NNReal.coe_le_coe.2 h
      rw [NNReal.coe_pow, hW', coe_nnnorm] at h2
      exact h2
    · intro h
      apply NNReal.coe_le_coe.1
      rw [NNReal.coe_pow, hW', coe_nnnorm]
      exact h

theorem exists_table_value_bound (ι : Type) [Fintype ι] (g c : ℕ) : ∃ C : ℕ, ∀ (F : Type) [Field F] [CharZero F] (γ : ScaledAbsoluteValue F) (n N : ℕ) (cf : TowerCoefficients ι g F) (ζ : F)
    (Z : Tab n ι g F), N ≠ 0 → cf.All (γ.Bd c) → Rel cf N Z → Per N ζ Z → (∀ m, ∃ i, Z m i 0 ≠ 0) → γ.Val C Z := by
  refine ⟨Fintype.card ι + ((Fintype.card ι + (Fintype.card ι + (Fintype.card ι + Fintype.card ι))) + (c + c)), ?_⟩
  intro F _ _ γ n N cf ζ Z hN hcf hR hP hnz
  obtain ⟨-, hr, hnu, had, -, -⟩ := hcf
  have hk2 : Fintype.card ι ≤ 2 ^ Fintype.card ι := (Fintype.card ι).lt_two_pow_self.le
  have hK4 : Fintype.card (ι × ι × ι × ι) ≤
      2 ^ (Fintype.card ι + (Fintype.card ι + (Fintype.card ι + Fintype.card ι))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul hk2 (Nat.mul_le_mul hk2 (Nat.mul_le_mul hk2 hk2))
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨i00, -⟩ := hnz 0
  haveI : Nonempty ι := ⟨i00⟩
  have hζ : γ.w ζ = 1 := by
    have h1 : γ.w ζ ^ N = 1 := by rw [← map_pow, hP.1, map_one]
    exact le_antisymm ((pow_le_one_iff hN).1 h1.le) ((one_le_pow_iff hN).1 h1.ge)
  have hZ : ∀ m i, γ.w (Z m i 0) = γ.w (Z (fun s => (((m s : ZMod N)).val : ℤ)) i 0) := by
    intro m i
    obtain ⟨e, he⟩ := hP.2 (fun s => (((m s : ZMod N)).val : ℤ)) m
      (fun s => by simp only [Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [he i 0, map_mul, map_pow, hζ, one_pow, one_mul]
  obtain ⟨⟨r0, i0⟩, h0⟩ := Finite.exists_max
    (fun p : (Fin n → ZMod N) × ι => γ.w (Z (fun s => ((p.1 s).val : ℤ)) p.2 0))
  have hAll : ∀ m i, γ.w (Z m i 0) ≤ γ.w (Z (fun s => ((r0 s).val : ℤ)) i0 0) :=
    fun m i => (hZ m i).trans_le (h0 ((fun s => (m s : ZMod N)), i))
  generalize (fun s => ((r0 s).val : ℤ)) = m0 at hAll
  have hA0 : γ.w (Z m0 i0 0) ≠ 0 := by
    obtain ⟨i1, hi1⟩ := hnz m0
    intro h
    exact (map_ne_zero γ.w).2 hi1 (le_antisymm ((hAll m0 i1).trans h.le) zero_le')
  have hnull : Z m0 i0 0 * Z m0 i0 0 * (Z m0 i0 0 * Z m0 i0 0) = ∑ p, cf.nu i0 p * Z (m0 + m0) p 0 := by
    rw [← hR.null m0 i0]; ring
  have hA : γ.w (Z m0 i0 0) ≤ γ.W ^ (Fintype.card ι + c) := by
    apply value_le_of_pow_four_le_mul γ _ _ hA0 (one_le_pow_of_one_le' γ.one_le _)
    simp only [← map_mul]
    rw [hnull, pow_add γ.W, mul_assoc]
    apply valuation_sum_le_of_card_le_two_pow γ _ _ _ Finset.univ (by rw [Finset.card_univ]; exact hk2)
    intro p _
    rw [map_mul]
    exact mul_le_mul' (hnu i0 p) (hAll _ _)
  have hmx : ∀ m : Fin n → ℤ, ∃ i, ∀ j, γ.w (Z m j 0) ≤ γ.w (Z m i 0) := fun m => Finite.exists_max _
  choose ib hib using hmx
  have hMres : ∀ m, γ.w (Z m (ib m) 0) =
      γ.w (Z (fun s => (((m s : ZMod N)).val : ℤ)) (ib (fun s => (((m s : ZMod N)).val : ℤ))) 0) := by
    intro m
    exact le_antisymm ((hZ m (ib m)).le.trans (hib _ (ib m))) ((hZ m _).symm.le.trans (hib m _))
  obtain ⟨r1, hr1⟩ := Finite.exists_min
    (fun r : Fin n → ZMod N => γ.w (Z (fun s => ((r s).val : ℤ)) (ib (fun s => ((r s).val : ℤ))) 0))
  have hBmin : ∀ m, γ.w (Z (fun s => ((r1 s).val : ℤ)) (ib (fun s => ((r1 s).val : ℤ))) 0) ≤
      γ.w (Z m (ib m) 0) := fun m => (hr1 (fun s => (m s : ZMod N))).trans (hMres m).symm.le
  have hib1 := hib (fun s => ((r1 s).val : ℤ))
  generalize (fun s => ((r1 s).val : ℤ)) = m1 at hBmin hib1
  set B := γ.w (Z m1 (ib m1) 0) with hBdef
  have hB0 : B ≠ 0 := by
    obtain ⟨i2, hi2⟩ := hnz m1
    intro h
    exact (map_ne_zero γ.w).2 hi2 (le_antisymm ((hib1 i2).trans h.le) zero_le')
  have hsum : ∀ i, Z (m1 + m1) i 0 = ∑ j, ∑ p, cf.r j * cf.ad i j p *
      (Z m1 p.1 0 * Z m1 p.2.1 0 * (Z m1 p.2.2.1 0 * Z m1 p.2.2.2 0)) := by
    intro i
    calc Z (m1 + m1) i 0 = Z (m1 + m1) i 0 * ∑ j, cf.r j * cf.t j := by rw [hR.zero.2, mul_one]
      _ = ∑ j, cf.r j * (Z (m1 + m1) i 0 * Z (m1 - m1) j 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_self, hR.zero.1 j]; ring
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hR.add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
  have hX : B ≤ γ.W ^ (Fintype.card ι + ((Fintype.card ι + (Fintype.card ι + (Fintype.card ι + Fintype.card ι))) + (c + c)))
      * (B * B * (B * B)) := by
    calc B ≤ γ.w (Z (m1 + m1) (ib (m1 + m1)) 0) := hBmin _
      _ ≤ γ.W ^ Fintype.card ι * (γ.W ^ (Fintype.card ι + (Fintype.card ι + (Fintype.card ι + Fintype.card ι))) *
            (γ.W ^ c * γ.W ^ c * (B * B * (B * B)))) := by
          rw [hsum]
          apply valuation_sum_le_of_card_le_two_pow γ _ _ _ Finset.univ (by rw [Finset.card_univ]; exact hk2)
          intro j _
          apply valuation_sum_le_of_card_le_two_pow γ _ _ _ Finset.univ (by rw [Finset.card_univ]; exact hK4)
          intro p _
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (hr j) (had _ j p))
            (mul_le_mul' (mul_le_mul' (hib1 _) (hib1 _)) (mul_le_mul' (hib1 _) (hib1 _)))
      _ = _ := by simp only [pow_add, mul_assoc]
  have hBinv := value_inv_le_of_le_mul_pow_four γ _ _ hB0 (one_le_pow_of_one_le' γ.one_le _) hX
  intro m
  have hy : γ.w (Z m (ib m) 0) ≠ 0 := fun h => hB0 (le_antisymm ((hBmin m).trans h.le) zero_le')
  refine ⟨fun i => ?_, ib m, fun h => hy (by rw [h, map_zero]), ?_⟩
  · show γ.w (Z m i 0) ≤ γ.W ^ _
    exact (hAll m i).trans (hA.trans (pow_le_pow_right' γ.one_le (by omega)))
  · show γ.w (Z m (ib m) 0)⁻¹ ≤ γ.W ^ _
    rw [map_inv₀]
    exact (value_inv_le_inv_of_le γ _ _ hB0 hy (hBmin m)).trans hBinv

end MumfordTateTateForms.LG
