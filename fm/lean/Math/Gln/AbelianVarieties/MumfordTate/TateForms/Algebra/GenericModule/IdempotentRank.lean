import Mathlib

open Matrix Fintype
noncomputable section
namespace MumfordTateTateForms.LU

theorem sum_eq_zero_of_nontrivial_character {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ)
    (hf : ∀ a b, f (a + b) = f a * f b) (a0 : G) (ha : f a0 ≠ 1) : ∑ a, f a = 0 := by
  have h : ∑ a, f a = f a0 * ∑ a, f a := by
    calc ∑ a, f a = ∑ a, f (a0 + a) :=
          (Fintype.sum_equiv (Equiv.addLeft a0) _ _ (fun a => rfl)).symm
      _ = f a0 * ∑ a, f a := by rw [Finset.mul_sum]; simp only [hf]
  have h2 : (1 - f a0) * ∑ a, f a = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm ha))

theorem primitiveRoot_pow_val_add₅ {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (a b : ZMod N) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) N, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    mul_one]

theorem eq_zero_of_primitiveRoot_pow_val_eq_one {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (a : ZMod N)
    (h : ζ ^ a.val = 1) : a = 0 :=
  (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h) (ZMod.val_lt a))

theorem isUnit_neg_eight_zmod_of_odd {N : ℕ} (hN : Odd N) : IsUnit (-8 : ZMod N) := by
  have h : IsUnit ((8 : ℕ) : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr hN)
  simpa using h.neg

theorem idem {n R : Type} [Fintype n] [DecidableEq n] [Ring R] [Algebra ℂ R] {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (E : Matrix n n (ZMod N)) (hE : IsUnit E) (χ : (n → ZMod N) → (n → ZMod N) → ℂ) (hχ : ∀ x μ, χ x μ = ζ ^ (-8 * (x ⬝ᵥ E *ᵥ μ)).val)
    (ρ : (n → ZMod N) × (n → ZMod N) → R) (h0 : ρ 0 = 1) (hρ : ∀ μ μ', ρ (μ + μ') = ρ μ * ρ μ') (e : (n → ZMod N) × (n → ZMod N) → R)
    (he : ∀ p, e p = ((card (n → ZMod N) : ℂ) ^ 2)⁻¹ • ∑ μ, (χ p.1 μ.1 * χ p.2 μ.2) • ρ μ) :
    CompleteOrthogonalIdempotents e ∧ ∀ (u u' : ℤ) x, ∑ μ, χ x μ • ρ (u • μ, u' • μ) =
      (card (n → ZMod N) : ℂ) • ∑ p with u • p.1 + u' • p.2 = x, e p := by
  have hadd := primitiveRoot_pow_val_add₅ hζ
  have h8 := isUnit_neg_eight_zmod_of_odd hN
  obtain ⟨U, hU⟩ := hE
  have hχ1 : ∀ x x' μ, χ (x + x') μ = χ x μ * χ x' μ := by
    intro x x' μ; rw [hχ, hχ, hχ, ← hadd, add_dotProduct, mul_add]
  have hχ2 : ∀ x μ μ', χ x (μ + μ') = χ x μ * χ x μ' := by
    intro x μ μ'; rw [hχ, hχ, hχ, ← hadd, mulVec_add, dotProduct_add, mul_add]
  have hχneg : ∀ x μ, χ x (-μ) = χ (-x) μ := by
    intro x μ; rw [hχ, hχ, mulVec_neg, dotProduct_neg, neg_dotProduct]
  have hχsmul : ∀ (u : ℤ) x μ, χ x (u • μ) = χ (u • x) μ := by
    intro u x μ; rw [hχ, hχ, mulVec_smul, dotProduct_smul, smul_dotProduct]
  have hxne : ∀ x : n → ZMod N, x ≠ 0 → ∃ μ, χ x μ ≠ 1 := by
    intro x hx
    have hy : x ᵥ* E ≠ 0 := by
      intro h1; apply hx
      have := congrArg (fun v => v ᵥ* ((U⁻¹ : (Matrix n n (ZMod N))ˣ) : Matrix n n (ZMod N))) h1
      simpa [vecMul_vecMul, ← hU] using this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine ⟨Pi.single i 1, fun h1 => hi ?_⟩
    rw [hχ, dotProduct_mulVec, dotProduct_single, mul_one] at h1
    exact h8.mul_right_eq_zero.mp (eq_zero_of_primitiveRoot_pow_val_eq_one hζ _ h1)
  have hmne : ∀ μ : n → ZMod N, μ ≠ 0 → ∃ x, χ x μ ≠ 1 := by
    intro μ hμ
    have hy : E *ᵥ μ ≠ 0 := by
      intro h1; apply hμ
      have := congrArg (fun v => ((U⁻¹ : (Matrix n n (ZMod N))ˣ) : Matrix n n (ZMod N)) *ᵥ v) h1
      simpa [mulVec_mulVec, ← hU] using this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine ⟨Pi.single i 1, fun h1 => hi ?_⟩
    rw [hχ, single_dotProduct, one_mul] at h1
    exact h8.mul_right_eq_zero.mp (eq_zero_of_primitiveRoot_pow_val_eq_one hζ _ h1)
  have hS1 : ∀ y : n → ZMod N, ∑ μ, χ y μ = if y = 0 then (card (n → ZMod N) : ℂ) else 0 := by
    intro y
    split_ifs with hy
    · subst hy; simp [hχ]
    · obtain ⟨μ0, h⟩ := hxne y hy
      exact sum_eq_zero_of_nontrivial_character (χ y) (hχ2 y) μ0 h
  have hS2 : ∀ μ : n → ZMod N, ∑ x, χ x μ = if μ = 0 then (card (n → ZMod N) : ℂ) else 0 := by
    intro μ
    split_ifs with hμ
    · subst hμ; simp [hχ]
    · obtain ⟨x0, h⟩ := hmne μ hμ
      exact sum_eq_zero_of_nontrivial_character (fun x => χ x μ) (fun a b => hχ1 a b μ) x0 h
  have hP1 : ∀ q : (n → ZMod N) × (n → ZMod N), ∑ μ : (n → ZMod N) × (n → ZMod N),
      χ q.1 μ.1 * χ q.2 μ.2 = if q = 0 then (card (n → ZMod N) : ℂ) ^ 2 else 0 := by
    rintro ⟨a, b⟩
    rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, hS1, hS1]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]
  have hP2 : ∀ μ : (n → ZMod N) × (n → ZMod N), ∑ p : (n → ZMod N) × (n → ZMod N),
      χ p.1 μ.1 * χ p.2 μ.2 = if μ = 0 then (card (n → ZMod N) : ℂ) ^ 2 else 0 := by
    rintro ⟨a, b⟩
    rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, hS2, hS2]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]
  have hc : (card (n → ZMod N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsh : ∀ l p : (n → ZMod N) × (n → ZMod N),
      ρ l * e p = (χ p.1 (-l.1) * χ p.2 (-l.2)) • e p := by
    intro l p
    have hre : ∑ μ, ρ l * ((χ p.1 μ.1 * χ p.2 μ.2) • ρ μ)
        = ∑ ν, (χ p.1 (ν.1 - l.1) * χ p.2 (ν.2 - l.2)) • ρ ν :=
      Fintype.sum_equiv (Equiv.addLeft l) _ _ (fun μ => by
        simp only [Equiv.coe_addLeft, mul_smul_comm, hρ, Prod.fst_add, Prod.snd_add,
          add_sub_cancel_left])
    rw [he, mul_smul_comm, smul_comm]
    congr 1
    rw [Finset.mul_sum, hre, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [sub_eq_neg_add, sub_eq_neg_add, hχ2, hχ2, smul_smul]
    congr 1; ring
  have hprod : ∀ p q, e p * e q = (if p = q then (1 : ℂ) else 0) • e q := by
    intro p q
    have hsum : ∑ μ : (n → ZMod N) × (n → ZMod N),
        (χ p.1 μ.1 * χ p.2 μ.2) * (χ q.1 (-μ.1) * χ q.2 (-μ.2))
        = if p - q = 0 then (card (n → ZMod N) : ℂ) ^ 2 else 0 := by
      refine (Finset.sum_congr rfl (fun μ _ => ?_)).trans (hP1 (p - q))
      rw [Prod.fst_sub, Prod.snd_sub, sub_eq_add_neg, sub_eq_add_neg, hχ1, hχ1, hχneg, hχneg]
      ring
    calc e p * e q = ((card (n → ZMod N) : ℂ) ^ 2)⁻¹ •
          ∑ μ, (χ p.1 μ.1 * χ p.2 μ.2) • (ρ μ * e q) := by
          rw [he p, smul_mul_assoc, Finset.sum_mul]; simp only [smul_mul_assoc]
      _ = (((card (n → ZMod N) : ℂ) ^ 2)⁻¹ * ∑ μ : (n → ZMod N) × (n → ZMod N),
          (χ p.1 μ.1 * χ p.2 μ.2) * (χ q.1 (-μ.1) * χ q.2 (-μ.2))) • e q := by
          rw [mul_smul, Finset.sum_smul]; simp only [hsh, smul_smul]
      _ = _ := by
          rw [hsum]
          by_cases hpq : p = q
          · subst hpq
            rw [if_pos (sub_self p), if_pos rfl, inv_mul_cancel₀ (pow_ne_zero 2 hc)]
          · rw [if_neg (sub_ne_zero.mpr hpq), if_neg hpq, mul_zero]
  have hcomp : ∑ p, e p = 1 := by
    simp only [he]
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [← Finset.sum_smul, hP2, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, h0]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]
  refine ⟨⟨⟨fun p => ?_, fun p q hpq => ?_⟩, hcomp⟩, ?_⟩
  · show e p * e p = e p
    rw [hprod, if_pos rfl, one_smul]
  · show e p * e q = 0
    rw [hprod, if_neg hpq, zero_smul]
  intro u u' x
  calc ∑ μ, χ x μ • ρ (u • μ, u' • μ) = ∑ μ, χ x μ • (ρ (u • μ, u' • μ) * ∑ p, e p) := by
        rw [hcomp]; simp only [mul_one]
    _ = ∑ μ, ∑ p, (χ x μ * (χ p.1 (-(u • μ)) * χ p.2 (-(u' • μ)))) • e p := by
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [hsh, smul_smul]
    _ = ∑ p, (∑ μ, χ (x + (u • -p.1 + u' • -p.2)) μ) • e p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        congr 1
        rw [hχneg, hχneg, hχsmul, hχsmul, hχ1, hχ1]
    _ = ∑ p, (if u • p.1 + u' • p.2 = x then (card (n → ZMod N) : ℂ) else 0) • e p := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [hS1]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [smul_neg, smul_neg, ← neg_add, ← sub_eq_add_neg, sub_eq_zero]
        exact eq_comm
    _ = _ := by
        rw [Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        split_ifs <;> simp

theorem rank_idem {K n : Type} [Field K] [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : IsIdempotentElem M) : (M.rank : K) = M.trace := by
  have hid : IsIdempotentElem (Matrix.toLin' M) := by
    show Matrix.toLin' M * Matrix.toLin' M = Matrix.toLin' M
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace, Matrix.rank, Matrix.toLin'_apply']

end MumfordTateTateForms.LU
