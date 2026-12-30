import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Theta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

namespace Addition

def term (Ω : Matrix (Fin g) (Fin g) ℂ) (v b : Fin g → ℚ) : ℂ :=
  exp (Real.pi * I * ∑ i, (∑ j, v i * Ω i j * v j + 2 * v i * b i))

def thetaChar (Ω : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℚ) : ℂ :=
  ∑' m : Fin g → ℤ, term Ω (fun i => m i + a i) b

theorem summable_term (hΩ : IsPeriodMatrix Ω) (a b : Fin g → ℚ) :
    Summable fun m : Fin g → ℤ => ‖term Ω (fun i => m i + a i) b‖ := by
  refine ((Forms.Siegel.Theta.isPositive_of_posDef hΩ.2).summable fun i => a i).congr fun m => ?_
  simp [term, Forms.Siegel.Theta.gaussian, norm_exp, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem thetaChar_congr (Ω : Matrix (Fin g) (Fin g) ℂ) {a a' : Fin g → ℚ} (b : Fin g → ℚ)
    (n : Fin g → ℤ) (h : ∀ i, a i = n i + a' i) : thetaChar Ω a b = thetaChar Ω a' b := by
  refine .trans ?_ ((Equiv.addRight n).tsum_eq _)
  simp [thetaChar, h, add_assoc]

theorem thetaChar_add_right (Ω : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℚ) (n : Fin g → ℤ) :
    thetaChar Ω a (fun i => b i + n i) =
      exp (Real.pi * I * (∑ i, 2 * a i * n i : ℚ)) * thetaChar Ω a b := by
  rw [thetaChar, thetaChar, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [term, term, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨∑ i, m i * n i, ?_⟩
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem term_mul_term (Ω : Matrix (Fin g) (Fin g) ℂ) (v w b b' : Fin g → ℚ) :
    term Ω (v + w) b * term Ω (v - w) b' = term (Ω + Ω) v (b + b') * term (Ω + Ω) w (b - b') := by
  simp only [term, ← exp_add, ← mul_add, ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply,
    Matrix.add_apply]
  congr 3 with i
  conv_lhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  push_cast
  exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) (by ring)

theorem exists_eq_two_mul_add (m : Fin g → ℤ) :
    ∃ (k : Fin g → ℤ) (ε : Fin g → Fin 2), ∀ i, m i = 2 * k i + (ε i : ℕ) :=
  ⟨fun i => m i / 2, fun i => ⟨(m i % 2).toNat, by omega⟩, fun i => by dsimp only; omega⟩

theorem thetaChar_mul (hΩ : IsPeriodMatrix Ω) (a b a' b' : Fin g → ℚ) :
    thetaChar Ω a b * thetaChar Ω a' b' = ∑ ε : Fin g → Fin 2,
      thetaChar (Ω + Ω) (fun i => (a i + a' i + (ε i : ℕ)) / 2) (b + b') *
        thetaChar (Ω + Ω) (fun i => (a i - a' i + (ε i : ℕ)) / 2) (b - b') := by
  have h₂ : IsPeriodMatrix (Ω + Ω) := ⟨hΩ.1.add hΩ.1, hΩ.2.add hΩ.2⟩
  have bij : Function.Bijective fun q : (Fin g → Fin 2) × (Fin g → ℤ) × (Fin g → ℤ) =>
      (fun i => q.2.1 i + q.2.2 i + (q.1 i : ℕ), fun i => q.2.1 i - q.2.2 i) := by
    refine ⟨fun q q' h => ?_, fun m => ?_⟩
    · simp only [Prod.ext_iff, funext_iff, ← forall_and] at h ⊢
      exact fun i => by have := h i; omega
    · obtain ⟨k, ε, h⟩ := exists_eq_two_mul_add fun i => m.1 i + m.2 i
      refine ⟨(ε, k, fun i => k i - m.2 i), ?_⟩
      simp only [Prod.ext_iff, funext_iff, ← forall_and]
      exact fun i => by have := h i; omega
  have cauchy {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : IsPeriodMatrix Ω) (a b a' b') :=
    (summable_term hΩ a b).of_norm.hasSum.mul (summable_term hΩ a' b').of_norm.hasSum
      (summable_mul_of_summable_norm (summable_term hΩ a b) (summable_term hΩ a' b') :)
  refine (((Equiv.ofBijective _ bij).hasSum_iff.2 (cauchy hΩ a b a' b')).prod_fiberwise
    fun ε => ?_).unique (hasSum_fintype _)
  refine (cauchy h₂ _ _ _ _).congr_fun fun q => ?_
  rw [← term_mul_term]
  refine congrArg₂ (term Ω · b * term Ω · b') ?_ ?_ <;> ext i <;> simp <;> ring

theorem isGreatest_norm_sum_sign {K : Type} [NormedField K] [IsUltrametricDist K]
    (h₂ : ‖(2 : K)‖ = 1) (c : (Fin g → Fin 2) → K) :
    (∀ n : Fin g → ℤ, ∃ δ, ‖∑ ε : Fin g → Fin 2, (∏ i, (-1) ^ ((ε i : ℕ) * n i)) * c ε‖ ≤ ‖c δ‖) ∧
    ∀ δ, ∃ n : Fin g → ℤ, ‖c δ‖ ≤ ‖∑ ε : Fin g → Fin 2, (∏ i, (-1) ^ ((ε i : ℕ) * n i)) * c ε‖ := by
  have le (c : (Fin g → Fin 2) → K) (n : Fin g → ℤ) :
      ∃ δ, ‖∑ ε : Fin g → Fin 2, (∏ i, (-1) ^ ((ε i : ℕ) * n i)) * c ε‖ ≤ ‖c δ‖ := by
    simpa using IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
      fun ε : Fin g → Fin 2 => (∏ i, (-1 : K) ^ ((ε i : ℕ) * n i)) * c ε
  refine ⟨le c, fun δ => ?_⟩
  obtain ⟨n, hn⟩ := le (fun n => ∑ ε : Fin g → Fin 2,
    (∏ i, (-1) ^ ((ε i : ℕ) * (n i : ℕ) : ℤ)) * c ε) fun i => (δ i : ℕ)
  refine ⟨_, le_trans (le_of_eq ?_) hn⟩
  have one (δ ε : Fin 2) : ∑ n : Fin 2,
      (-1 : K) ^ ((n : ℕ) * (δ : ℕ) : ℤ) * (-1) ^ ((ε : ℕ) * (n : ℕ) : ℤ) = if δ = ε then 2 else 0 := by
    fin_cases δ <;> fin_cases ε <;> norm_num
  have orth (ε : Fin g → Fin 2) := Fintype.prod_sum fun i (n : Fin 2) =>
    (-1 : K) ^ ((n : ℕ) * (δ i : ℕ) : ℤ) * (-1) ^ ((ε i : ℕ) * (n : ℕ) : ℤ)
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← orth, one, Fintype.prod_ite_zero, ← funext_iff]
  simp [h₂]

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

theorem thetaNorm_eq (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) :
    thetaNorm ι Ω x =
      ‖ι (thetaChar Ω (fun i => x (Fin.castAdd g i)) fun i => x (Fin.natAdd g i))‖ := by
  rw [← one_mul (thetaNorm ι Ω x),
    ← norm_map_exp_ratCast ι (∑ i, x (Fin.castAdd g i) * x (Fin.natAdd g i)), thetaNorm, ← norm_mul,
    ← map_mul, theta, ← tsum_mul_left]
  refine congrArg (‖ι ·‖) (tsum_congr fun m => ?_)
  rw [← exp_add, ← mul_add, term]
  congr 2
  push_cast
  simp only [dotProduct, mulVec, ← Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

def secondOrder (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) (m : Fin g → ℤ) : ℂ :=
  thetaChar (Ω + Ω) (fun i => (x (Fin.castAdd g i) + m i) / 2) fun i => x (Fin.natAdd g i)

theorem exists_secondOrder_le (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) :
    ∃ ε : Fin g → Fin 2, ∀ m, ‖ι (secondOrder Ω x m)‖ ≤ ‖ι (secondOrder Ω x fun i => (ε i : ℕ))‖ := by
  refine (Finite.exists_max fun ε : Fin g → Fin 2 => ‖ι (secondOrder Ω x fun i => (ε i : ℕ))‖).imp
    fun ε h m => ?_
  obtain ⟨k, δ, hm⟩ := exists_eq_two_mul_add m
  exact (congrArg (‖ι ·‖) (thetaChar_congr _ _ k fun i => by rw [hm]; push_cast; ring)).trans_le (h δ)

theorem thetaNorm_mul (hΩ : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℚ) (m n : Fin g → ℤ) :
    thetaNorm ι Ω (x + (2⁻¹ : ℚ) • (Int.cast ∘ Fin.append m n)) *
      thetaNorm ι Ω (y + (2⁻¹ : ℚ) • (Int.cast ∘ Fin.append m n)) =
    ‖∑ ε : Fin g → Fin 2, (∏ i, (-1) ^ ((ε i : ℕ) * n i)) *
      (ι (secondOrder Ω (x + y) fun i => m i + (ε i : ℕ)) *
        ι (secondOrder Ω (x - y) fun i => (ε i : ℕ)))‖ := by
  have key (ε : Fin g → Fin 2) := thetaChar_add_right (Ω + Ω)
    (fun i => ((x + y) (Fin.castAdd g i) + (m i + (ε i : ℕ) : ℤ)) / 2)
    (fun i => (x + y) (Fin.natAdd g i)) n
  have sign (ε : Fin g → Fin 2) :
      exp (Real.pi * I * (∑ i, 2 * (((x + y) (Fin.castAdd g i) + (m i + (ε i : ℕ) : ℤ)) / 2) * n i : ℚ)) =
        exp (Real.pi * I * (∑ i, ((x + y) (Fin.castAdd g i) + m i) * n i : ℚ)) *
          ∏ i, (-1) ^ ((ε i : ℕ) * n i) := by
    simp only [← exp_pi_mul_I, ← exp_int_mul, ← exp_sum, ← exp_add, Rat.cast_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [thetaNorm_eq, thetaNorm_eq, ← norm_mul, ← map_mul, thetaChar_mul hΩ]
  refine .trans ?_ (one_mul _)
  rw [← norm_map_exp_ratCast ι (∑ i, ((x + y) (Fin.castAdd g i) + m i) * n i), ← norm_mul, map_sum,
    Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ε _ => ?_)
  have := congrArg (fun z => ι (z * secondOrder Ω (x - y) fun i => (ε i : ℕ))) (key ε)
  rw [sign] at this
  refine .trans ?_ (this.trans ?_)
  · unfold secondOrder
    congr 3 <;> ext i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Fin.append_left,
        Fin.append_right, smul_eq_mul] <;> push_cast <;> ring
  · simp only [map_mul, map_prod, map_zpow₀, map_neg, map_one, mul_assoc, secondOrder]

end Addition

open Addition in
theorem exists_isGreatest_thetaNorm_mul {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (hp : p ≠ 2)
    (hΩ : IsPeriodMatrix Ω) : ∃ N : (Fin (g + g) → ℚ) → ℝ, ∀ x y,
      IsGreatest (Set.range fun n : Fin (g + g) → ℤ =>
        thetaNorm ι Ω (x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) * thetaNorm ι Ω (y + (2⁻¹ : ℚ) • (Int.cast ∘ n)))
        (N (x + y) * N (x - y)) := by
  choose ε hε using exists_secondOrder_le ι Ω
  refine ⟨fun x => ‖ι (secondOrder Ω x fun i => (ε x i : ℕ))‖, fun x y => ?_⟩
  have H (m : Fin g → ℤ) := isGreatest_norm_sum_sign (norm_two_eq_one hp) fun ε =>
    ι (secondOrder Ω (x + y) fun i => m i + (ε i : ℕ)) * ι (secondOrder Ω (x - y) fun i => (ε i : ℕ))
  simp only [← thetaNorm_mul ι hΩ, norm_mul] at H
  refine (and_iff_right_of_imp fun le => ?_).2 ?_
  · obtain ⟨n, hn⟩ := (H fun i => (ε (x + y) i : ℕ) - (ε (x - y) i : ℕ)).2 (ε (x - y))
    simp only [sub_add_cancel] at hn
    exact ⟨_, le_antisymm (le ⟨_, rfl⟩) hn⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨δ, hδ⟩ := (H fun i => n (Fin.castAdd g i)).1 fun i => n (Fin.natAdd g i)
    rw [Fin.append_castAdd_natAdd] at hδ
    exact hδ.trans (mul_le_mul (hε _ _) (hε _ _) (norm_nonneg _) (norm_nonneg _))

end MainClauses.AnabelianReciprocity.ProP.Reduction
