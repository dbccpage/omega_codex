import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergStatement
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
section

namespace ResidualImage
open Polynomial Module

theorem stPure : PureWeilDeligneRegularMonodromy := by
  intro V _ _ _ m q Φ N w ξ hq hm hξ hch hN ⟨hw, hbij⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hdim : finrank ℂ V = m := by
    rw [← Φ.charpoly_natDegree, hch, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]; simp
  have hev : ∀ μ, Φ.HasEigenvalue μ ↔ ∃ i : Fin m, μ = ξ * (q : ℂ) ^ (i : ℕ) := fun μ => by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, hch, isRoot_prod]
    simp only [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_univ, true_and]
  have hpi : ∀ {i j : ℕ}, (q : ℂ) ^ i = (q : ℂ) ^ j → i = j := fun h =>
    Nat.pow_right_injective hq (by exact_mod_cast h)
  have hinj : Function.Injective fun i : Fin m => ξ * (q : ℂ) ^ (i : ℕ) := fun i j h =>
    Fin.ext (hpi (mul_left_cancel₀ hξ h))
  choose v hv using fun i : Fin m => ((hev _).mpr ⟨i, rfl⟩).exists_hasEigenvector
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hshift : ∀ k μ y, Φ y = μ • y → Φ ((N ^ k) y) = (μ / (q : ℂ) ^ k) • (N ^ k) y := by
    intro k μ y hy
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have := congrArg (· ((N ^ k) y)) hN
      simp only [End.mul_apply, LinearMap.smul_apply, ih, map_smul] at this
      rw [pow_succ' N, End.mul_apply, pow_succ', mul_comm, ← div_div, div_eq_inv_mul, mul_smul,
        this, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hkill : ∀ (i : Fin m) k, (i : ℕ) < k → (N ^ k) (v i) = 0 := by
    intro i k hik
    by_contra h
    have h1 := hshift k _ _ (hv i).apply_eq_smul
    obtain ⟨j, hj⟩ := (hev _).mp
      (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h1, h⟩)
    rw [div_eq_iff (pow_ne_zero k hq0), mul_assoc, ← pow_add] at hj
    have := hpi (mul_left_cancel₀ hξ hj)
    omega
  have hmem : ∀ (i : Fin m) (j : ℝ), ‖ξ * (q : ℂ) ^ (i : ℕ)‖ ^ 2 = (q : ℝ) ^ j →
      v i ∈ wtSpace q Φ j := fun i j h =>
    (le_iSup₂_of_le (f := fun (μ : ℂ) (_ : ‖μ‖ ^ 2 = (q : ℝ) ^ j) => Φ.maxGenEigenspace μ) _ h
      End.eigenspace_le_maxGenEigenspace) (hv i).1
  let t : Fin m := ⟨m - 1, by omega⟩
  let z : Fin m := ⟨0, hm⟩
  have hreg : N ^ (m - 1) ≠ 0 := by
    intro h0
    have hz : ∀ k, m - 1 ≤ k → N ^ k = 0 := fun k hk => pow_eq_zero_of_le hk h0
    obtain ⟨a, ha⟩ := hw _ ((hev _).mpr ⟨t, rfl⟩)
    obtain ⟨b, hb⟩ := hw _ ((hev _).mpr ⟨z, rfl⟩)
    have hab : a = b + 2 * ((m - 1 : ℕ) : ℤ) := by
      have h1 : (q : ℝ) ^ (w + a) = (q : ℝ) ^ (w + b + ((2 * (m - 1) : ℕ) : ℝ)) := by
        rw [Real.rpow_add (by linarith) (w + b), Real.rpow_natCast, ← ha, ← hb]
        simp only [t, z, norm_mul, norm_pow, Complex.norm_natCast]; ring
      have h2 := le_antisymm ((Real.rpow_le_rpow_left_iff hq1).mp h1.le)
        ((Real.rpow_le_rpow_left_iff hq1).mp h1.ge)
      have h3 : (a : ℝ) = b + ((2 * (m - 1) : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    by_cases hc : ((m - 1 : ℕ) : ℤ) ≤ a
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      refine (hv t).2 ((hbij k).injOn (hmem t _ (by simpa using ha)) (Submodule.zero_mem _) ?_)
      rw [hz k (by omega)]; simp
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
      have hb' : (b : ℝ) = -k := by exact_mod_cast (show b = -(k : ℤ) by omega)
      obtain ⟨y, -, hy⟩ := (hbij k).surjOn (hmem z _ (by rw [hb, hb', sub_eq_add_neg]))
      rw [hz k (by omega)] at hy
      exact (hv z).2 hy.symm
  refine ⟨hreg, ?_⟩
  have htop : (N ^ (m - 1)) (v t) ≠ 0 := by
    intro h0
    let b₀ := basisOfLinearIndependentOfCardEqFinrank
      (Φ.eigenvectors_linearIndependent' _ hinj v hv) (by simp [hdim])
    refine hreg (b₀.ext fun i => ?_)
    simp only [b₀, coe_basisOfLinearIndependentOfCardEqFinrank, LinearMap.zero_apply]
    by_cases hi : i = t
    · rw [hi, h0]
    · exact hkill i _ (by have := i.2; have := Fin.val_ne_of_ne hi; simp only [t] at this; omega)
  have hb : ∀ i : Fin m, Φ.HasEigenvector (ξ * (q : ℂ) ^ (i : ℕ)) ((N ^ (m - 1 - i)) (v t)) := by
    intro i
    have hi := i.2
    refine ⟨End.mem_eigenspace_iff.mpr ?_, fun h0 => htop ?_⟩
    · rw [hshift _ _ _ (hv t).apply_eq_smul]
      congr 1
      rw [div_eq_iff (pow_ne_zero _ hq0), mul_assoc, ← pow_add]
      congr 2; simp only [t]; omega
    · rw [show m - 1 = i + (m - 1 - i) by omega, pow_add, End.mul_apply, h0, map_zero]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank
    (Φ.eigenvectors_linearIndependent' _ hinj _ hb) (by simp [hdim]), ?_, ?_, ?_⟩
  all_goals simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
  · exact fun i => (hb i).apply_eq_smul
  · intro i j hij
    have := j.2
    rw [← End.mul_apply, ← pow_succ']; congr 2; omega
  · intro i hi
    rw [← End.mul_apply, ← pow_succ']
    exact hkill t _ (by simp only [t]; omega)

section Lift
variable {E : Type} [Field E] {m : ℕ}

theorem regularNilpotent_pow_apply (k : ℕ) (i j : Fin m) :
    (regularNilpotent E m ^ k) i j = if (j : ℕ) = i + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [regularNilpotent, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i + k, by have := j.2; omega⟩ : Fin m)]
      · simp [h, add_assoc]
      · intro b _ hb; rw [if_neg fun h' => hb (Fin.ext h')]
      · simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs <;> first | rfl | omega

theorem regularNilpotent_pow_eq_zero : regularNilpotent E m ^ m = 0 := by
  ext i j; rw [regularNilpotent_pow_apply, if_neg (by have := j.2; omega)]; rfl

theorem exp_smul_regularNilpotent_apply [CharZero E] (t : E) (i j : Fin m) :
    IsNilpotent.exp (t • regularNilpotent E m) i j =
      if i ≤ j then t ^ ((j : ℕ) - i) / ((j : ℕ) - i).factorial else 0 := by
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [_root_.smul_pow, regularNilpotent_pow_eq_zero, smul_zero]),
    Matrix.sum_apply]
  simp only [_root_.smul_pow, Matrix.smul_apply, regularNilpotent_pow_apply, smul_ite, smul_zero]
  split_ifs with h
  · have h' : (i : ℕ) ≤ j := h
    rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [if_pos (by omega), smul_eq_mul, mul_one, Rat.smul_def, div_eq_inv_mul]; simp
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.mpr (by have := j.2; omega)) hb
  · have h' : ¬ (i : ℕ) ≤ j := h
    exact Finset.sum_eq_zero fun b _ => if_neg (by omega)

end Lift

theorem stLift : SteinbergLiftOfTrivial := by
  intro G _ _ l m hl ε κ hεc hκc hε hκ hco
  have hε0 : ∀ g, ε g ≠ 0 := fun g => ((Group.isUnit g).map ε).ne_zero
  have hε1 : ∀ g, ‖ε g‖ = 1 := fun g => by
    have := Padic.norm_eq_of_norm_sub_lt_right (z1 := ε g) (z2 := 1) (by simpa using hε g)
    simpa using this
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hl.out.ne_zero
  have hf0 : ∀ k : ℕ, (0 : ℝ) < ‖(k.factorial : ℚ_[l])‖ := fun k =>
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (hf0 m) hl1
  set c : ℚ_[l] := (l : ℚ_[l]) ^ a with hc
  have hca : ‖c‖ < ‖(m.factorial : ℚ_[l])‖ := by rwa [hc, norm_pow]
  have hnat : ∀ n : ℕ, ‖(n : ℚ_[l])‖ ≤ 1 := fun n => by simpa using Padic.norm_int_le_one (p := l) n
  have hfk : ∀ k ≤ m, ‖(m.factorial : ℚ_[l])‖ ≤ ‖(k.factorial : ℚ_[l])‖ := fun k hk => by
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hk
    rw [hd, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hnat d)
  have hnil : ∀ t : ℚ_[l], IsNilpotent (t • regularNilpotent ℚ_[l] m) := fun t =>
    IsNilpotent.smul ⟨m, regularNilpotent_pow_eq_zero⟩ t
  let D : G → Matrix (Fin m) (Fin m) ℚ_[l] := fun g => Matrix.diagonal fun i => (ε g ^ (i : ℕ))⁻¹
  have hD : ∀ g t, D g * IsNilpotent.exp (t • regularNilpotent ℚ_[l] m) =
      IsNilpotent.exp ((ε g * t) • regularNilpotent ℚ_[l] m) * D g := fun g t => by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, exp_smul_regularNilpotent_apply]
    split_ifs with h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from h)
      have := hε0 g
      rw [hk, Nat.add_sub_cancel_left, mul_pow, pow_add]; field_simp
    · simp
  have hκ1 : κ 1 = 0 := by simpa using hco 1 1
  let ρ : G →* Matrix (Fin m) (Fin m) ℚ_[l] :=
    { toFun := fun g => IsNilpotent.exp ((κ g * c) • regularNilpotent ℚ_[l] m) * D g
      map_one' := by simp [hκ1, D]
      map_mul' := fun g h => by
        rw [mul_assoc, ← mul_assoc (D g), hD, mul_assoc, ← mul_assoc,
          ← IsNilpotent.exp_add_of_commute
            (((Commute.refl _).smul_left _).smul_right _) (hnil _) (hnil _), ← add_smul, hco]
        congr 1
        · congr 2; ring
        · simp [D, mul_pow, mul_comm] }
  have hρ : ∀ g i j, ρ g i j = (if i ≤ j then (κ g * c) ^ ((j : ℕ) - i) /
      ((j : ℕ) - i).factorial else 0) * (ε g ^ (j : ℕ))⁻¹ := fun g i j => by
    simp only [ρ, D, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_diagonal, exp_smul_regularNilpotent_apply]
  refine ⟨a, ρ, ?_, fun g i j => ?_, fun g i j h => ?_, fun g i => ?_, fun σ hσ => ?_,
    fun hm h0 => ?_, regularNilpotent_pow_eq_zero⟩
  · refine continuous_matrix fun i j => ?_
    simp only [hρ]
    refine Continuous.mul ?_ ((hεc.pow _).inv₀ fun g => pow_ne_zero _ (hε0 g))
    split_ifs
    · exact ((hκc.mul continuous_const).pow _).div_const _
    · exact continuous_const
  · rw [Matrix.sub_apply, hρ]
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show (i : ℕ) < j from h)
      have := j.2
      rw [if_pos h.le, Matrix.one_apply_ne h.ne, sub_zero, norm_mul, norm_inv, norm_pow, hε1,
        one_pow, inv_one, mul_one, norm_div, div_lt_one (hf0 _),
        show (j : ℕ) - i = k + 1 by omega, norm_pow]
      have h1 : ‖κ g * c‖ ≤ ‖c‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hκ g)
      have h2 : ‖κ g * c‖ ≤ 1 := h1.trans (hca.le.trans (hnat _))
      calc _ ≤ ‖κ g * c‖ := pow_le_of_le_one (norm_nonneg _) h2 (by omega)
        _ < _ := h1.trans_lt (hca.trans_le (hfk _ (by omega)))
    · simp only [le_refl, if_true, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, Matrix.one_apply_eq]
      have h1 : ∀ n : ℕ, ‖ε g ^ n - 1‖ < 1 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show ε g ^ (n + 1) - 1 = ε g * (ε g ^ n - 1) + (ε g - 1) by ring]
          refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ (hε g))
          rwa [norm_mul, hε1, one_mul]
      have := hε0 g
      rw [show (ε g ^ (i : ℕ))⁻¹ - 1 = -((ε g ^ (i : ℕ))⁻¹ * (ε g ^ (i : ℕ) - 1)) by field_simp; ring,
        norm_neg, norm_mul, norm_inv, norm_pow, hε1, one_pow, inv_one, one_mul]
      exact h1 i
    · rw [if_neg h.not_ge, Matrix.one_apply_ne h.ne']; simp
  · rw [hρ, if_neg h.not_ge, zero_mul]
  · simp [hρ]
  · simp [ρ, D, hσ, smul_smul, hc]
  · have := congrFun₂ h0 ⟨0, hm⟩ ⟨m - 1, by omega⟩
    rw [_root_.smul_pow, Matrix.smul_apply, regularNilpotent_pow_apply] at this
    simp [hl0] at this

end ResidualImage
end
section

namespace ResidualImage
open Polynomial Module

section Twist
variable {E A : Type} [Field E] [Ring A] [Algebra E A]

theorem aeval_mulRight (s : A) (p : E[X]) :
    aeval (LinearMap.mulRight E s : End E A) p = LinearMap.mulRight E (aeval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => ext x; simp [hp, hq, mul_add]
  | monomial n a =>
    ext x
    simp [aeval_monomial, LinearMap.pow_mulRight, Algebra.algebraMap_eq_smul_one]

theorem aeval_mulLeft (s : A) (p : E[X]) :
    aeval (LinearMap.mulLeft E s : End E A) p = LinearMap.mulLeft E (aeval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => ext x; simp [hp, hq, add_mul]
  | monomial n a =>
    ext x
    simp [aeval_monomial, LinearMap.pow_mulLeft, Algebra.algebraMap_eq_smul_one]

end Twist

theorem mul_semisimple_eq_smul_of_jordan_decomposition {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (s n f : End E V) (c : E) (hs : s.IsSemisimple) (hn : IsNilpotent n)
    (hc : Commute s n) (hf : f * (s + n) = c • ((s + n) * f)) : f * s = c • (s * f) := by
  set S : End E (End E V) := LinearMap.mulRight E s - c • LinearMap.mulLeft E s with hS
  set M : End E (End E V) := LinearMap.mulRight E n - c • LinearMap.mulLeft E n with hM
  have hsq := hs.minpoly_squarefree
  have h1 : End.IsSemisimple (LinearMap.mulRight E s : End E (End E V)) :=
    End.isSemisimple_of_squarefree_aeval_eq_zero hsq (by
      rw [aeval_mulRight, minpoly.aeval]; ext1; simp)
  have h2 : End.IsSemisimple (LinearMap.mulLeft E s : End E (End E V)) :=
    End.isSemisimple_of_squarefree_aeval_eq_zero hsq (by
      rw [aeval_mulLeft, minpoly.aeval]; ext1; simp)
  have hSs : S.IsSemisimple := by
    refine End.IsSemisimple.sub_of_commute ?_ h1 (End.IsSemisimple_smul c h2)
    ext1 x; simp [mul_assoc]
  have hMn : IsNilpotent M := by
    obtain ⟨k, hk⟩ := hn
    refine Commute.isNilpotent_sub ?_ ⟨k, ?_⟩ (IsNilpotent.smul ⟨k, ?_⟩ c)
    · ext1 x; simp [mul_assoc]
    · rw [LinearMap.pow_mulRight, hk]; ext1; simp
    · rw [LinearMap.pow_mulLeft, hk]; ext1; simp
  have hSM : Commute S M := by
    ext1 x
    simp only [hS, hM, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub, mul_assoc, hc.eq]
    rw [← mul_assoc s n, ← mul_assoc n s, hc.eq]; abel
  have hm : f ∈ (S + M).genEigenspace 0 1 := by
    rw [End.mem_genEigenspace_one]
    simp only [hS, hM, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, zero_smul]
    rw [mul_add, add_mul, smul_add] at hf
    rw [sub_add_sub_comm, hf, sub_self]
  have := End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hm
    ((Commute.refl S).add_left hSM.symm) hSs.isFinitelySemisimple (by simpa using hMn)
  simpa [hS, sub_eq_zero] using this

theorem homTateTwistVanishing_holds : HomTateTwistVanishing := by
  intro W E V _ _ _ _ _ _ r χ deg N φ s u hr hc hs hu H f ⟨hf, hN⟩
  have hc' : Commute (s : End E V) u := hc.units_val
  have hΦ : (r φ : End E V) = s + s * (u - 1) := by rw [hr, Units.val_mul, mul_sub, mul_one]; abel
  have hcs : Commute (s : End E V) (u - 1) := hc'.sub_right (Commute.one_right _)
  have h1 := mul_semisimple_eq_smul_of_jordan_decomposition (s : End E V) (s * (u - 1)) f (χ φ) hs (hcs.isNilpotent_mul_left hu)
    ((Commute.refl _).mul_right hcs) (by rw [← hΦ]; exact hf φ)
  have h2 := hf φ
  simp only [hr, Units.val_mul] at h2
  rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, mul_assoc] at h2
  have h3 : Commute f (u : End E V) :=
    (Units.mul_right_inj s).mp (smul_right_injective _ (χ φ).ne_zero h2)
  refine H f ⟨fun w => ?_, hN⟩
  have h4 : Commute f ((u ^ (-deg w) : (End E V)ˣ) : End E V) := h3.units_zpow_right _
  simp only [Units.val_mul]
  rw [← mul_assoc, hf w, smul_mul_assoc, mul_assoc, h4.eq, mul_assoc]

theorem pow_sub_one_eq {R : Type} [Ring R] (A : R) (n : ℕ) :
    ∃ B : R, Commute A B ∧ (1 + A) ^ n - 1 = A * (n + A * B) := by
  induction n with
  | zero => exact ⟨0, Commute.zero_right _, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨n + B + A * B, ?_, ?_⟩
    · exact ((Nat.commute_cast A n).add_right hB).add_right ((Commute.refl A).mul_right hB)
    · rw [pow_succ', eq_add_of_sub_eq h]; push_cast
      noncomm_ring

theorem isUnit_nat_add {E R : Type} [Field E] [CharZero E] [Ring R] [Algebra E R] {A B : R}
    (hA : IsNilpotent A) (hB : Commute A B) {n : ℕ} (hn : 0 < n) : IsUnit ((n : R) + A * B) := by
  have h1 : IsUnit (n : R) := by
    rw [← map_natCast (algebraMap E R)]
    exact (IsUnit.mk0 (n : E) (Nat.cast_ne_zero.mpr hn.ne')).map _
  exact (hB.isNilpotent_mul_right hA).isUnit_add_left_of_commute h1 (Nat.commute_cast _ n)

theorem stInertia : SteinbergInertiaUnipotent := by
  intro E _ _ m n g v hn hg hc hv hp
  have h1 : IsNilpotent (g * v - 1) := ⟨m, by
    have := Matrix.aeval_self_charpoly (g * v)
    rw [hp] at this; simpa using this⟩
  have hvu : IsUnit v := by simpa using hv.isUnit_one_add
  have h2 : IsNilpotent ((g - 1) * v) := by
    have : (g - 1) * v = (g * v - 1) - (v - 1) := by noncomm_ring
    rw [this]
    refine Commute.isNilpotent_sub ?_ h1 hv
    exact ((hc.mul_left (Commute.refl v)).sub_left (Commute.one_left v)).sub_right
      (Commute.one_right _)
  have h3 : IsNilpotent (g - 1) := by
    obtain ⟨k, hk⟩ := h2
    rw [(hc.sub_left (Commute.one_left v)).mul_pow] at hk
    exact ⟨k, (hvu.pow k).mul_left_eq_zero.mp hk⟩
  obtain ⟨B, hB, h⟩ := pow_sub_one_eq (g - 1) n
  rw [add_sub_cancel, hg, sub_self] at h
  exact sub_eq_zero.mp ((isUnit_nat_add (E := E) h3 hB hn).mul_left_eq_zero.mp h.symm)

end ResidualImage
end
section

namespace ResidualImage
open Polynomial Module LinearMap

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

omit [FiniteDimensional E V] in
theorem range_succ (A : End E V) (i : ℕ) : range (A ^ (i + 1)) = (range (A ^ i)).map A := by
  rw [pow_succ', End.mul_eq_comp, range_comp]

omit [FiniteDimensional E V] in
theorem range_succ_le (A : End E V) (i : ℕ) : range (A ^ (i + 1)) ≤ range (A ^ i) := by
  rw [pow_succ, End.mul_eq_comp]; exact range_comp_le_range _ _

theorem rank_pow {A : End E V} (hA : IsNilpotent A) (j : ℕ) :
    ∀ i, A ^ (i + j) ≠ 0 → j + 1 ≤ finrank E (range (A ^ i)) := by
  induction j with
  | zero =>
    intro i h
    rw [Nat.zero_add, Nat.one_le_iff_ne_zero]
    intro h0
    exact h (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  | succ j ih =>
    intro i h
    have h1 := ih (i + 1) (by rwa [add_assoc, add_comm 1 j])
    have hlt : range (A ^ (i + 1)) < range (A ^ i) := by
      refine lt_of_le_of_ne (range_succ_le A i) fun he => h ?_
      have : ∀ k, range (A ^ (i + k)) = range (A ^ i) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [← add_assoc, range_succ, ihk, ← range_succ, he]
      obtain ⟨k, hk⟩ := hA
      have h2 := this k
      rw [pow_add, hk, mul_zero, range_zero] at h2
      rw [pow_add, range_eq_bot.mp h2.symm, zero_mul]
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem exists_cyc {A : End E V} (hA : IsNilpotent A) (h : A ^ (finrank E V - 1) ≠ 0) :
    ∃ v, ∀ x, ∃ (a : E) (y : V), x = a • v + A y := by
  have h1 : finrank E (V ⧸ range A) ≤ 1 := by
    have h2 := Submodule.finrank_quotient_add_finrank (range A)
    by_cases hn : finrank E V ≤ 1
    · omega
    · have := rank_pow hA (finrank E V - 2) 1 (by
        rwa [show 1 + (finrank E V - 2) = finrank E V - 1 by omega])
      rw [pow_one] at this; omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨v, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hv (Submodule.Quotient.mk x)
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
  obtain ⟨y, hy⟩ := hc
  exact ⟨c, y, by rw [hy]; abel⟩

omit [FiniteDimensional E V] in
theorem inv_eq_range {A : End E V} (hA : IsNilpotent A) {v : V}
    (hv : ∀ x, ∃ (a : E) (y : V), x = a • v + A y) {p : Submodule E V} (hp : p.map A ≤ p) :
    ∃ j, p = range (A ^ j) := by
  classical
  obtain ⟨k, hk⟩ := hA
  by_cases hb : p = ⊥
  · exact ⟨k, by rw [hb, hk, range_zero]⟩
  have hex : ∃ j, ¬ p ≤ range (A ^ (j + 1)) :=
    ⟨k, by rw [pow_succ, hk, zero_mul, range_zero]; exact fun h => hb (le_bot_iff.mp h)⟩
  set j := Nat.find hex
  have hle : p ≤ range (A ^ j) := by
    rcases hj : j with _ | i
    · intro x _; exact ⟨x, by simp⟩
    · exact not_not.mp (Nat.find_min hex (show i < j by omega))
  obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.mp (Nat.find_spec hex)
  obtain ⟨x, rfl⟩ := hle hw
  obtain ⟨a, y, rfl⟩ := hv x
  have ha : a ≠ 0 := by
    rintro rfl
    exact hw' ⟨y, by simp [pow_succ]; rfl⟩
  have hpow : ∀ i, ∀ z ∈ p, (A ^ i) z ∈ p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro z hz; rw [pow_succ', End.mul_apply]; exact hp ⟨_, ih z hz, rfl⟩
  have key : ∀ i, range (A ^ (j + i + 1)) ≤ p → range (A ^ (j + i)) ≤ p := by
    rintro i h _ ⟨x, rfl⟩
    obtain ⟨b, z, rfl⟩ := hv x
    have h1 := hpow i _ hw
    rw [← End.mul_apply, ← pow_add, add_comm i j, map_add, map_smul] at h1
    have h2 : ∀ z, (A ^ (j + i)) (A z) ∈ p := fun z => h ⟨z, by rw [pow_succ, End.mul_apply]⟩
    have h3 := (p.smul_mem_iff ha).mp ((p.add_mem_iff_left (h2 y)).mp h1)
    rw [map_add, map_smul]
    exact p.add_mem (p.smul_mem _ h3) (h2 z)
  refine ⟨j, le_antisymm hle ?_⟩
  refine Nat.decreasingInduction (n := k) (motive := fun i _ => range (A ^ (j + i)) ≤ p)
    (fun i _ h => key i h) ?_ (Nat.zero_le k)
  rw [pow_add, hk, mul_zero, range_zero]; exact bot_le

omit [FiniteDimensional E V] in
theorem range_anti (A : End E V) : Antitone fun i => range (A ^ i) :=
  antitone_nat_of_succ_le (range_succ_le A)

omit [FiniteDimensional E V] in
theorem inv_total {A : End E V} (hA : IsNilpotent A) {v : V}
    (hv : ∀ x, ∃ (a : E) (y : V), x = a • v + A y) {p p' : Submodule E V} (hp : p.map A ≤ p)
    (hp' : p'.map A ≤ p') : p ≤ p' ∨ p' ≤ p := by
  obtain ⟨i, rfl⟩ := inv_eq_range hA hv hp
  obtain ⟨j, rfl⟩ := inv_eq_range hA hv hp'
  rcases le_total i j with h | h
  · exact Or.inr (range_anti A h)
  · exact Or.inl (range_anti A h)

theorem stIrred : SteinbergRestrictionIrreducible := by
  intro G E V _ _ _ _ _ _ r σ c T H hH hss hσ hnil hreg p hp
  have hK : H.normalCore.index ≠ 0 := by
    have : H.FiniteIndex := ⟨hH⟩
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hK σ
  have hunit : ∀ g, IsUnit (r g) := fun g => (Group.isUnit g).map r
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 : (1 : End E V) = 0 := by
      have := hunit σ; rw [hσ, zero_smul] at this; exact (isUnit_zero_iff.mp this).symm
    exact hreg (by rw [← mul_one (_ ^ _), h1, mul_zero])
  obtain ⟨B, hB, h⟩ := pow_sub_one_eq (T - 1) n
  rw [add_sub_cancel] at h
  have hU := isUnit_nat_add (E := E) hnil hB hn
  have hcm : Commute (T - 1) (n + (T - 1) * B) :=
    (Nat.commute_cast _ n).add_right ((Commute.refl _).mul_right hB)
  have hA : IsNilpotent (T ^ n - 1) := h ▸ hcm.isNilpotent_mul_right hnil
  have hA' : (T ^ n - 1) ^ (finrank E V - 1) ≠ 0 := by
    rw [h, hcm.mul_pow]
    exact fun h0 => hreg ((hU.pow _).mul_left_eq_zero.mp h0)
  obtain ⟨v, hv⟩ := exists_cyc hA hA'
  have hinv : ∀ q : Submodule E V, q.map (r (σ ^ n)) ≤ q → q.map (T ^ n - 1) ≤ q := by
    rintro q hq _ ⟨x, hx, rfl⟩
    have h1 : r (σ ^ n) x ∈ q := hq ⟨x, hx, rfl⟩
    rw [map_pow, hσ, _root_.smul_pow, LinearMap.smul_apply, q.smul_mem_iff (pow_ne_zero n hc)] at h1
    exact q.sub_mem h1 hx
  have hp1 := hinv p (hp _ (H.normalCore_le hmem))
  have hG : ∀ g, p.map (r g) ≤ p := by
    intro g
    have h2 : (p.map (r g)).map (r (σ ^ n)) ≤ p.map (r g) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r (g⁻¹ * σ ^ n * g) x, hp _ (H.normalCore_le ?_) ⟨x, hx, rfl⟩, ?_⟩
      · exact (inferInstance : H.normalCore.Normal).conj_mem' _ hmem g
      · rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    rcases inv_total hA hv hp1 (hinv _ h2) with h3 | h3
    · exact (Submodule.eq_of_le_of_finrank_le h3 (Submodule.finrank_map_le _ _)).ge
    · exact h3
  obtain ⟨p', hp', hco⟩ := hss p hG
  rcases inv_total hA hv hp1 (hinv _ (hp' _)) with h3 | h3
  · exact Or.inl (hco.disjoint.eq_bot_of_le h3)
  · exact Or.inr (hco.codisjoint.eq_top_of_le h3)

omit [FiniteDimensional E V] in
theorem eq_zero_of_weight {A B Φ f : End E V} {c d : E} (hA : IsNilpotent A) {v : V}
    (hv : ∀ x, ∃ (a : E) (y : V), x = a • v + A y) (hΦ : Function.Surjective Φ)
    (hB : Commute A B) (hΦA : Φ * A = A * (c • 1 + A * B) * Φ) (hf : Commute f A)
    (hfΦ : Φ * f = d • (f * Φ)) (j₀ : ℕ) (hd : ∀ j, j₀ ≤ j → d ≠ c ^ j)
    (h0 : range f ≤ range (A ^ j₀)) : f = 0 := by
  set U : End E V := c • 1 + A * B with hUdef
  have hAU : Commute A U :=
    ((Commute.one_right A).smul_right c).add_right ((Commute.refl A).mul_right hB)
  have hpow : ∀ j, Φ * A ^ j = A ^ j * U ^ j * Φ := fun j => by
    rw [← hAU.mul_pow]; exact (SemiconjBy.pow_right hΦA j).eq
  have hU : ∀ j, ∃ D, U ^ j = c ^ j • 1 + A * D := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨c • D + c ^ j • B + B * A * D, ?_⟩
      rw [pow_succ', hD, hUdef, pow_succ' c]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        mul_assoc, smul_add]
      rw [mul_comm (c ^ j) c]; abel
  have step : ∀ j, j₀ ≤ j → range f ≤ range (A ^ j) → range f ≤ range (A ^ (j + 1)) := by
    intro j hj h
    set Q := range (A ^ (j + 1))
    have hg : ∀ t, Q.mkQ ((A ^ j) (A t)) = 0 := fun t =>
      (Submodule.Quotient.mk_eq_zero Q).mpr ⟨t, by rw [pow_succ, End.mul_apply]⟩
    have hAf : ∀ t, Q.mkQ (f (A t)) = 0 := fun t => by
      obtain ⟨t', ht'⟩ := h ⟨t, rfl⟩
      rw [← End.mul_apply, hf.eq, End.mul_apply, ← ht', ← End.mul_apply, ← pow_succ', pow_succ,
        End.mul_apply, hg]
    have hΦg : ∀ t, Q.mkQ ((A ^ j) (Φ (A t))) = 0 := fun t => by
      rw [← End.mul_apply Φ, hΦA, mul_assoc, End.mul_apply, hg]
    obtain ⟨a, z, hz⟩ := hv (Φ v)
    have hfv : Q.mkQ (f v) = 0 := by
      obtain ⟨x, hx⟩ := h ⟨v, rfl⟩
      by_cases ha : a = 0
      · obtain ⟨x', rfl⟩ := hΦ x
        obtain ⟨b, y, rfl⟩ := hv x'
        rw [← hx]; simp only [map_add, map_smul, hz, ha, zero_smul, hg, hΦg, smul_zero, add_zero, map_zero]
      · obtain ⟨b, y, rfl⟩ := hv x
        obtain ⟨D, hD⟩ := hU j
        have e1 : Q.mkQ (f v) = b • Q.mkQ ((A ^ j) v) := by
          rw [← hx]; simp only [map_add, map_smul, hg, add_zero]
        have e2 : Q.mkQ (Φ (f v)) = (c ^ j * a) • Q.mkQ (f v) := by
          rw [e1, ← hx, ← End.mul_apply Φ, hpow, hD]
          simp only [End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply, map_add, map_smul, hz,
            hg, hΦg, smul_zero, add_zero, smul_smul]
          congr 1; ring
        have e3 : Q.mkQ (Φ (f v)) = (d * a) • Q.mkQ (f v) := by
          rw [← End.mul_apply Φ, hfΦ]
          simp only [End.mul_apply, LinearMap.smul_apply, map_add, map_smul, hz, hAf, add_zero, smul_smul]
        rw [e2, ← sub_eq_zero, ← sub_smul, ← sub_mul, smul_eq_zero] at e3
        exact e3.resolve_left (mul_ne_zero (sub_ne_zero.mpr (hd j hj).symm) ha)
    rintro _ ⟨x, rfl⟩
    obtain ⟨b, y, rfl⟩ := hv x
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simp only [map_add, map_smul, hfv, hAf, smul_zero, add_zero]
  have hall : ∀ j, j₀ ≤ j → range f ≤ range (A ^ j) := fun j hj =>
    Nat.le_induction h0 step j hj
  obtain ⟨k, hk⟩ := hA
  have := hall (j₀ + k) (Nat.le_add_right _ _)
  rw [pow_add, hk, mul_zero, range_zero] at this
  exact range_eq_bot.mp (le_bot_iff.mp this)

theorem stCoh : SteinbergAdjointCohomology := by
  intro E _ _ m q Φ T hq ⟨hΦ, hn, hreg, hrel⟩ f hfT
  set L := Matrix.toLinAlgEquiv' (R := E) (n := Fin m)
  obtain ⟨B, hB, h⟩ := pow_sub_one_eq (T - 1) q
  rw [add_sub_cancel] at h
  have hA : IsNilpotent (L (T - 1)) := IsNilpotent.map ⟨m, hn⟩ L
  obtain ⟨v, hv⟩ := exists_cyc hA (by
    rw [← map_pow, map_ne_zero_iff _ L.injective]; simpa using hreg)
  have hs : Function.Surjective (L Φ) := ((End.isUnit_iff _).mp (hΦ.map L)).2
  have hΦA : L Φ * L (T - 1) = L (T - 1) * ((q : E) • 1 + L (T - 1) * L B) * L Φ := by
    have : Φ * (T - 1) = (T - 1) * (q + (T - 1) * B) * Φ := by
      rw [← h, mul_sub, hrel, sub_mul, mul_one, one_mul]
    have h2 := congrArg L this
    simp only [map_mul, map_add, map_natCast] at h2
    rw [h2, ← Algebra.algebraMap_eq_smul_one, map_natCast]
  have hf : Commute (L f) (L (T - 1)) :=
    ((show Commute f T from hfT).sub_right (Commute.one_right f)).map L
  have hq0 : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : ∀ j, 1 ≤ j → (1 : E) ≠ (q : E) ^ j := fun j hj h1 => by
    have : 1 = q ^ j := by exact_mod_cast h1
    have := Nat.one_lt_pow (show j ≠ 0 by omega) (show 1 < q by omega)
    omega
  constructor
  · intro hfΦ
    obtain ⟨b, y, hy⟩ := hv (L f v)
    refine ⟨b, L.injective ?_⟩
    rw [map_smul, map_one, ← sub_eq_zero]
    refine eq_zero_of_weight (d := 1) hA hv hs (hB.map L) hΦA
      (hf.sub_left ((Commute.one_left _).smul_left b)) ?_ 1 hq1 ?_
    · rw [one_smul, mul_sub, sub_mul, ← map_mul, ← hfΦ, map_mul]; simp
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, z, rfl⟩ := hv x
      refine ⟨a • y + (L f z - b • z), ?_⟩
      have := congrArg (· z) hf.eq
      simp only [End.mul_apply] at this
      generalize L (T - 1) = A at *
      simp only [pow_one, map_add, map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, hy, this]
      simp
  · intro hfΦ
    refine L.injective ?_
    rw [map_zero]
    refine eq_zero_of_weight (d := (q : E)⁻¹) hA hv hs (hB.map L) hΦA hf ?_ 0 ?_ ?_
    · rw [← map_mul, ← map_mul, hfΦ, map_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    · intro j _ h1
      exact hq1 (j + 1) (by omega) (by rw [pow_succ, ← h1, inv_mul_cancel₀ hq0])
    · intro x _; exact ⟨x, by simp⟩

end ResidualImage
end
section

namespace ResidualImage
open MvPowerSeries Ultrapatching

theorem mem_of_completion {R : Type} [CommRing R] [IsNoetherianRing R] {I P : Ideal R} [P.IsPrime]
    (hI : I ≠ ⊤) (hP : P ≤ I) {f : R} (hf : algebraMap R (AdicCompletion I R) f = 0) : f ∈ P := by
  have h1 : f ∈ (⨅ i : ℕ, I ^ i • ⊤ : Submodule R R) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    have := congrArg (AdicCompletion.evalₐ I n) hf
    rw [AlgHom.commutes, map_zero] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.mp this
  obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff f).mp h1
  have h2 : (1 - r.1) * f ∈ P := by
    rw [sub_mul, one_mul, ← smul_eq_mul, hr, sub_self]; exact P.zero_mem
  refine (‹P.IsPrime›.mem_or_mem h2).resolve_left fun h => hI ?_
  rw [Ideal.eq_top_iff_one]
  simpa using I.add_mem (hP h) r.2

theorem uniq_min {R : Type} [CommRing R] {K I : Ideal R} [K.IsPrime] (hK : K ≤ I)
    (h : ∀ P : Ideal R, P.IsPrime → P ≤ I → K ≤ P) : ∃! P, P ∈ minimalPrimes R ∧ P ≤ I := by
  refine ⟨K, ⟨⟨⟨inferInstance, bot_le⟩, fun P hP hle => h P hP.1 (hle.trans hK)⟩, hK⟩, ?_⟩
  rintro P ⟨hP, hle⟩
  exact le_antisymm (hP.2 ⟨inferInstance, bot_le⟩ (h P hP.1.1 hle)) (h P hP.1.1 hle)

theorem kisinRingSmoothPointComparison_holds : KisinRingSmoothPointComparison := by
  intro R₀ R₁ R' E _ _ _ _ _ _ ϖ _ π 𝔪 h𝔪 𝔮 d hπ hker hq ⟨e⟩
  have : IsNoetherianRing R₁ := IsLocalization.isNoetherianRing (Submonoid.powers ϖ) R₁ ‹_›
  have : IsDomain (MvPowerSeries (Fin d) E) := NoZeroDivisors.to_isDomain _
  have : IsDomain (AdicCompletion 𝔪 R₁) := e.toMulEquiv.isDomain _
  set K := RingHom.ker (algebraMap R₁ (AdicCompletion 𝔪 R₁))
  have hK : K.IsPrime := RingHom.ker_isPrime _
  have hle : ∀ P : Ideal R₁, P.IsPrime → P ≤ 𝔪 → K ≤ P := fun P _ hP f hf =>
    mem_of_completion h𝔪.ne_top hP hf
  refine ⟨uniq_min (hle 𝔪 h𝔪 le_rfl) hle, ?_⟩
  set K₀ := K.comap (algebraMap R₀ R₁)
  have : (K₀.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (hker.trans (nilradical_le_prime K₀))
  refine uniq_min (K := K₀.map π) ?_ fun P hP hPq => ?_
  · rw [Ideal.map_le_iff_le_comap, hq]; exact Ideal.comap_mono (hle 𝔪 h𝔪 le_rfl)
  · rw [Ideal.map_le_iff_le_comap]
    have h0 : P.comap π ≤ 𝔪.comap (algebraMap R₀ R₁) := hq ▸ Ideal.comap_mono hPq
    have hd : Disjoint (Submonoid.powers ϖ : Set R₀) (P.comap π) := by
      refine Set.disjoint_left.mpr fun x hx hx' => h𝔪.ne_top ?_
      exact 𝔪.eq_top_of_isUnit_mem (h0 hx') (IsLocalization.map_units R₁ ⟨x, hx⟩)
    have h1 := IsLocalization.isPrime_of_isPrime_disjoint _ R₁ _ inferInstance hd
    have h2 := IsLocalization.under_map_of_isPrime_disjoint _ R₁ inferInstance hd
    rw [← h2]
    exact Ideal.comap_mono (hle _ h1 (Ideal.map_le_iff_le_comap.mpr h0))

variable {E σ ι : Type} [Field E] [Fintype σ] [Fintype ι]

theorem coeff_of_mem_pow {n : ℕ} {f : MvPowerSeries σ E} (hf : f ∈ VariablesIdeal₅ σ E ^ n) (d : σ →₀ ℕ)
    (hd : d.degree < n) : coeff d f = 0 := by
  rw [← ker_constantCoeff, RingHom.ker_eq_comap_bot, mem_pow_comap_iff] at hf
  have := hf d
  rwa [Ideal.bot_pow (by omega), Ideal.mem_bot] at this

theorem sub_C_mem (f : MvPowerSeries σ E) : f - C (constantCoeff f) ∈ VariablesIdeal₅ σ E := by
  rw [← ker_constantCoeff, RingHom.mem_ker]; simp

noncomputable def Dv (b : σ → E) : MvPowerSeries σ E →ₗ[E] E :=
  ∑ s, b s • coeff (Finsupp.single s 1)

theorem directionalDeriv_C_mul (b : σ → E) (a : E) (f : MvPowerSeries σ E) : Dv b (C a * f) = a * Dv b f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem directionalDeriv_C (b : σ → E) (a : E) : Dv b (C a) = 0 := by
  classical
  simp [Dv, coeff_C]

theorem directionalDeriv_X [DecidableEq σ] (b : σ → E) (s : σ) : Dv b (X s) = b s := by
  simp [Dv, coeff_X, Finsupp.single_left_inj]

theorem directionalDerivativeAtOrigin_mul (b : σ → E) (f g : MvPowerSeries σ E) :
    Dv b (f * g) = constantCoeff f * Dv b g + Dv b f * constantCoeff g := by
  have h : Dv b ((f - C (constantCoeff f)) * (g - C (constantCoeff g))) = 0 := by
    have := Ideal.mul_mem_mul (sub_C_mem f) (sub_C_mem g)
    rw [← pow_two] at this
    simp only [Dv, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_eq_zero fun s _ => by rw [coeff_of_mem_pow this _ (by simp), smul_zero]
  rw [sub_mul, mul_sub, mul_sub, mul_comm f (C _), ← map_mul C] at h
  simp only [map_sub, directionalDeriv_C_mul, directionalDeriv_C] at h
  linear_combination h

omit [Fintype σ] [Fintype ι] in
theorem const_X_eq_zero (ψ : MvPowerSeries ι E →+* MvPowerSeries σ E) (hC : ∀ a, ψ (C a) = C a)
    (i : ι) : constantCoeff (ψ (X i)) = 0 := by
  by_contra h
  have : IsUnit (X i - C (constantCoeff (ψ (X i))) : MvPowerSeries ι E) := by
    rw [isUnit_iff_constantCoeff]; simpa using h
  have := isUnit_iff_constantCoeff.mp (this.map ψ)
  simp [hC] at this

theorem directionalDeriv_map_eq_zero (ψ : MvPowerSeries ι E →+* MvPowerSeries σ E) (hC : ∀ a, ψ (C a) = C a)
    (b : σ → E) (hb : ∀ i, Dv b (ψ (X i)) = 0) (f : MvPowerSeries ι E) : Dv b (ψ f) = 0 := by
  have key : ∀ g ∈ VariablesIdeal₅ ι E, constantCoeff (ψ g) = 0 ∧ Dv b (ψ g) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨const_X_eq_zero ψ hC i, hb i⟩
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul a x _ hx => simp [directionalDerivativeAtOrigin_mul, hx.1, hx.2]
  have := (key _ (sub_C_mem f)).2
  simpa [hC, directionalDeriv_C] using this

theorem isAdicComplete_variablesIdeal_mvPowerSeries : IsAdicComplete (VariablesIdeal₅ σ E) (MvPowerSeries σ E) := by
  have h : IsAdicComplete (IsLocalRing.maximalIdeal E) E := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have := complete_ps (σ := σ) (A := E)
  rwa [maximalIdeal_eq, IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
    ker_constantCoeff] at this

theorem inj_of_sub_mem (α : MvPowerSeries ι E →+* MvPowerSeries ι E) (hC : ∀ a, α (C a) = C a)
    (hX : ∀ i, α (X i) - X i ∈ VariablesIdeal₅ ι E ^ 2) : Function.Injective α := by
  have hXm : ∀ i, X i ∈ VariablesIdeal₅ ι E := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hm : ∀ g ∈ VariablesIdeal₅ ι E, α g ∈ VariablesIdeal₅ ι E := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simpa using Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero (hX i)) (hXm i)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  have h0 : ∀ g, α g - g ∈ VariablesIdeal₅ ι E := fun g => by
    have := Ideal.sub_mem _ (hm _ (sub_C_mem g)) (sub_C_mem g)
    rwa [map_sub, hC, sub_sub_sub_cancel_right] at this
  have hid : ∀ a x, α (a * x) - a * x = α a * (α x - x) + (α a - a) * x := fun a x => by
    rw [map_mul]; ring
  have h1 : ∀ g ∈ VariablesIdeal₅ ι E, α g - g ∈ VariablesIdeal₅ ι E ^ 2 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hX i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hx hy
    | smul a x hx' hx =>
      rw [smul_eq_mul, hid]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx)
        (by rw [pow_two]; exact Ideal.mul_mem_mul (h0 a) hx')
  have hk : ∀ k, ∀ g ∈ VariablesIdeal₅ ι E ^ k, α g - g ∈ VariablesIdeal₅ ι E ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro g _; simpa using h0 g
    | succ k ih =>
      intro g hg
      rw [pow_succ'] at hg
      refine Submodule.mul_induction_on hg (fun a ha x hx => ?_) fun x y hx hy => ?_
      · rw [hid]
        refine Ideal.add_mem _ ?_ ?_
        · rw [pow_succ']; exact Ideal.mul_mem_mul (hm a ha) (ih x hx)
        · rw [add_assoc, add_comm k, pow_add]; exact Ideal.mul_mem_mul (h1 a ha) hx
      · rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hx hy
  rw [injective_iff_map_eq_zero]
  intro f hf
  have : ∀ k, f ∈ VariablesIdeal₅ ι E ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa [hf] using hk k f ih
  ext d
  exact coeff_of_mem_pow (this (d.degree + 1)) d (Nat.lt_succ_self _)

theorem inj_of_jacobian (ψ : MvPowerSeries ι E →+* MvPowerSeries σ E) (hC : ∀ a, ψ (C a) = C a)
    (hJ : Function.Surjective fun (b : σ → E) (i : ι) => Dv b (ψ (X i))) :
    Function.Injective ψ := by
  classical
  choose M hM using fun j : ι => hJ (Pi.single j 1)
  have hXm : ∀ i, X i ∈ VariablesIdeal₅ ι E := fun i => Ideal.subset_span ⟨i, rfl⟩
  have := isAdicComplete_variablesIdeal_mvPowerSeries (σ := ι) (E := E)
  obtain ⟨Λ, hΛC, hΛX⟩ := exists_lift (σ := σ) (VariablesIdeal₅ ι E) (C : E →+* MvPowerSeries ι E)
    (fun s => ∑ j, C (M j s) * X j)
    (fun s => Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hXm j))
  refine Function.Injective.of_comp (f := Λ)
    (inj_of_sub_mem (Λ.comp ψ) (fun a => by simp [hC, hΛC]) fun i => ?_)
  set g := ψ (X i) - ∑ s, C (coeff (Finsupp.single s 1) (ψ (X i))) * X s with hg
  have hg2 : g ∈ VariablesIdeal₅ σ E ^ 2 := by
    refine mem_variablesIdeal_pow_of_coeff_eq_zero fun d hd => ?_
    by_cases h0 : d = 0
    · subst h0
      simp [hg, const_X_eq_zero ψ hC i]
    · have h1 : d.degree = 1 := by
        have := (Finsupp.degree_eq_zero_iff d).not.mpr h0
        omega
      obtain ⟨s, rfl⟩ := (Finsupp.range_single_one (σ := σ)).ge h1
      simp [hg, coeff_X, Finsupp.single_left_inj]
  have hmap : (VariablesIdeal₅ σ E).map Λ ≤ VariablesIdeal₅ ι E := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [hΛX]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hXm j)
  have h2 := Ideal.mem_map_of_mem Λ hg2
  rw [Ideal.map_pow] at h2
  convert Ideal.pow_right_mono hmap 2 h2 using 1
  simp only [hg, map_sub, map_sum, map_mul, hΛC, hΛX, RingHom.comp_apply, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have : ∀ j, ∑ s, C (coeff (Finsupp.single s 1) (ψ (X i))) * (C (M j s) * X j) =
      (C (Dv (M j) (ψ (X i))) * X j : MvPowerSeries ι E) := fun j => by
    simp only [Dv, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, map_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [this, fun j => congrFun (hM j) i]
  simp [Pi.single_apply, apply_ite]

end ResidualImage
end
section

namespace ResidualImage
open Ultrapatching Polynomial

theorem exists_extend {R B : Type} [CommRing R] [CommRing B] (I : Ideal R) (J : Ideal B)
    [IsAdicComplete J B] (ψ : R →+* B) (h : I ≤ J.comap ψ) :
    ∃ f : AdicCompletion I R →+* B, ∀ r, f (algebraMap R _ r) = ψ r := by
  have hn : ∀ n, I ^ n ≤ (J ^ n).comap ψ := fun n =>
    (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow ψ n)
  let F : ∀ n, AdicCompletion I R →+* B ⧸ J ^ n := fun n =>
    (Ideal.quotientMap _ ψ (hn n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hF : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (F n) = F m := by
    intro m n hle
    ext z
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R z
    have h1 : c.val m - c.val n ∈ I ^ m := by simpa using SModEq.sub_mem.mp (c.property hle)
    simp only [F, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    rw [eq_comm, Ideal.Quotient.eq, ← map_sub]
    exact hn m h1
  refine ⟨IsAdicComplete.liftRingHom J F hF, fun r => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff J B) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom]
  simp [F, AdicCompletion.algebraMap_apply]

theorem charpoly_scale {B : Type} [CommRing B] [IsDomain B] [Infinite B] {m : ℕ} (U : Bˣ)
    (M : Matrix (Fin m) (Fin m) B) (l : Fin m → B) (h : M.charpoly = ∏ i, (X - C (l i))) :
    ((U : B) • M).charpoly = ∏ i, (X - C (U * l i)) := by
  refine Polynomial.funext fun t => ?_
  have h1 := congrArg (eval ((U⁻¹ : Bˣ) * t)) h
  rw [Matrix.eval_charpoly] at h1 ⊢
  have : Matrix.scalar (Fin m) t - (U : B) • M =
      (U : B) • (Matrix.scalar (Fin m) ((U⁻¹ : Bˣ) * t) - M) := by
    ext i j; by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [this, Matrix.det_smul, h1]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp [mul_sub]

theorem trace_of_charpoly {B : Type} [CommRing B] {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) B) (l : Fin m → B) (h : M.charpoly = ∏ i, (X - C (l i))) :
    M.trace = ∑ i, l i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, prod_X_sub_C_nextCoeff, neg_neg]

variable {E : Type} [Field E] {m : ℕ}

theorem genericMatrixNearOne_map_constantCoeff : (genericMatrixNearOne E m).map MvPowerSeries.constantCoeff = 1 := by
  ext i j; by_cases h : i = j <;> simp [genericMatrixNearOne, h, Matrix.one_apply]

theorem directionalDerivativeAtOrigin_genericMatrixNearOne (b : Option (Fin m × Fin m) → E) (i j : Fin m) :
    Dv b (genericMatrixNearOne E m i j) = b (some (i, j)) := by
  have := directionalDeriv_C b 1
  rw [map_one] at this
  by_cases h : i = j <;> simp [genericMatrixNearOne, h, directionalDeriv_X, this]

theorem isUnit_genericMatrixNearOne : IsUnit (genericMatrixNearOne E m) := by
  rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, genericMatrixNearOne_map_constantCoeff]
  simp

theorem tangent_eq (b : Option (Fin m × Fin m) → E) (M : Matrix (Fin m) (Fin m) (FamRing E m))
    (M₀ : Matrix (Fin m) (Fin m) E) (U : FamRing E m) (hU : MvPowerSeries.constantCoeff U = 1)
    (h0 : ∀ i j, MvPowerSeries.constantCoeff (M i j) = M₀ i j) (hD : ∀ i j, Dv b (M i j) = 0)
    (h : M * genericMatrixNearOne E m = U • (genericMatrixNearOne E m * M₀.map MvPowerSeries.C)) :
    M₀ * Matrix.of (fun i j => b (some (i, j))) =
      Matrix.of (fun i j => b (some (i, j))) * M₀ + Dv b U • M₀ := by
  ext i j
  have h1 := congrArg (fun N => Dv b (N i j)) h
  have h2 : MvPowerSeries.constantCoeff ((genericMatrixNearOne E m * M₀.map MvPowerSeries.C :
      Matrix (Fin m) (Fin m) (FamRing E m)) i j) = M₀ i j := by
    have := congrFun₂ (Matrix.map_mul (L := genericMatrixNearOne E m) (M := M₀.map MvPowerSeries.C)
      (f := MvPowerSeries.constantCoeff)) i j
    rw [genericMatrixNearOne_map_constantCoeff, one_mul] at this
    simpa using this
  simp only [Matrix.smul_apply, smul_eq_mul, directionalDerivativeAtOrigin_mul, hU, h2] at h1
  simpa [Matrix.mul_apply, directionalDerivativeAtOrigin_mul, h0, hD, directionalDerivativeAtOrigin_genericMatrixNearOne, directionalDeriv_C] using h1

theorem flat_zpow (b : Option (Fin m × Fin m) → E) (u : (FamRing E m)ˣ)
    (h1 : MvPowerSeries.constantCoeff (u : FamRing E m) = 1) (h2 : Dv b u = 0) (n : ℤ) :
    MvPowerSeries.constantCoeff ((u ^ n : (FamRing E m)ˣ) : FamRing E m) = 1 ∧
      Dv b ((u ^ n : (FamRing E m)ˣ) : FamRing E m) = 0 := by
  have h0 : Dv b 1 = 0 := by simpa using directionalDeriv_C b 1
  let S : Subgroup (FamRing E m)ˣ :=
    { carrier := {z | MvPowerSeries.constantCoeff (z : FamRing E m) = 1 ∧ Dv b z = 0}
      one_mem' := ⟨by simp, h0⟩
      mul_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [directionalDerivativeAtOrigin_mul, hx.2, hy.2]⟩
      inv_mem' := fun {x} hx => by
        have e1 := congrArg MvPowerSeries.constantCoeff x.mul_inv
        have e2 := congrArg (Dv b) x.mul_inv
        rw [map_mul, hx.1, one_mul, map_one] at e1
        rw [directionalDerivativeAtOrigin_mul, hx.1, hx.2, h0] at e2
        exact ⟨e1, by simpa using e2⟩ }
  exact S.zpow_mem (show u ∈ S from ⟨h1, h2⟩) n

theorem surj_of_ker [CharZero E] (J : (Option (Fin m × Fin m) → E) →ₗ[E] (Fin (m ^ 2) → E))
    (h : ∀ b, J b = 0 → b none = 0 ∧
      ∃ c : E, Matrix.of (fun i j => b (some (i, j))) = c • (1 : Matrix (Fin m) (Fin m) E)) :
    Function.Surjective J := by
  let b₀ : Option (Fin m × Fin m) → E := fun o => o.elim 0 fun p => (1 : Matrix _ _ E) p.1 p.2
  have h1 : LinearMap.ker J ≤ E ∙ b₀ := by
    intro b hb
    obtain ⟨h0, c, hc⟩ := h b hb
    refine Submodule.mem_span_singleton.mpr ⟨c, funext fun o => ?_⟩
    rcases o with _ | ⟨i, j⟩
    · simp [b₀, h0]
    · simpa [b₀] using (congrFun₂ hc i j).symm
  have h2 := (Submodule.finrank_mono h1).trans (finrank_span_le_card {b₀})
  have h3 := J.finrank_range_add_finrank_ker
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h4 := Submodule.finrank_le (LinearMap.range J)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton, ← pow_two] at h2 h3 h4 ⊢
  omega

theorem ker_le {W R : Type} [Group W] [CharZero E] [CommRing R] [IsNoetherianRing R] [Algebra E R]
    {q : ℕ} (deg : W →* Multiplicative ℤ) (φ τ : W) (ρ : W →* Matrix (Fin m) (Fin m) R)
    (x : R →ₐ[E] E) (ψ : R →ₐ[E] FamRing E m) (u : (FamRing E m)ˣ) (hq : 2 ≤ q) (hm : 0 < m)
    (hφ : (deg φ).toAdd = 1) (hst : IsSteinbergPair q ((ρ φ).map x) ((ρ τ).map x))
    (e : AdicCompletion (RingHom.ker x) R ≃ₐ[E] MvPowerSeries (Fin (m ^ 2)) E)
    (hu : (u : FamRing E m) = 1 + MvPowerSeries.X none)
    (hx : ∀ a, MvPowerSeries.constantCoeff (ψ a) = x a)
    (hfam : ∀ w, (ρ w).map ψ * genericMatrixNearOne E m = ((u ^ (deg w).toAdd : (FamRing E m)ˣ) : FamRing E m) •
      (genericMatrixNearOne E m * ((ρ w).map x).map MvPowerSeries.C))
    {P : Ideal R} [P.IsPrime] (hP : P ≤ RingHom.ker x) {r : R} (hr : ψ r = 0) : r ∈ P := by
  have := isAdicComplete_variablesIdeal_mvPowerSeries (σ := Option (Fin m × Fin m)) (E := E)
  obtain ⟨f, hf⟩ := exists_extend (RingHom.ker x) (VariablesIdeal₅ _ E) (ψ : R →+* FamRing E m) (by
    intro a ha
    rw [Ideal.mem_comap, ← Ultrapatching.ker_constantCoeff, RingHom.mem_ker]
    exact (hx a).trans ha)
  let ψ' : MvPowerSeries (Fin (m ^ 2)) E →+* FamRing E m := f.comp (e.symm : _ →+* _)
  have hψ : ∀ a, ψ' (e (algebraMap R _ a)) = ψ a := fun a => by simp [ψ', hf]
  have hC : ∀ a, ψ' (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => by
    have := hψ (algebraMap E R a)
    rwa [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, AlgHom.commutes] at this
  let J : (Option (Fin m × Fin m) → E) →ₗ[E] (Fin (m ^ 2) → E) :=
    { toFun := fun b i => Dv b (ψ' (MvPowerSeries.X i))
      map_add' := fun a b => by ext i; simp [Dv, add_mul, Finset.sum_add_distrib, -Fintype.sum_option]
      map_smul' := fun c b => by ext i; simp [Dv, Finset.mul_sum, mul_assoc, -Fintype.sum_option] }
  have hu1 : MvPowerSeries.constantCoeff (u : FamRing E m) = 1 := by simp [hu]
  have hJ : Function.Surjective J := surj_of_ker J fun b hb => by
    have hD : ∀ a, Dv b (ψ a) = 0 := fun a => by
      rw [← hψ]; exact directionalDeriv_map_eq_zero ψ' hC b (congrFun hb) _
    have huD : Dv b u = b none := by
      have : Dv b 1 = 0 := by simpa using directionalDeriv_C b 1
      simp [hu, this, directionalDeriv_X]
    have h1 := tangent_eq b ((ρ φ).map ψ) ((ρ φ).map x) u hu1 (fun i j => hx _) (fun i j => hD _)
      (by simpa only [hφ, zpow_one] using hfam φ)
    obtain ⟨Φ, hΦ⟩ := hst.1
    have hy : b none = 0 := by
      rw [huD, ← hΦ] at h1
      have h2 := congrArg (fun N => Matrix.trace (N * (Φ⁻¹ : (Matrix (Fin m) (Fin m) E)ˣ).1)) h1
      simp only [add_mul, Matrix.trace_add, smul_mul_assoc, Units.mul_inv, Matrix.trace_smul,
        Units.mul_inv_cancel_right] at h2
      rw [Matrix.trace_mul_comm, Units.inv_mul_cancel_left] at h2
      simpa [hm.ne'] using h2
    obtain ⟨h3, h4⟩ := flat_zpow b u hu1 (huD.trans hy) (deg τ).toAdd
    have h5 := tangent_eq b ((ρ τ).map ψ) ((ρ τ).map x) _ h3 (fun i j => hx _) (fun i j => hD _) (hfam τ)
    rw [h4, zero_smul, add_zero] at h5
    rw [huD, hy, zero_smul, add_zero] at h1
    exact ⟨hy, (stCoh E m q _ _ hq hst _ h5.symm).1 h1.symm⟩
  have hinj := inj_of_jacobian ψ' hC hJ
  refine mem_of_completion (RingHom.ker_ne_top x) hP (e.injective (hinj ?_))
  rw [hψ, hr, map_zero, map_zero]

theorem sum_ne_zero [CharZero E] {q : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (n : ℤ) :
    ∑ i : Fin m, (((q : E) ^ (i : ℕ))⁻¹) ^ n ≠ 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h : (0 : ℚ) < ∑ i : Fin m, (((q : ℚ) ^ (i : ℕ))⁻¹) ^ n :=
    Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  have h2 := (Rat.cast_ne_zero (α := E)).mpr h.ne'
  push_cast at h2
  exact h2

theorem stLocus : SteinbergLiftLocus := by
  intro W E R E' _ _ _ _ _ _ _ _ m q deg φ τ ρ x ψ u hq hφ hst ⟨ξ, hξ, hss⟩ ⟨e⟩ hu hx hfam P hP hPx
    x' hx'
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h; exact hst.2.2.1 (Subsingleton.elim _ _)
  have := hP.1.1
  have hker : ∀ a b, ψ a = ψ b → x' a = x' b := fun a b h => by
    have := hx' (ker_le deg φ τ ρ x ψ u hq hm hφ hst e hu hx hfam hPx (r := a - b)
      (by rw [map_sub, h, sub_self]))
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  have : IsDomain (FamRing E m) := NoZeroDivisors.to_isDomain _
  have : Infinite (FamRing E m) := Infinite.of_injective _ MvPowerSeries.C_injective
  let v : (FamRing E m)ˣ := u * Units.map (algebraMap E (FamRing E m) : E →* _) (Units.mk0 ξ hξ)
  let c : Fin m → E := fun i => ((q : E) ^ (i : ℕ))⁻¹
  have hchar : ∀ w, ((ρ w).map ψ).charpoly = ∏ i, (X - C (((v ^ (deg w).toAdd :
      (FamRing E m)ˣ) : FamRing E m) * algebraMap E _ (c i ^ (deg w).toAdd))) := by
    intro w
    obtain ⟨g, hg⟩ := isUnit_genericMatrixNearOne (E := E) (m := m)
    have h1 := hfam w
    rw [← hg, ← Units.eq_mul_inv_iff_mul_eq, smul_mul_assoc] at h1
    rw [h1, charpoly_scale _ _ (fun i => MvPowerSeries.C ((ξ * c i) ^ (deg w).toAdd))]
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      rw [mul_zpow, mul_zpow, Units.val_mul, ← map_zpow, map_mul, mul_assoc, Units.coe_map,
        Units.val_zpow_eq_zpow_val, Units.val_mk0]
      rfl
    · rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_map, hss w,
        Polynomial.map_prod]
      simp [c]
  have hA : ∀ w, ∃ r, ψ r = ((v ^ (deg w).toAdd : (FamRing E m)ˣ) : FamRing E m) := fun w => by
    refine ⟨algebraMap E R (∑ i, c i ^ (deg w).toAdd)⁻¹ * (ρ w).trace, ?_⟩
    rw [map_mul, AlgHom.commutes, AddMonoidHom.map_trace ψ, trace_of_charpoly hm _ _ (hchar w),
      ← Finset.mul_sum, ← map_sum, mul_left_comm, ← map_mul,
      inv_mul_cancel₀ (sum_ne_zero hq hm _), map_one, mul_one]
  obtain ⟨A, hA1⟩ := hA φ
  obtain ⟨A', hA2⟩ := hA φ⁻¹
  rw [hφ, zpow_one] at hA1
  rw [map_inv, toAdd_inv, hφ, zpow_neg_one] at hA2
  have haa : x' A * x' A' = 1 := by
    rw [← map_mul, ← map_one x']
    exact hker _ _ (by rw [map_mul, hA1, hA2, map_one, Units.mul_inv])
  have ha : x' A ≠ 0 := left_ne_zero_of_mul_eq_one haa
  have hpow : ∀ n : ℤ, ∃ r, ψ r = ((v ^ n : (FamRing E m)ˣ) : FamRing E m) ∧ x' r = x' A ^ n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨A ^ k, by simp [hA1], by simp⟩
    · exact ⟨A' ^ k, by simp [hA2], by simp [eq_inv_of_mul_eq_one_right haa]⟩
  refine ⟨x' A, ha, fun w => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := hpow (deg w).toAdd
  have h1 : (ρ w).charpoly.map (ψ : R →+* FamRing E m) =
      (∏ i, (X - C (r * algebraMap E R (c i ^ (deg w).toAdd)))).map (ψ : R →+* FamRing E m) := by
    rw [← Matrix.charpoly_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, map_mul ψ, hr1, AlgHom.commutes]
    exact hchar w
  have h2 : (ρ w).charpoly.map (x' : R →+* E') =
      (∏ i, (X - C (r * algebraMap E R (c i ^ (deg w).toAdd)))).map (x' : R →+* E') := by
    ext k
    have := congrArg (coeff · k) h1
    simp only [coeff_map] at this ⊢
    exact hker _ _ this
  rw [← Matrix.charpoly_map, Polynomial.map_prod] at h2
  simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, map_mul x', hr2,
    AlgHom.commutes] at h2
  rw [h2]
  simp [c, mul_zpow]

end ResidualImage
end
section

namespace ResidualImage
open Polynomial

theorem steinberg_liftingRing_properties : HomTateTwistVanishing ∧ KisinRingSmoothPointComparison ∧ SteinbergAdjointCohomology ∧ SteinbergLiftLocus ∧ PureWeilDeligneRegularMonodromy ∧ SteinbergInertiaUnipotent ∧ SteinbergRestrictionIrreducible ∧ SteinbergLiftOfTrivial :=
  ⟨homTateTwistVanishing_holds, kisinRingSmoothPointComparison_holds, stCoh, stLocus, stPure, stInertia, stIrred, stLift⟩

theorem steinbergPair_ex (E : Type) [Field E] [CharZero E] (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    IsSteinbergPair q (Matrix.diagonal fun i : Fin m => ((q : E) ^ (i : ℕ))⁻¹)
      (IsNilpotent.exp ((1 : E) • regularNilpotent E m)) := by
  have hq0 : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnil : ∀ t : E, IsNilpotent (t • regularNilpotent E m) := fun t => IsNilpotent.smul ⟨m, regularNilpotent_pow_eq_zero⟩ t
  have hp : ∀ n : ℕ, IsNilpotent.exp ((1 : E) • regularNilpotent E m) ^ n =
      IsNilpotent.exp ((n : E) • regularNilpotent E m) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← IsNilpotent.exp_add_of_commute
        (((Commute.refl _).smul_left _).smul_right _) (hnil _) (hnil _), ← add_smul, Nat.cast_succ]
  set A := IsNilpotent.exp ((1 : E) • regularNilpotent E m) - 1 with hA
  have hA1 : ∀ i j : Fin m, (j : ℕ) < i + 1 → A i j = 0 := fun i j h => by
    rw [hA, Matrix.sub_apply, exp_smul_regularNilpotent_apply]
    rcases (show j ≤ i from Nat.lt_succ_iff.mp h).eq_or_lt with rfl | h'
    · simp
    · rw [if_neg h'.not_ge, Matrix.one_apply_ne h'.ne', sub_zero]
  have hA2 : ∀ i j : Fin m, (j : ℕ) = i + 1 → A i j = 1 := fun i j h => by
    have : i < j := by rw [Fin.lt_def]; omega
    rw [hA, Matrix.sub_apply, exp_smul_regularNilpotent_apply, if_pos this.le, Matrix.one_apply_ne this.ne, h]; simp
  have hk : ∀ k, ∀ i j : Fin m, ((j : ℕ) < i + k → (A ^ k) i j = 0) ∧
      ((j : ℕ) = i + k → (A ^ k) i j = 1) := by
    intro k
    induction k with
    | zero =>
      exact fun i j => ⟨fun h => by rw [pow_zero, Matrix.one_apply_ne (by intro e; subst e; omega)],
        fun h => by rw [pow_zero, show j = i from Fin.ext h, Matrix.one_apply_eq]⟩
    | succ k ih =>
      intro i j
      have hz : ∀ b : Fin m, (j : ℕ) ≤ i + (k + 1) → ((b : ℕ) = i + k → (j : ℕ) < i + (k + 1)) →
          (A ^ k) i b * A b j = 0 := fun b h1 h2 => by
        by_cases h3 : (b : ℕ) < i + k
        · rw [(ih i b).1 h3, zero_mul]
        · rw [hA1 b j (by omega), mul_zero]
      rw [pow_succ, Matrix.mul_apply]
      refine ⟨fun h => Finset.sum_eq_zero fun b _ => hz b h.le fun _ => h, fun h => ?_⟩
      rw [Finset.sum_eq_single (⟨i + k, by have := j.2; omega⟩ : Fin m)]
      · rw [(ih _ _).2 rfl, hA2 _ _ h, one_mul]
      · exact fun b _ hb => hz b h.le fun h' => absurd (Fin.ext h') hb
      · simp
  refine ⟨?_, ?_, fun h0 => ?_, ?_⟩
  · rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => (inv_ne_zero (pow_ne_zero _ hq0)).isUnit
  · ext i j; exact (hk m i j).1 (by have := j.2; omega)
  · have := (hk (m - 1) ⟨0, hm⟩ ⟨m - 1, by omega⟩).2 (by simp)
    rw [h0] at this; simp at this
  · rw [hp]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, exp_smul_regularNilpotent_apply]
    split_ifs with h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from h)
      rw [hk, Nat.add_sub_cancel_left, pow_add, one_pow]; field_simp
    · simp

theorem locus_hyps_ex (E : Type) [Field E] [CharZero E] (q : ℕ) :
    ∃ (ρ : Multiplicative ℤ →* Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin (1 ^ 2)) E))
      (x : MvPowerSeries (Fin (1 ^ 2)) E →ₐ[E] E)
      (ψ : MvPowerSeries (Fin (1 ^ 2)) E →ₐ[E] FamRing E 1) (u : (FamRing E 1)ˣ),
      IsSteinbergPair q ((ρ (Multiplicative.ofAdd 1)).map x) ((ρ 1).map x) ∧
      HasSteinbergSemisimplification q (MonoidHom.id _) (fun w => (ρ w).map x) ∧
      Nonempty (AdicCompletion (RingHom.ker x) (MvPowerSeries (Fin (1 ^ 2)) E) ≃ₐ[E]
        MvPowerSeries (Fin (1 ^ 2)) E) ∧
      (u : FamRing E 1) = 1 + MvPowerSeries.X none ∧
      (∀ a, MvPowerSeries.constantCoeff (ψ a) = x a) ∧
      ∀ w, (ρ w).map ψ * genericMatrixNearOne E 1 = ((u ^ w.toAdd : (FamRing E 1)ˣ) : FamRing E 1) •
        (genericMatrixNearOne E 1 * ((ρ w).map x).map MvPowerSeries.C) := by
  let R := MvPowerSeries (Fin (1 ^ 2)) E
  obtain ⟨v, hv⟩ : IsUnit (1 + MvPowerSeries.X ⟨0, by simp⟩ : R) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  let x : R →ₐ[E] E := { MvPowerSeries.constantCoeff with commutes' := fun a => by simp [R, MvPowerSeries.algebraMap_apply] }
  have := isAdicComplete_variablesIdeal_mvPowerSeries (σ := Option (Fin 1 × Fin 1)) (E := E)
  obtain ⟨f, hfC, hfX⟩ := Ultrapatching.exists_lift (σ := Fin (1 ^ 2)) (Ultrapatching.VariablesIdeal₅ (Option (Fin 1 × Fin 1)) E)
    (MvPowerSeries.C : E →+* _) (fun _ => MvPowerSeries.X none)
    (fun _ => Ideal.subset_span ⟨none, rfl⟩)
  let ψ : R →ₐ[E] FamRing E 1 := { f with commutes' := hfC }
  let ρ : Multiplicative ℤ →* Matrix (Fin 1) (Fin 1) R :=
    ((Matrix.scalar (Fin 1) : R →+* _).toMonoidHom.comp (Units.coeHom R)).comp (zpowersHom Rˣ v)
  have hρ : ∀ w, ρ w = Matrix.scalar (Fin 1) ((v ^ w.toAdd : Rˣ) : R) := fun w => rfl
  have hxv : ∀ n : ℤ, x ((v ^ n : Rˣ) : R) = 1 := fun n => by
    have h1 : Units.map (x : R →* E) v = 1 := Units.ext (by
      simp [hv, x]; exact MvPowerSeries.constantCoeff_X _)
    have := congrArg (fun z : Eˣ => ((z ^ n : Eˣ) : E)) h1
    simp only [← map_zpow, one_zpow] at this
    exact this
  have hρx : ∀ w, (ρ w).map x = 1 := fun w => by
    ext i j; rw [Subsingleton.elim j i, hρ]; simp [hxv]
  have hc : IsAdicComplete (RingHom.ker x) R := by
    have := isAdicComplete_variablesIdeal_mvPowerSeries (σ := Fin (1 ^ 2)) (E := E)
    rwa [← Ultrapatching.ker_constantCoeff] at this
  refine ⟨ρ, x, ψ, Units.map (ψ : R →* _) v, ?_, ⟨1, one_ne_zero, fun w => ?_⟩,
    ⟨((AdicCompletion.ofAlgEquiv (RingHom.ker x)).symm.restrictScalars E)⟩, ?_, fun a => ?_,
    fun w => ?_⟩
  · simp [IsSteinbergPair, hρx]
  · simp [hρx, Matrix.charpoly_one]
  · change f v = _
    rw [hv, map_add, map_one, hfX]
  · have : IsHausdorff (⊥ : Ideal E) E := inferInstance
    exact congrArg (· a) (Ultrapatching.ringHom_ext_of_hausdorff (⊥ : Ideal E)
      (f := MvPowerSeries.constantCoeff.comp f) (g := MvPowerSeries.constantCoeff)
      (fun a => by simp [hfC]) (fun i => by simp [hfX]) (fun i => by simp [hfX]))
  · rw [hρx, hρ, ← map_zpow]
    ext1 i j
    rw [Subsingleton.elim j 0, Subsingleton.elim i 0]
    simp [Matrix.mul_apply, -map_zpow]

end ResidualImage

end
