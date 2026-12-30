import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.LinearAlgebra.SmallEntries.Span
import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.Field.Transcendence.Derivation

open Matrix

open MeasureTheory in
theorem Real.exists_forall_abs_mul_sub_round_le {ι : Type*} [Fintype ι] (ξ : ι → ℝ) {N : ℕ}
    (hN : 0 < N) :
    ∃ q ∈ Set.Icc 1 (N ^ Fintype.card ι), ∀ i, |q * ξ i - round (q * ξ i)| ≤ 1 / N := by
  obtain ⟨q, mem, le⟩ := NormedAddCommGroup.exists_norm_nsmul_le (μ := volume)
    (fun i ↦ (ξ i : UnitAddCircle)) (pow_pos hN (Fintype.card ι)) (1 / N) <| by
      rw [closedBall_pi _ (by positivity), volume_pi_pi, volume_pi, Measure.pi_univ]
      simp [AddCircle.volume_closedBall, mul_div_cancel₀, N.cast_inv_le_one, hN, hN.ne', add_mul,
        ENNReal.ofReal_inv_of_pos, ← mul_pow, ENNReal.mul_inv_cancel]
  refine ⟨q, mem, fun i ↦ ?_⟩
  simpa [← UnitAddCircle.norm_eq, ← nsmul_eq_mul] using (norm_le_pi_norm _ i).trans le

theorem Finset.freiman_rectification {V : Type*} [AddCommGroup V] [Module ℚ V] (R : Finset V) :
    ∃ k : V → ℤ, (∀ a ∈ R, |k a| ≤ 8 ^ R.card) ∧ Set.InjOn k R ∧
      ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b := by
  obtain ⟨f, f_injOn, integer⟩ := R.finite_toSet.exists_dual_injOn_intCast
  choose! k k_eq using integer
  have injOn : Set.InjOn k R :=
    fun a ha b hb eq ↦ f_injOn ha hb (by rw [← k_eq a ha, eq, k_eq b hb])
  have additive : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b :=
    fun a ha b hb mem ↦ Int.cast_injective (α := ℚ) (by simp [k_eq, ha, hb, mem])
  obtain ⟨L, le⟩ : ∃ L : ℕ, ∀ a ∈ R, |k a| ≤ L :=
    ⟨_, fun a ha ↦ (k a).natCast_natAbs ▸ Int.ofNat_le.2 (le_sup (f := fun a ↦ (k a).natAbs) ha)⟩
  clear k_eq
  induction L using Nat.strong_induction_on generalizing k with | _ L lower =>
  obtain small | large := le_or_gt L (8 ^ R.card)
  · exact ⟨k, fun a ha ↦ (le a ha).trans (mod_cast small), injOn, additive⟩
  have L_pos : 0 < L := large.bot_lt
  obtain ⟨p, prime, lt, p_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * L) (by omega)
  obtain ⟨q, ⟨q_pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (fun a : R ↦ k a / p) (N := 8) (by simp)
  obtain ⟨r, congruent, r_le⟩ : ∃ r : V → ℤ, (∀ a, r a ≡ q * k a [ZMOD p]) ∧
      ∀ a ∈ R, 8 * |r a| ≤ p := by
    refine ⟨fun a ↦ q * k a - p * round (q * (k a / p : ℝ)), by simp, fun a ha ↦ ?_⟩
    have pos : (0 : ℝ) < p := mod_cast prime.pos
    rify
    calc _ = 8 * |p * (q * (k a / p) - round (q * (k a / p : ℝ)) : ℝ)| := by
          rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ pos.ne']
      _ ≤ p := by grw [abs_mul, close ⟨a, ha⟩, abs_of_pos pos, mul_one_div, Nat.cast_ofNat, mul_div_cancel₀ _ (by simp)]
  refine lower (L / 2) (by omega) r (fun a ha b hb eq ↦ injOn ha hb ?_) (fun a ha b hb mem ↦ ?_)
    fun a ha ↦ by grind [r_le a ha]
  ·
    have dvd : (p : ℤ) ∣ q * (k a - k b) :=
      mul_sub (q : ℤ) .. ▸ ((congruent b).symm.trans (eq ▸ congruent a)).dvd
    have not_dvd : ¬ (p : ℤ) ∣ q :=
      mod_cast Nat.not_dvd_of_pos_of_lt q_pos (by grind [Fintype.card_coe])
    have sub_lt : |k a - k b| < p := by linarith [abs_sub (k a) (k b), le a ha, le b hb]
    exact sub_eq_zero.1 <| Int.eq_zero_of_abs_lt_dvd
      (((Nat.prime_iff_prime_int.1 prime).dvd_or_dvd dvd).resolve_left not_dvd) sub_lt
  ·
    have sum : r a + r b ≡ r (a + b) [ZMOD p] := by
      grw [congruent, congruent, congruent, additive a ha b hb mem, mul_add]
    have sub_lt : |r (a + b) - (r a + r b)| < p := by
      linarith [abs_sub (r (a + b)) (r a + r b), abs_add_le (r a) (r b), r_le a ha,
        r_le b hb, r_le _ mem]
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd sum.dvd sub_lt)

variable {κ K : Type} [Fintype κ] [RCLike K] {U : Submodule ℚ (κ → ℚ)} {x : κ → K}
  {σ : GrowthScale} {s : ℕ}

theorem AddSubgroup.sum_smul_eq_zero_of_small_relations {X : Type} [AddCommGroup X]
    [IsAddTorsionFree X] (Λ : AddSubgroup (κ → ℤ)) {w : κ → X} (card_le : Fintype.card κ ≤ σ.dim s)
    (isolated : ∀ (c d : κ → ℤ) (N : ℕ), 0 < N → N • c - d ∈ Λ → (∀ i, σ s * (d i).natAbs ≤ N) →
      ∃ e ∈ Set.Icc 1 (σ s), e • c ∈ Λ)
    (zero : ∀ c ∈ Λ, (∀ i, (c i).natAbs ≤ σ (s + 4)) → ∑ i, c i • w i = 0)
    {a : κ → ℤ} (ha : a ∈ Λ) : ∑ i, a i • w i = 0 := by
  let f := Fintype.linearCombination ℤ w
  obtain ⟨N, le⟩ := Finite.exists_le fun i ↦ (a i).natAbs
  induction N using Nat.strong_induction_on generalizing a with | _ N lower =>
  obtain rfl | pos := N.eq_zero_or_pos
  · exact zero a ha fun i ↦ (le i).trans (Nat.zero_le _)
  obtain ⟨q, ⟨q_pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (fun i ↦ a i / N) (Nat.mul_pos two_pos (σ.one_le s))
  let c (i) := round (q * (a i / N : ℝ))
  let d := N • c - q • a
  have d_le (i) : 2 * σ s * (d i).natAbs ≤ N := by
    have eq : (d i : ℝ) = N * (c i - q * (a i / N)) := by simp [d, field]
    rify
    grw [eq, abs_mul, abs_sub_comm, close i]
    simp [field, div_self_le_one]
  have c_le (i) : (c i).natAbs ≤ q + 1 := Nat.le_of_mul_le_mul_left (hc := pos) <|
    calc N * (c i).natAbs ≤ (d i).natAbs + q * (a i).natAbs := by
          simpa [d, Int.natAbs_mul] using Int.natAbs_add_le (d i) (q * a i)
      _ ≤ N * (q + 1) := by nlinarith only [d_le i, Nat.mul_le_mul_left q (le i), σ.one_le s]
  obtain ⟨e, ⟨e_pos, e_le⟩, mem⟩ :=
    isolated c d N pos (by simpa [d] using nsmul_mem ha q) fun i ↦ by grind [d_le i]
  have small : f (e • c) = 0 := zero _ mem fun i ↦ by
    grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, c_le, q_le]
    small
  have d_eq : e • d = N • e • c - (e * q) • a := by module
  have shorter : f (e • d) = 0 :=
    lower (N / 2) (by omega) (d_eq ▸ sub_mem (nsmul_mem mem N) (nsmul_mem ha _)) fun i ↦ by
      grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, e_le]
      grind [d_le i]
  rwa [d_eq, map_sub, map_nsmul, small, smul_zero, zero_sub, neg_eq_zero, map_nsmul,
    nsmul_eq_zero_iff_right (by positivity)] at shorter

namespace Submodule

theorem exists_small_smul_sub_mem_ker_of_integral (card_le : Fintype.card κ ≤ σ.dim s)
    {S : Set (κ → ℤ)} (small : ∀ a ∈ S, ∀ i, (a i).natAbs ≤ σ s)
    (integral : ∀ a ∈ S, ∃ l : ℤ, l = (↑) ∘ a ⬝ᵥ x) : ∃ U : Submodule ℚ (κ → ℚ),
      U.IsSpannedBelow (σ (s + 8)) ∧ (∀ v, v ∈ U.piBaseChange K ↔ ∀ a ∈ S, (↑) ∘ a ⬝ᵥ v = 0) ∧
        ∃ t ∈ Set.Icc 1 (σ (s + 8)), ∃ b : κ → ℤ, (t : K) • x - (↑) ∘ b ∈ U.piBaseChange K := by
  let A : Matrix S κ ℤ := of (·.1)
  let U := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have U_small : U.IsSpannedBelow (σ (s + 3)) := le_span_of_mem_iff_mulVec_eq_zero (A := A)
    card_le (fun a i ↦ Int.natAbs_le_iff_abs_cast_le.1 (small a a.2 i)) fun _ ↦ .rfl
  have mem_iff (v) : v ∈ U.piBaseChange K ↔ ∀ a ∈ S, (↑) ∘ a ⬝ᵥ v = 0 := by
    simp [U, A, piBaseChange_ker, Function.comp_def, funext_iff, mulVec]
  obtain ⟨q, ⟨pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (fun i ↦ RCLike.re (x i)) (σ.one_le (s + 2))
  let b (i) : ℤ := round (q * RCLike.re (x i))
  refine ⟨U, U_small.mono (by small), mem_iff, q, ⟨pos, q_le.trans (by small)⟩, b,
    (mem_iff _).2 fun a ha ↦ ?_⟩
  obtain ⟨l, l_eq⟩ := integral a ha
  obtain ⟨n, value⟩ : ∃ n : ℤ, (↑) ∘ a ⬝ᵥ ((q : K) • x - (↑) ∘ b : κ → K) = n :=
    ⟨q * l - a ⬝ᵥ b, by simp [l_eq, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]⟩
  have tiny := calc |(n : ℝ)|
    _ = |(↑) ∘ a ⬝ᵥ fun i ↦ q * RCLike.re (x i) - b i| := by
      simpa [dotProduct] using congr(|RCLike.re $value|).symm
    _ ≤ Fintype.card κ * (σ s * (1 / σ (s + 2))) :=
      abs_dotProduct_le_card_mul (fun i ↦ Int.natAbs_le_iff_abs_cast_le.1 (small a ha i)) close
    _ < 1 := by
      rw [← mul_assoc, mul_one_div, div_lt_one (σ.cast_pos _)]
      exact mod_cast by small
  rw [value, Int.cast_eq_zero]
  exact Int.abs_lt_one_iff.1 (mod_cast tiny)

theorem IsSpannedBelow.exists_ker_eq (hU : U.IsSpannedBelow (σ s))
    (card_le : Fintype.card κ ≤ σ.dim s) : ∃ A : Matrix κ κ ℤ, (∀ i j, (|A i j| : ℝ) ≤ σ (s + 3)) ∧
      LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin = U := by
  obtain ⟨A, small, span_eq⟩ :=
    (hU.dotOrthogonal card_le).exists_square_matrix_span_rows_eq (by positivity)
  refine ⟨A, small, ext fun v ↦ ?_⟩
  rw [← U.dotOrthogonal_dotOrthogonal_of_field, ← span_eq, LinearMap.mem_ker, funext_iff]
  exact Iff.symm (mem_orthogonalBilin_span.trans Set.forall_mem_range)

theorem IsSpannedBelow.exists_abs_add_le (hU : U.IsSpannedBelow (σ s))
    (card_le : Fintype.card κ ≤ σ.dim s)
    {x : κ → ℝ} (mem : x ∈ U.realSpan) : ∃ b : κ →
      ℤ, (↑) ∘ b ∈ U ∧ ∀ j, |b j + x j| ≤ σ (s + 2) := by
  obtain ⟨r, r_le, B, small, rfl, -⟩ := hU.exists_matrix_range_mulVecLin_eq
  obtain ⟨t, rfl⟩ := (realSpan_range_intCast B).le mem
  refine ⟨B *ᵥ fun k ↦ -⌊t k⌋, ⟨_, (B.intCast_comp_mulVec _).symm⟩, fun j ↦ ?_⟩
  calc _ = |∑ k, B j k * Int.fract (t k)| := by
        simp [mulVec, dotProduct, ← Int.self_sub_floor, mul_sub, neg_add_eq_sub]
    _ ≤ σ (s + 2) := by
      have fract_le (k) : |Int.fract (t k)| ≤ σ s := by
        grw [Int.abs_fract, Int.fract_lt_one, ← σ.one_le_cast]
      small

end Submodule

