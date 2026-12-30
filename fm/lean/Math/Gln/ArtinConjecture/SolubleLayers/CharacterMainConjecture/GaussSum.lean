import Mathlib

namespace ArtinSoluble.C.GaussSum
open Finset Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem norm_aeval_le {x : K} (hx : ‖x‖ = 1) (P : ℤ[X]) : ‖aeval x P‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  simpa [hx] using IsUltrametricDist.norm_intCast_le_one K (P.coeff i)

theorem norm_sub_one_lt (hK : ‖(p : K)‖ < 1) {ζ : K} {n : ℕ} (h : ζ ^ p ^ n = 1) : ‖ζ - 1‖ < 1 := by
  have hn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have h1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (X - 1 : ℤ[X]) 1 n
  have e : (ζ - 1) ^ p ^ n = p * aeval ζ ((1 - X) * r) := by
    have := congrArg (aeval ζ) hr
    simp [h] at this ⊢
    linear_combination -this
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hn, ← norm_pow, e, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hK (norm_aeval_le h1 _)

theorem norm_aeval_inv_le (hK : ‖(p : K)‖ < 1) {ζ : K} {n : ℕ} (h : ζ ^ p ^ n = 1) (P : ℤ[X]) :
    ‖aeval ζ⁻¹ P‖ ≤ ‖aeval ζ P‖ := by
  have hn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have h1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h1
  have h1' : ‖ζ⁻¹‖ = 1 := by simp [h1]
  have hlt := norm_sub_one_lt hK h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h)
  have hζ : IsPrimitiveRoot ζ (p ^ m) := hm ▸ IsPrimitiveRoot.orderOf ζ
  rcases m with _ | m
  · obtain rfl : ζ = 1 := by simpa using hζ
    simp
  have root : ∀ x : K, IsPrimitiveRoot x (p ^ (m + 1)) → aeval x (cyclotomic (p ^ (m + 1)) ℤ) = 0 := by
    intro x hx
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact hx.isRoot_cyclotomic (pow_pos hp.out.pos _)
  have e : ‖ζ⁻¹ - 1‖ = ‖ζ - 1‖ := by
    rw [show ζ⁻¹ - 1 = -ζ⁻¹ * (ζ - 1) by field_simp; ring]; simp [h1]
  have key : ∀ (a : ℕ) (P : ℤ[X]), ‖aeval ζ⁻¹ P‖ ≤ max ‖aeval ζ P‖ (‖ζ - 1‖ ^ a) := by
    intro a
    induction a with
    | zero => exact fun P => le_max_of_le_right (by simpa using norm_aeval_le h1' P)
    | succ a ih =>
      intro P
      by_cases hd : (p : ℤ) ∣ P.eval 1
      · obtain ⟨c, hc⟩ := hd
        obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot (a := 1) (p := P - Polynomial.C c * cyclotomic (p ^ (m + 1)) ℤ)).2
          (by simp [hc, mul_comm])
        have q : ∀ x : K, IsPrimitiveRoot x (p ^ (m + 1)) → aeval x P = (x - 1) * aeval x Q :=
          fun x hx => by simpa [root x hx] using congrArg (aeval x) hQ
        rw [q _ hζ, q _ hζ.inv, norm_mul, norm_mul, e, pow_succ', ← mul_max_of_nonneg _ _ (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ih Q) (norm_nonneg _)
      · refine le_max_of_le_left ((norm_aeval_le h1' P).trans ?_)
        by_contra! hP
        obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hd
        obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot (a := 1) (p := 1 - (p : ℤ[X]) * Polynomial.C u - P * Polynomial.C v)).2
          (by simp; linarith)
        have s : ∀ (y : K) (R : ℤ[X]), ‖y‖ < 1 → ‖y * aeval ζ R‖ < 1 := fun y R hy => by
          rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hy (norm_aeval_le h1 _)
        have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (s _ Q hlt)
          ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (s _ (Polynomial.C u) hK) (s _ (Polynomial.C v) hP))))
        refine this.ne (Eq.trans (congrArg norm ?_) (norm_one (α := K)))
        have := congrArg (aeval ζ) hQ
        simp at this ⊢
        linear_combination -this
  by_contra! hP
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt hP) hlt
  exact (key a P).not_gt (max_lt hP ha)

theorem norm_sum_inv (hK : ‖(p : K)‖ < 1) {ι : Type} [Fintype ι] (f : ι → K) {n : ℕ}
    (h : ∀ i, f i ^ p ^ n = 1) : ‖∑ i, (f i)⁻¹‖ = ‖∑ i, f i‖ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have le : ∀ f : ι → K, (∀ i, f i ^ p ^ n = 1) → ‖∑ i, (f i)⁻¹‖ ≤ ‖∑ i, f i‖ := by
    intro f h
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (p ^ n) K)
    have : ∀ i, ∃ a : ℕ, ((ζ : Kˣ) : K) ^ a = f i := fun i => by
      obtain ⟨a, ha⟩ := hζ (rootsOfUnity.mkOfPowEq _ (h i))
      exact ⟨a, by simpa using congrArg (fun x : rootsOfUnity (p ^ n) K => ((x : Kˣ) : K)) ha⟩
    choose a ha using this
    simpa [ha] using norm_aeval_inv_le hK ((mem_rootsOfUnity' _ _).1 ζ.2) (∑ i, X ^ a i)
  exact (le f h).antisymm (by simpa using le (fun i => (f i)⁻¹) (by simpa using h))

section Phase
variable {R : Type} [CommRing R] [Fintype R]
open Classical

omit [IsUltrametricDist K] in
theorem sum_ideal (ψ : AddChar R K) (I : Ideal R) (x : R) :
    ∑ z : I, ψ (x * z) = if ∀ z ∈ I, ψ (x * z) = 1 then (Nat.card I : K) else 0 := by
  let φ : AddChar I K := (ψ.mulShift x).compAddMonoidHom I.subtype.toAddMonoidHom
  split_ifs with h
  · simp [fun z : I => h z z.2]
  · exact AddChar.sum_eq_zero_of_ne_one (ψ := φ) fun e => h fun z hz => DFunLike.congr_fun e ⟨z, hz⟩

structure Phase (χ : MulChar R K) (ψ : AddChar R K) (I J : Ideal R) : Prop where
  le : I ≤ J
  unit : ∀ z ∈ J, IsUnit (1 + z)
  perpI : ∀ x, (∀ z ∈ I, ψ (x * z) = 1) ↔ x ∈ J
  perpJ : ∀ x, (∀ z ∈ J, ψ (x * z) = 1) ↔ x ∈ I
  lin : ∀ z ∈ I, χ (1 + z) = ψ (-z)

variable {χ : MulChar R K} {ψ : AddChar R K} {I J : Ideal R} [CharZero K]

omit [IsUltrametricDist K] in
theorem Phase.sum_eq (h : Phase χ ψ I J) (α : R → K) (hα : ∀ x, ∀ z ∈ I, α (x * (1 + z)) = α x) (a : R) :
    ∑ x, α x * χ x * ψ (a * x) = ∑ x, if a * x - 1 ∈ J then α x * χ x * ψ (a * x) else 0 := by
  have hI : (Nat.card I : K) ≠ 0 := by simp
  apply mul_right_cancel₀ hI
  have e : ∀ z : I, ∑ x, α x * χ x * ψ (a * x) * ψ ((a * x - 1) * z) = ∑ x, α x * χ x * ψ (a * x) := by
    intro z
    refine Fintype.sum_equiv (h.unit z (h.le z.2)).unit.mulRight _ _ fun x => ?_
    simp only [Units.mulRight_apply, IsUnit.unit_spec, hα x z z.2, map_mul, h.lin z z.2]
    rw [show (a * x - 1) * z = -z + a * x * z by ring, show a * (x * (1 + z)) = a * x + a * x * z by ring,
      ψ.map_add_eq_mul, ψ.map_add_eq_mul]
    ring
  trans ∑ z : I, ∑ x, α x * χ x * ψ (a * x) * ψ ((a * x - 1) * z)
  · simp only [e]; simp [mul_comm]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_ideal]
  simp only [h.perpI]
  split_ifs <;> simp

theorem Phase.norm_coset (h : Phase χ ψ I J) (hK : ‖(p : K)‖ < 1) {n : ℕ} (hJ : Nat.card J = p ^ n) :
    ‖∑ z : J, χ (1 + z) * ψ z‖ ^ 2 = ‖(Nat.card I * Nat.card J : K)‖ := by
  have ne : ∀ z : J, χ (1 + z) ≠ 0 := fun z => ((h.unit z z.2).map χ).ne_zero
  have bij : ∀ w : J, Function.Bijective fun z : J => w + (1 + (w : R)) • z := fun w =>
    Finite.injective_iff_bijective.1 fun a b e => (h.unit w w.2).smul_left_cancel.1 (add_left_cancel e)
  have mul : ∀ w z : J, χ (1 + ((w + (1 + (w : R)) • z : J) : R)) = χ (1 + w) * χ (1 + z) := fun w z => by
    rw [← map_mul]; congr 1; simp; ring
  have ord : ∀ z : J, (χ (1 + z) * ψ z) ^ p ^ n = 1 := by
    intro w
    have := (bij w).prod_comp fun z : J => χ (1 + z)
    simp only [mul, prod_mul_distrib, prod_const, card_univ, ← Nat.card_eq_fintype_card] at this
    rw [mul_eq_right₀ (prod_ne_zero_iff.2 fun z _ => ne z)] at this
    have z : Nat.card J • (w : R) = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := w))
    rw [← hJ, mul_pow, this, ← ψ.map_nsmul_eq_pow, z]; simp
  rw [sq]; nth_rw 1 [← norm_sum_inv hK _ ord]
  rw [← norm_mul]; congr 1
  trans ∑ w : J, ∑ z : J, χ (1 + z) * ψ z * ψ (z * w)
  · rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum, ← (bij w).sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [mul, show ((w + (1 + (w : R)) • z : J) : R) = w + z + z * w by simp; ring, ψ.map_add_eq_mul,
      ψ.map_add_eq_mul]
    have := ne w
    have := (ψ.val_isUnit w).ne_zero
    field_simp
  rw [sum_comm]
  trans ∑ z : J, if (z : R) ∈ I then (Nat.card J : K) else 0
  · refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, sum_ideal]
    simp only [h.perpJ]
    split_ifs with hz
    · rw [h.lin _ hz, ← ψ.map_add_eq_mul]; simp
    · simp
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun hx => h.le hx)

omit [IsUltrametricDist K] in
theorem Phase.sum_of_not_isUnit (h : Phase χ ψ I J) (α : R → K) (hα : ∀ x, ∀ z ∈ I, α (x * (1 + z)) = α x)
    {a : R} (ha : ¬IsUnit a) : ∑ x, α x * χ x * ψ (a * x) = 0 := by
  rw [h.sum_eq α hα]
  exact sum_eq_zero fun x _ => if_neg fun hx => ha (isUnit_of_mul_isUnit_left (y := x) (by
    simpa only [add_sub_cancel] using h.unit _ hx))

theorem Phase.norm_sum (h : Phase χ ψ I J) (hK : ‖(p : K)‖ < 1) {n : ℕ} (hJ : Nat.card J = p ^ n)
    (α : R → K) (hα : ∀ x, ∀ z ∈ J, α (x * (1 + z)) = α x) (a : Rˣ) :
    ‖∑ x, α x * χ x * ψ (a * x)‖ = ‖α ↑a⁻¹‖ * √‖(Nat.card I * Nat.card J : K)‖ := by
  rw [h.sum_eq α fun x z hz => hα x z (h.le hz), ← h.norm_coset hK hJ, Real.sqrt_sq (norm_nonneg _), ← sum_filter]
  have e : ∑ z : J, α ↑a⁻¹ * χ ↑a⁻¹ * ψ 1 * (χ (1 + z) * ψ z) =
      ∑ x with (a : R) * x - 1 ∈ J, α x * χ x * ψ (a * x) := by
    refine sum_bij (fun z _ => ↑a⁻¹ * (1 + (z : R))) (by simp) (by simp) (fun x hx =>
      ⟨⟨a * x - 1, by simpa using hx⟩, by simp⟩) fun z _ => ?_
    rw [hα _ _ z.2, map_mul, Units.mul_inv_cancel_left, ψ.map_add_eq_mul]; ring
  have n1 : ‖χ ↑a⁻¹‖ = 1 := ((χ.toMonoidHom.comp (Units.coeHom R)).isOfFinOrder
    (isOfFinOrder_of_finite a⁻¹)).norm_eq_one
  rw [← e, ← mul_sum, norm_mul, norm_mul, norm_mul, n1, AddChar.norm_apply]; ring

theorem Phase.norm_sum_le (h : Phase χ ψ I J) (hK : ‖(p : K)‖ < 1) {n : ℕ} (hJ : Nat.card J = p ^ n)
    (α : R → K) (hα : ∀ x, ∀ z ∈ J, α (x * (1 + z)) = α x) {M : ℝ} (hM : ∀ x, ‖α x‖ ≤ M) (a : R) :
    ‖∑ x, α x * χ x * ψ (a * x)‖ ≤ M * √‖(Nat.card I * Nat.card J : K)‖ := by
  by_cases ha : IsUnit a
  · obtain ⟨a, rfl⟩ := ha
    rw [h.norm_sum hK hJ α hα]; gcongr; exact hM _
  · rw [h.sum_of_not_isUnit α (fun x z hz => hα x z (h.le hz)) ha, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hM 0)) (Real.sqrt_nonneg _)

end Phase

end ArtinSoluble.C.GaussSum
