import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {F F' : (Fin (g + g) → ℝ) → ℂ} {N : ℕ}

theorem circleExp_intCast (k : ℤ) : ee (k : ℝ) = 1 := by
  simp only [ee]
  have h : (2 * (Real.pi : ℂ) * I * (((k : ℝ)) : ℂ)) = (k : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem circleExp_intCast_mul (k : ℤ) (x : ℝ) : ee ((k : ℝ) * x) = ee x ^ k := by
  simp only [ee]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem half_symplecticForm_int_ratVector_eq_intCast (hN : N ≠ 0) {a k b : Fin (g + g) → ℤ} (c : ℤ)
    (ha : ∀ i, a i = 2 * (c * N) * k i) :
    RealAlternatingForm (zr a) (rr N b) / 2 = ((c * (fs k ⬝ᵥ sn b - sn k ⬝ᵥ fs b) : ℤ) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [realSymplecticForm_eq_dotProduct_sub]
  simp only [fs, sn, zr, rr, dotProduct, ha]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> field_simp <;> ring

theorem circleExp_half_symplecticForm_int_ratVector (hN : N ≠ 0) {a k b : Fin (g + g) → ℤ} (c : ℤ)
    (ha : ∀ i, a i = 2 * (c * N) * k i) : ee (RealAlternatingForm (zr a) (rr N b) / 2) = 1 := by
  rw [half_symplecticForm_int_ratVector_eq_intCast hN c ha, circleExp_intCast]

theorem symplecticForm_eq_neg_swap₂ (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = -RealAlternatingForm y x := by
  rw [realSymplecticForm_eq_dotProduct_sub, realSymplecticForm_eq_dotProduct_sub, dotProduct_comm (fs x), dotProduct_comm (sn x)]
  ring

theorem circleExp_half_symplecticForm_ratVector_int (hN : N ≠ 0) {a k b : Fin (g + g) → ℤ} (c : ℤ)
    (ha : ∀ i, a i = 2 * (c * N) * k i) : ee (RealAlternatingForm (rr N b) (zr a) / 2) = 1 := by
  rw [symplecticForm_eq_neg_swap₂, neg_div, half_symplecticForm_int_ratVector_eq_intCast hN c ha, ← Int.cast_neg, circleExp_intCast]

theorem ratVector_eq_add_intVector (hN : N ≠ 0) {a m m' : Fin n → ℤ} (h : ∀ i, m i = m' i + N * a i) :
    rr N m = rr N m' + zr a := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  funext i
  simp only [rr, zr, Pi.add_apply, h i]
  push_cast
  field_simp

theorem apply_ratVector_eq_of_periodic {e : ℕ} (hp : ∀ l, tr (zr (e • l)) F = F) (hN : N ≠ 0) {m m' : Fin (g + g) → ℤ}
    (h : ∀ i, (2 * e * N ^ 2 : ℤ) ∣ m i - m' i) : F (rr N m) = F (rr N m') := by
  choose k hk using h
  have key := congrFun (hp fun i => 2 * N * k i) (rr N m')
  simp only [tr] at key
  have ha : ∀ i, (e • fun i => 2 * (N : ℤ) * k i) i = 2 * ((e : ℤ) * N) * k i := by
    intro i; simp only [Pi.smul_apply, nsmul_eq_mul]; ring
  rw [circleExp_half_symplecticForm_int_ratVector hN (e : ℤ) ha, one_mul,
    ← ratVector_eq_add_intVector hN (m := m) (fun i => by rw [ha i]; linear_combination hk i)] at key
  exact key

theorem tr_congr (hp : ∀ l, tr (zr (2 • l)) F = F) (hN : N ≠ 0) {m m' : Fin (g + g) → ℤ}
    (h : ∀ i, (2 * N ^ 2 : ℤ) ∣ m i - m' i) : tr (rr N m) F = tr (rr N m') F := by
  choose k hk using h
  have ha : ∀ i, (2 • fun i => (N : ℤ) * k i) i = 2 * ((1 : ℤ) * N) * k i := by
    intro i; simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
  conv_rhs => rw [← hp fun i => (N : ℤ) * k i]
  rw [tr_tr, circleExp_half_symplecticForm_int_ratVector hN 1 ha, one_smul,
    ← ratVector_eq_add_intVector hN (m := m) (fun i => by rw [ha i]; linear_combination hk i)]

theorem tr_periodic (hp : ∀ l, tr (zr (2 • l)) F = F) (hN : N ≠ 0) (m l : Fin (g + g) → ℤ) :
    tr (zr ((2 * N) • l)) (tr (rr N m) F) = tr (rr N m) F := by
  have ha : ∀ i, ((2 * N) • l) i = 2 * ((1 : ℤ) * N) * l i := by
    intro i; simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
  rw [tr_tr, circleExp_half_symplecticForm_ratVector_int hN 1 ha, one_smul, add_comm (zr ((2 * N) • l)) (rr N m),
    ← ratVector_eq_add_intVector hN (m := fun i => m i + 2 * N ^ 2 * l i) (fun i => by rw [ha i]; ring)]
  exact tr_congr hp hN fun i => ⟨l i, by ring⟩

theorem exists_inv_mod {U : Mat ℤ n} {L : ℤ} (h : IsCoprime U.det L) :
    ∃ V : Mat ℤ n, (∀ i j, L ∣ (U * V - 1) i j) ∧ ∀ i j, L ∣ (V * U - 1) i j := by
  obtain ⟨a, b, hab⟩ := h
  have hc : a * U.det = 1 - b * L := by linear_combination hab
  refine ⟨a • U.adjugate, fun i j => ⟨-b * (1 : Mat ℤ n) i j, ?_⟩, fun i j => ⟨-b * (1 : Mat ℤ n) i j, ?_⟩⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hc, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hc, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

theorem dvd_sub_entries_iff_reduction_eq {m : ℕ} {A B : Mat ℤ n} :
    (∀ i j, (m : ℤ) ∣ (A - B) i j) ↔
      (Int.castRingHom (ZMod m)).mapMatrix A = (Int.castRingHom (ZMod m)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (ZMod m) m]
    simpa only [Matrix.sub_apply] using h i j
  · intro h i j
    rw [← CharP.intCast_eq_zero_iff (ZMod m) m, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
    have := congrFun (congrFun h i) j
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] using this

theorem matrix_reduction_transpose (m : ℕ) (A : Mat ℤ n) :
    (Int.castRingHom (ZMod m)).mapMatrix Aᵀ = ((Int.castRingHom (ZMod m)).mapMatrix A)ᵀ := by
  ext i j; simp

theorem matrix_reduction_smul (m : ℕ) (c : ℤ) (A : Mat ℤ n) :
    (Int.castRingHom (ZMod m)).mapMatrix (c • A) =
      (c : ZMod m) • (Int.castRingHom (ZMod m)).mapMatrix A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    eq_intCast]

theorem matrix_reduction_mul_eq_one {U W : Mat ℤ n} {L : ℤ} {m : ℕ} (hm : (m : ℤ) ∣ L)
    (h : ∀ i j, L ∣ (U * W - 1) i j) :
    (Int.castRingHom (ZMod m)).mapMatrix U * (Int.castRingHom (ZMod m)).mapMatrix W = 1 := by
  rw [← map_mul, ← map_one (Int.castRingHom (ZMod m)).mapMatrix]
  exact dvd_sub_entries_iff_reduction_eq.1 fun i j => dvd_trans hm (h i j)

theorem dvd_mul_mulVec_of_dvd_entries {d : ℤ} {A : Mat ℤ n} (h : ∀ i j, d ∣ A i j) (B : Mat ℤ n)
    (v : Fin n → ℤ) (i : Fin n) : d ∣ ((A * B) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left
    (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h i k) _) _

theorem Conj.div {σ₀ σ : ℂ ≃+* ℂ} {U U' U₀ α α' : Mat ℤ (g + g)} {χ χ' : ℤ} (hN : N ≠ 0)
    (hp : ∀ l, MumfordTateTateForms.tr (zr (2 • l)) F' = F') (h : Conj σ₀ N F F' U χ)
    (h' : Conj (σ.trans σ₀) N F F' U' χ') (k : ∀ i j, (32 : ℤ) ∣ (U - U₀) i j)
    (k' : ∀ i j, (32 : ℤ) ∣ (U' - U₀) i j) (c : ∀ i j, (N : ℤ) ∣ (U * α - α' * U) i j)
    (c' : ∀ i j, (N : ℤ) ∣ (U' * α - α' * U') i j) :
    ∃ V χ'', Conj σ N F F V χ'' ∧ (∀ i j, (32 : ℤ) ∣ (V - 1) i j) ∧
      ∀ i j, (N : ℤ) ∣ (V * α - α * V) i j := by
  have hc := Conj.coprime h hN
  obtain ⟨hF, hz, hE⟩ := h
  obtain ⟨hF', hz', hE'⟩ := h'
  have hUL : IsCoprime U.det ((2 * N : ℤ) ^ 5) := hc.2.pow_right
  obtain ⟨W, hUW, hWU⟩ := exists_inv_mod hUL
  have hχ2 : IsCoprime χ (2 * N ^ 2 : ℤ) := by
    have h2 := hc.1.pow_right (n := 2)
    have e2 : ((2 * N : ℤ)) ^ 2 = 2 * (2 * N ^ 2) := by ring
    rw [e2] at h2
    exact h2.of_mul_right_right
  obtain ⟨a, b, hab⟩ := hχ2
  have d32 : ((32 : ℕ) : ℤ) ∣ (2 * N : ℤ) ^ 5 := ⟨(N : ℤ) ^ 5, by push_cast; ring⟩
  have dN : ((N : ℕ) : ℤ) ∣ (2 * N : ℤ) ^ 5 := ⟨32 * (N : ℤ) ^ 4, by ring⟩
  have dM : ((2 * N ^ 2 : ℕ) : ℤ) ∣ (2 * N : ℤ) ^ 5 := ⟨16 * (N : ℤ) ^ 3, by push_cast; ring⟩
  have d4 : (2 * ((2 : ℕ) : ℤ) * N ^ 2 : ℤ) ∣ (2 * N : ℤ) ^ 5 := ⟨8 * (N : ℤ) ^ 3, by push_cast; ring⟩
  refine ⟨W * U', a * χ', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m
    apply σ₀.injective
    rw [show σ₀ (σ (F (rr N m))) = (σ.trans σ₀) (F (rr N m)) from rfl, hF', hF,
      Matrix.mulVec_mulVec]
    apply apply_ratVector_eq_of_periodic (e := 2) hp hN
    intro i
    have ev : (U * (W * U')) *ᵥ m = U' *ᵥ m + ((U * W - 1) * U') *ᵥ m := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mul_assoc]
      abel
    rw [ev, Pi.add_apply, show ∀ x y : ℤ, x - (x + y) = -y from fun x y => by ring, dvd_neg]
    exact dvd_mul_mulVec_of_dvd_entries (fun i j => dvd_trans d4 (hUW i j)) U' m i
  · set ζ := ee (1 / (2 * N ^ 2))
    have hee : ∀ k : ℤ, ee ((k : ℝ) / (2 * N ^ 2)) = ζ ^ k := by
      intro k; rw [div_eq_mul_one_div, circleExp_intCast_mul]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hζ : ζ ^ (2 * (N : ℤ) ^ 2) = 1 := by
      rw [← hee]
      have : (((2 * (N : ℤ) ^ 2 : ℤ)) : ℝ) / (2 * N ^ 2) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, circleExp_intCast]
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    apply σ₀.injective
    rw [show σ₀ (σ ζ) = (σ.trans σ₀) ζ from rfl, hz', hee, hee, map_zpow₀, hz, hee, ← _root_.zpow_mul]
    have : χ * (a * χ') = χ' + 2 * (N : ℤ) ^ 2 * (-b * χ') := by linear_combination χ' * hab
    rw [this, zpow_add₀ hζ0, _root_.zpow_mul, hζ, _root_.one_zpow, mul_one]
  · have hM : ∀ i j, ((2 * N ^ 2 : ℕ) : ℤ) ∣ ((W * U')ᵀ * StandardAlternatingMatrix₂ ℤ g * (W * U') - (a * χ') • StandardAlternatingMatrix₂ ℤ g) i j := by
      rw [dvd_sub_entries_iff_reduction_eq]
      have hE0 : ∀ i j, ((2 * N ^ 2 : ℕ) : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j := by
        push_cast; exact hE
      have hE1 : ∀ i j, ((2 * N ^ 2 : ℕ) : ℤ) ∣ (U'ᵀ * StandardAlternatingMatrix₂ ℤ g * U' - χ' • StandardAlternatingMatrix₂ ℤ g) i j := by
        push_cast; exact hE'
      rw [dvd_sub_entries_iff_reduction_eq] at hE0 hE1
      have hYX := matrix_reduction_mul_eq_one dM hUW
      have hac : ((a : ZMod (2 * N ^ 2)) * (χ : ZMod (2 * N ^ 2))) = 1 := by
        have h0 : (((2 * (N : ℤ) ^ 2 : ℤ)) : ZMod (2 * N ^ 2)) = 0 := by
          exact_mod_cast ZMod.natCast_self (2 * N ^ 2)
        have := congrArg (Int.cast : ℤ → ZMod (2 * N ^ 2)) hab
        push_cast at this h0
        rw [h0, mul_zero, add_zero] at this
        exact this
      simp only [map_mul, matrix_reduction_transpose, matrix_reduction_smul] at hE0 hE1 ⊢
      set X := (Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix W
      set Y := (Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix U
      set Y' := (Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix U'
      set E := (Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix (StandardAlternatingMatrix₂ ℤ g)
      have h1 : E = (χ : ZMod (2 * N ^ 2)) • (Xᵀ * E * X) := by
        calc E = (Y * X)ᵀ * E * (Y * X) := by rw [hYX]; simp
          _ = Xᵀ * (Yᵀ * E * Y) * X := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hE0, Matrix.mul_smul, Matrix.smul_mul]
      have h2 : Xᵀ * E * X = (a : ZMod (2 * N ^ 2)) • E := by
        calc Xᵀ * E * X = ((a : ZMod (2 * N ^ 2)) * (χ : ZMod (2 * N ^ 2))) • (Xᵀ * E * X) := by
              rw [hac, one_smul]
          _ = (a : ZMod (2 * N ^ 2)) • E := by rw [← smul_smul, ← h1]
      calc (X * Y')ᵀ * E * (X * Y') = Y'ᵀ * (Xᵀ * E * X) * Y' := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h2, Matrix.mul_smul, Matrix.smul_mul, hE1, smul_smul]
            push_cast; ring_nf
    intro i j
    have := hM i j
    push_cast at this
    exact this
  · have h32 : ∀ i j, ((32 : ℕ) : ℤ) ∣ (W * U' - 1) i j := by
      rw [dvd_sub_entries_iff_reduction_eq, map_mul, map_one]
      have kk : ∀ i j, ((32 : ℕ) : ℤ) ∣ (U - U₀) i j := by exact_mod_cast k
      have kk' : ∀ i j, ((32 : ℕ) : ℤ) ∣ (U' - U₀) i j := by exact_mod_cast k'
      rw [dvd_sub_entries_iff_reduction_eq] at kk kk'
      rw [kk', ← kk]
      exact matrix_reduction_mul_eq_one d32 hWU
    exact_mod_cast h32
  · have hn : ∀ i j, ((N : ℕ) : ℤ) ∣ (W * U' * α - α * (W * U')) i j := by
      rw [dvd_sub_entries_iff_reduction_eq]
      rw [dvd_sub_entries_iff_reduction_eq] at c c'
      have hYX := matrix_reduction_mul_eq_one dN hUW
      have hXY := matrix_reduction_mul_eq_one dN hWU
      simp only [map_mul] at c c' hYX hXY ⊢
      set X := (Int.castRingHom (ZMod N)).mapMatrix W
      set Y := (Int.castRingHom (ZMod N)).mapMatrix U
      set Y' := (Int.castRingHom (ZMod N)).mapMatrix U'
      set A := (Int.castRingHom (ZMod N)).mapMatrix α
      set A' := (Int.castRingHom (ZMod N)).mapMatrix α'
      have hAX : A * X = X * A' := by
        calc A * X = (X * Y) * A * X := by rw [hXY, Matrix.one_mul]
          _ = X * (Y * A) * X := by simp only [Matrix.mul_assoc]
          _ = X * (A' * Y) * X := by rw [c]
          _ = X * A' * (Y * X) := by simp only [Matrix.mul_assoc]
          _ = X * A' := by rw [hYX, Matrix.mul_one]
      calc X * Y' * A = X * (Y' * A) := by rw [Matrix.mul_assoc]
        _ = X * (A' * Y') := by rw [c']
        _ = A * (X * Y') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX]
    exact_mod_cast hn

end MumfordTateTateForms
