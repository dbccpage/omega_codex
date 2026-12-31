import Gln.AbelianVarieties.EllipticCurves.Defs

namespace Map
open WeierstrassCurve
open scoped Classical
variable {F : Type*} [Field F] {W : WeierstrassCurve F}

lemma equation {P : W.toAffine.Point} (h : P ≠ 0) : yc P ^ 2 + W.a₁ * xc P * yc P + W.a₃ * yc P =
    xc P ^ 3 + W.a₂ * xc P ^ 2 + W.a₄ * xc P + W.a₆ := by
  rcases P with _ | ⟨x, y, h'⟩
  · exact absurd rfl h
  · exact (W.toAffine.equation_iff x y).1 h'.1

lemma veluGx_ne_zero_or_veluGy_ne_zero {P : W.toAffine.Point} (h : P ≠ 0) : veluGx P ≠ 0 ∨ veluGy P ≠ 0 := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact absurd rfl h
  have := ((Affine.nonsingular_iff ..).1 hP).2
  simp only [veluGx, veluGy, xc, yc]
  grind

lemma pt_ext {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : xc P = xc Q)
    (hy : yc P = yc Q) : P = Q := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  any_goals first | exact absurd rfl hP | exact absurd rfl hQ
  obtain rfl : x = x' := hx
  obtain rfl : y = y' := hy
  rfl

@[simp] lemma xCoord_neg₆ (P : W.toAffine.Point) : xc (-P) = xc P := by
  cases P <;> rfl

lemma yCoord_neg {P : W.toAffine.Point} (h : P ≠ 0) : yc (-P) = -yc P - W.a₁ * xc P - W.a₃ := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl h
  · rfl

lemma eq_or_eq_neg {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : xc P = xc Q) :
    P = Q ∨ P = -Q := by
  have h : (yc P - yc Q) * (yc P - yc (-Q)) = 0 := by
    have e := equation hP
    rw [hx] at e
    rw [yCoord_neg hQ]
    linear_combination e - equation hQ
  exact (mul_eq_zero.1 h).imp (fun h => pt_ext hP hQ hx (sub_eq_zero.1 h))
    fun h => pt_ext hP (neg_ne_zero.2 hQ) (by simpa) (sub_eq_zero.1 h)

theorem chord {P Q R : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (h : P + Q + R = 0) : ∃ l n, yc P = l * xc P + n ∧ yc Q = l * xc Q + n ∧ yc R = l * xc R + n ∧
      xc P + xc Q + xc R = l ^ 2 + W.a₁ * l - W.a₂ ∧
      xc P * xc Q + xc Q * xc R + xc R * xc P = W.a₄ - 2 * l * n - W.a₁ * n - W.a₃ * l := by
  obtain rfl : R = -(P + Q) := eq_neg_of_add_eq_zero_right h
  have e₁ := equation hP
  have e₂ := equation hQ
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h =>
    hR (by rw [Affine.Point.add_of_Y_eq h.1 h.2, neg_zero])
  rw [Affine.Point.add_some hxy, Affine.Point.neg_some]
  refine ⟨W.toAffine.slope x₁ x₂ y₁ y₂, y₁ - W.toAffine.slope x₁ x₂ y₁ y₂ * x₁, ?_⟩
  simp only [xc, yc, Affine.addY, Affine.negY_negY, Affine.negAddY, Affine.addX] at e₁ e₂ ⊢
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    obtain rfl := W.toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
    have hl := (eq_div_iff (sub_ne_zero.2 hy)).1 (W.toAffine.slope_of_Y_ne rfl hy)
    rw [Affine.negY] at hl
    refine ⟨by ring, by ring, by ring, by ring, by linear_combination hl⟩
  · have hl := (eq_div_iff (sub_ne_zero.2 hx)).1 (W.toAffine.slope_of_X_ne (y₁ := y₁) (y₂ := y₂) hx)
    refine ⟨by ring, by linear_combination hl, by ring, by ring,
      mul_left_cancel₀ (sub_ne_zero.2 hx) ?_⟩
    generalize W.toAffine.slope x₁ x₂ y₁ y₂ = l at *
    obtain rfl : y₂ = y₁ - l * (x₁ - x₂) := by linear_combination hl
    linear_combination e₁ - e₂

lemma chord' {P Q R : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (h : P + Q + R = 0) : ∃ l, yc P - yc R = l * (xc P - xc R) ∧ yc Q - yc R = l * (xc Q - xc R) ∧
      l ^ 2 = -W.a₁ * l + (W.a₂ + xc P + xc Q + xc R) ∧
      (xc P - xc R) * (xc Q - xc R) = veluGx R + l * veluGy R := by
  obtain ⟨l, n, h₁, h₂, h₃, h₄, h₅⟩ := chord hP hQ hR h
  refine ⟨l, by linear_combination h₁ - h₃, by linear_combination h₂ - h₃,
    by linear_combination -h₄, ?_⟩
  rw [veluGx, veluGy, h₃]
  linear_combination h₅ - 2 * xc R * h₄

lemma veluGy_neg {P : W.toAffine.Point} (h : P ≠ 0) : veluGy (-P) = -veluGy P := by
  rw [veluGy, veluGy, xCoord_neg₆, yCoord_neg h]
  ring

lemma veluGx_neg {P : W.toAffine.Point} (h : P ≠ 0) : veluGx (-P) = veluGx P - veluGy P * W.a₁ := by
  rw [veluGx, veluGx, veluGy, xCoord_neg₆, yCoord_neg h]
  ring

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  [W.IsIntegral v.integer]

variable (W) in
lemma a_mem : W.a₁ ∈ v.integer ∧ W.a₂ ∈ v.integer ∧ W.a₃ ∈ v.integer ∧ W.a₄ ∈ v.integer ∧
    W.a₆ ∈ v.integer := by
  obtain ⟨V, rfl⟩ := IsIntegral.integral (R := v.integer) (W := W)
  exact ⟨V.a₁.2, V.a₂.2, V.a₃.2, V.a₄.2, V.a₆.2⟩

lemma small_mul {a b : F} {μ : Γ} (ha : v a < μ) (hb : b ∈ v.integer) : v (a * b) < μ :=
  v.map_mul a b ▸ (mul_le_of_le_one_right' hb).trans_lt ha

open Polynomial in
lemma mem_of_sq {z a b : F} (ha : a ∈ v.integer) (hb : b ∈ v.integer) (h : z ^ 2 = a * z + b) :
    z ∈ v.integer :=
  (Valuation.integer.integers v).mem_of_integral ⟨X ^ 2 - C ⟨a, ha⟩ * X - C ⟨b, hb⟩, by monicity!,
    by simp [h, Algebra.algebraMap_ofSubring]⟩

lemma yCoord_mem_integer {P : W.toAffine.Point} (h : xc P ∈ v.integer) : yc P ∈ v.integer := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := a_mem W v
  by_cases hP : P = 0
  · exact hP ▸ zero_mem _
  exact mem_of_sq v (a := -(W.a₁ * xc P + W.a₃))
    (b := xc P ^ 3 + W.a₂ * xc P ^ 2 + W.a₄ * xc P + W.a₆) (by aesop) (by aesop)
    (by linear_combination equation hP)

lemma veluGx_mem_and_veluGy_mem {P : W.toAffine.Point} (h : xc P ∈ v.integer) :
    veluGx P ∈ v.integer ∧ veluGy P ∈ v.integer := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := a_mem W v
  have := yCoord_mem_integer v h
  rw [veluGx, veluGy]
  constructor <;> aesop

theorem add_cong {P Q : W.toAffine.Point} (hP : P = 0 ∨ 1 < v (xc P)) (hQ : Q ≠ 0)
    (hx : xc Q ∈ v.integer) :
    P + Q ≠ 0 ∧ v (xc (P + Q) - xc Q) < 1 ∧ v (yc (P + Q) - yc Q) < 1 := by
  obtain rfl | hP0 := eq_or_ne P 0
  · simpa
  have hd : xc P - xc Q ∉ v.integer := fun h =>
    (hP.resolve_left hP0).not_ge (sub_add_cancel (xc P) _ ▸ v.integer.add_mem h hx)
  have h0 : P + Q ≠ 0 := fun h => hd (by simp [eq_neg_of_add_eq_zero_left h])
  obtain ⟨l, -, h₂, h₃, h₄⟩ := chord' hP0 (neg_ne_zero.2 h0) hQ (by abel)
  obtain ⟨a₁, a₂, a₃, -⟩ := a_mem W v
  obtain ⟨gx, gy⟩ := veluGx_mem_and_veluGy_mem v hx
  rw [yCoord_neg h0] at h₂
  rw [xCoord_neg₆] at h₂ h₃ h₄
  obtain ⟨d, hd'⟩ : ∃ d, xc P = xc Q + d := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨e, he'⟩ : ∃ e, xc (P + Q) = xc Q + e := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hd', he', add_sub_cancel_left] at hd h₂ h₃ h₄ ⊢
  have hl : l ∉ v.integer := fun hl => hd <| mem_of_sq v (a := l ^ 2 + W.a₁ * l - W.a₂ - 3 * xc Q)
    (b := -(veluGx Q + l * veluGy Q)) (by clear h₃; aesop) (by aesop) (by linear_combination -d * h₃ - h₄)
  have l0 : l ≠ 0 := fun h => hl (h ▸ zero_mem _)
  have hm : v l⁻¹ < 1 := by simpa using inv_lt_one_of_one_lt₀ (not_le.1 hl)
  have hm' : l⁻¹ ∈ v.integer := hm.le
  have hp : v (l⁻¹ ^ 2 * d * e) < 1 := by
    convert small_mul v hm (b := l⁻¹ * veluGx Q + veluGy Q) (by aesop) using 2
    field_simp
    linear_combination h₄
  have hs : v (l⁻¹ ^ 2 * d + l⁻¹ ^ 2 * e) = 1 := by
    convert v.map_one_add_of_lt (small_mul v hm (b := W.a₁ - l⁻¹ * (W.a₂ + 3 * xc Q)) (by aesop))
      using 2
    field_simp
    linear_combination -h₃
  have he : v e < 1 := by
    rcases le_max_iff.1 (hs ▸ v.map_add _ _) with h | h
    · exact (le_mul_of_one_le_left' h).trans_lt (v.map_mul _ _ ▸ hp)
    · rw [mul_right_comm, v.map_mul] at hp
      exact (hd ((le_mul_of_one_le_left' h).trans hp.le)).elim
  have he' : e ∈ v.integer := he.le
  refine ⟨h0, he, ?_⟩
  convert small_mul v hm (b := -(veluGx Q + (W.a₂ + 3 * xc Q + e) * e)) (by aesop) using 2
  rw [veluGy] at h₄
  field_simp
  linear_combination -l * h₂ - e * h₃ - h₄

variable (W) in
def E₁ : AddSubgroup W.toAffine.Point where
  carrier := {P | P = 0 ∨ 1 < v (xc P)}
  zero_mem' := .inl rfl
  neg_mem' := by simp
  add_mem' {P Q} hP hQ := by
    by_contra h
    obtain ⟨h0, hx⟩ := not_or.1 h
    obtain ⟨hQ0, h, -⟩ := add_cong v (P := -P) (by simpa using hP) h0 (not_lt.1 hx)
    rw [neg_add_cancel_left] at hQ0 h
    have : xc Q ∈ v.integer := by simpa using v.integer.add_mem h.le (not_lt.1 hx)
    exact (hQ.resolve_left hQ0).not_ge this

lemma not_mem_E₁ {P : W.toAffine.Point} : P ∉ E₁ W v ↔ P ≠ 0 ∧ xc P ∈ v.integer :=
  not_or.trans (and_congr_right fun _ => not_lt)

lemma sing_cong {P Q : W.toAffine.Point} (hQ : xc Q ∈ v.integer) (hx : v (xc P - xc Q) < 1)
    (hy : v (yc P - yc Q) < 1) (h : v (veluGx Q) < 1 ∧ v (veluGy Q) < 1) :
    xc P ∈ v.integer ∧ v (veluGx P) < 1 ∧ v (veluGy P) < 1 := by
  obtain ⟨a₁, a₂, -⟩ := a_mem W v
  have hP : xc P ∈ v.integer := by simpa using v.integer.add_mem hx.le hQ
  refine ⟨hP, ?_, ?_⟩
  · convert v.map_add_lt h.1 (v.map_sub_lt (small_mul v hx (b := 3 * (xc P + xc Q) + 2 * W.a₂)
      (by aesop)) (small_mul v hy a₁)) using 2
    rw [veluGx, veluGx]
    ring
  · convert v.map_sub_lt h.2 (v.map_add_lt (small_mul v hx a₁) (v.map_add_lt hy hy)) using 2
    rw [veluGy, veluGy]
    ring

lemma sing_neg {P : W.toAffine.Point} (h0 : P ≠ 0) (h : v (veluGx P) < 1 ∧ v (veluGy P) < 1) :
    v (veluGx (-P)) < 1 ∧ v (veluGy (-P)) < 1 := by
  rw [veluGx_neg h0, veluGy_neg h0, v.map_neg]
  exact ⟨v.map_sub_lt h.1 (small_mul v h.2 (a_mem W v).1), h.2⟩

variable (W) in
def E₀ : AddSubgroup W.toAffine.Point where
  carrier := {P | P ∉ E₁ W v → ¬(v (veluGx P) < 1 ∧ v (veluGy P) < 1)}
  zero_mem' h := (h (zero_mem _)).elim
  neg_mem' {P} hP h hs := hP (by simpa using h) (by simpa using sing_neg v ((not_mem_E₁ v).1 h).1 hs)
  add_mem' {P Q} hP hQ h hs := by
    obtain ⟨h0, hx⟩ := (not_mem_E₁ v).1 h
    have key {P Q : W.toAffine.Point} (e : Q = -P + (P + Q)) (h0 : P + Q ≠ 0)
        (hx : xc (P + Q) ∈ v.integer) (hs : v (veluGx (P + Q)) < 1 ∧ v (veluGy (P + Q)) < 1)
        (hP : P ∈ E₁ W v) : Q ∉ E₁ W v ∧ v (veluGx Q) < 1 ∧ v (veluGy Q) < 1 := by
      obtain ⟨Q0, h₁, h₂⟩ := add_cong v (neg_mem hP) h0 hx
      rw [← e] at Q0 h₁ h₂
      exact (sing_cong v hx h₁ h₂ hs).imp_left fun h => (not_mem_E₁ v).2 ⟨Q0, h⟩
    have hP' : P ∉ E₁ W v := fun h => (key (by abel) h0 hx hs h).elim hQ
    have hQ' : Q ∉ E₁ W v := fun h =>
      (key (by abel) (add_comm P Q ▸ h0) (add_comm P Q ▸ hx) (add_comm P Q ▸ hs) h).elim hP
    obtain ⟨P0, Px⟩ := (not_mem_E₁ v).1 hP'
    obtain ⟨Q0, Qx⟩ := (not_mem_E₁ v).1 hQ'
    obtain ⟨l, h₁, h₂, h₃, h₄⟩ := chord' P0 Q0 (neg_ne_zero.2 h0) (by abel)
    obtain ⟨a₁, a₂, -⟩ := a_mem W v
    rw [← xCoord_neg₆] at hx
    have hl := mem_of_sq v (neg_mem a₁) (add_mem (add_mem (add_mem a₂ Px) Qx) hx) h₃
    replace hs := sing_neg v h0 hs
    have := v.map_add_lt hs.1 (small_mul v hs.2 hl)
    rw [mul_comm, ← h₄, v.map_mul] at this
    by_cases h : v (xc P - xc (-(P + Q))) < 1
    · exact hP hP' (sing_cong v hx h (by rw [h₁, mul_comm]; exact small_mul v h hl) hs).2
    · replace h := (le_mul_of_one_le_left' (not_lt.1 h)).trans_lt this
      exact hQ hQ' (sing_cong v hx h (by rw [h₂, mul_comm]; exact small_mul v h hl) hs).2

theorem sub_mem_E₁_of_lt {P Q : W.toAffine.Point} (hP : P ∉ E₁ W v) (hQ : Q ∉ E₁ W v)
    (hx : v (xc P - xc Q) < max (v (veluGx Q)) (v (veluGy Q)))
    (hy : v (yc P - yc Q) < max (v (veluGx Q)) (v (veluGy Q))) : P - Q ∈ E₁ W v := by
  by_contra h
  obtain ⟨P0, Px⟩ := (not_mem_E₁ v).1 hP
  obtain ⟨Q0, Qx⟩ := (not_mem_E₁ v).1 hQ
  obtain ⟨R0, Rx⟩ := (not_mem_E₁ v).1 h
  obtain ⟨l, h₁, -, h₃, h₄⟩ := chord' P0 (neg_ne_zero.2 R0) (neg_ne_zero.2 Q0) (by abel)
  obtain ⟨a₁, a₂, -⟩ := a_mem W v
  simp only [xCoord_neg₆, yCoord_neg Q0, veluGx_neg Q0, veluGy_neg Q0] at h₁ h₃ h₄
  have hl := mem_of_sq v (neg_mem a₁) (add_mem (add_mem (add_mem a₂ Px) Rx) Qx) h₃
  have gy := v.map_sub_lt hy (small_mul v hx hl)
  rw [show _ - _ = veluGy Q by rw [veluGy]; linear_combination h₁] at gy
  have gx := v.map_add_lt (small_mul v hx (sub_mem Rx Qx)) (small_mul v gy (add_mem a₁ hl))
  rw [show _ + _ = veluGx Q by linear_combination h₄] at gx
  exact (max_lt gx gy).false

theorem sub_mem_E₁ {P Q : W.toAffine.Point} (hP : P ∉ E₁ W v) (hQ : Q ∉ E₁ W v) (h₀ : Q ∈ E₀ W v)
    (hx : v (xc P - xc Q) < 1) (hy : v (yc P - yc Q) < 1) : P - Q ∈ E₁ W v :=
  have := not_lt.1 (mt max_lt_iff.1 (h₀ hQ))
  sub_mem_E₁_of_lt v hP hQ (hx.trans_le this) (hy.trans_le this)

end Map
