import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound RamanujanBound.Witt Matrix

variable {F : Local} {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I] {ι : F.𝔽 →+* R} {κ : F.𝔽 →+* S}

variable (I ι) in
structure Inclusion where
  σ : Type
  [fintype : Fintype σ]
  [decEq : DecidableEq σ]
  b : Matrix I I (Witt ι)
  X : Matrix I σ R
  spans : ∃ (C : Matrix σ I R) (Y : Matrix I I R), X * C + b.map res * Y = 1
  det : Associated (ϖ ι ^ Fintype.card σ) b.det

namespace Inclusion

attribute [instance] fintype decEq

variable (x y : Inclusion I ι)

abbrev length : ℕ := Fintype.card x.σ

theorem exists_eq {τ : Type} (Z : Matrix I τ R) : ∃ (C : Matrix x.σ τ R) (Y : Matrix I τ R), x.X * C + x.b.map res * Y = Z :=
  let ⟨C, Y, e⟩ := x.spans; ⟨C * Z, Y * Z, by simp only [← Matrix.mul_assoc, ← Matrix.add_mul, e, Matrix.one_mul]⟩

@[simps b, reducible] def comp : Inclusion I ι where
  σ := x.σ ⊕ y.σ
  b := x.b * y.b
  X := fromCols x.X (x.b.map res * y.X)
  spans := by
    obtain ⟨C, Y, e⟩ := x.spans
    obtain ⟨D, Z, rfl⟩ := y.exists_eq Y
    exact ⟨fromRows C D, Z, by simp [← e, fromCols_mul_fromRows, Matrix.map_mul, Matrix.mul_assoc, mul_add, add_assoc]⟩
  det := by simpa [pow_add] using x.det.mul_mul y.det

@[simps b, reducible] def unit (g : GL I (Witt ι)) : Inclusion I ι :=
  ⟨Empty, g, 0, ⟨0, g⁻¹.1.map res, by rw [← Matrix.map_mul, g.mul_inv]; simp⟩, by simpa using (associated_one_iff_isUnit.2 (isUnits_det_units g)).symm⟩

@[simps b, reducible] def map (f : R →+* S) (h : ∀ c, f (ι c) = κ c) (x : Inclusion I ι) : Inclusion I κ where
  σ := x.σ
  b := x.b.map (Witt.map f h)
  X := x.X.map f
  spans := let ⟨C, Y, e⟩ := x.spans; ⟨C.map f, Y.map f, by simpa [Matrix.map_add, Matrix.map_mul, Function.comp_def] using congr(($e).map f)⟩
  det := by simpa [AlgHom.map_det] using x.det.map (Witt.map f h)

structure Square (g : Matrix I I (Witt ι)) (x y : Inclusion I ι) (h : Matrix I I (Witt ι)) (u : R) : Prop where
  comm : g * x.b = y.b * h
  ratio : ∃ (e : y.σ ≃ x.σ) (C : Matrix y.σ y.σ R) (Y : Matrix I y.σ R), C.det = u ∧ g.map res * x.X.submatrix id e = y.X * C + y.b.map res * Y

variable {x y} {x' y' : Inclusion I ι} {g h l : Matrix I I (Witt ι)} {u v : R}

theorem Square.comp (s : Square g x y h u) (t : Square h x' y' l v) : Square g (x.comp x') (y.comp y') l (u * v) := by
  obtain ⟨e, C, Y, rfl, p⟩ := s.ratio
  obtain ⟨e', C', Y', rfl, q⟩ := t.ratio
  obtain ⟨D, Z, rfl⟩ := y'.exists_eq Y
  refine ⟨by rw [comp_b, ← mul_assoc, s.comm, mul_assoc, t.comm, ← mul_assoc], e.sumCongr e', fromBlocks C 0 D C', fromCols Z Y', det_fromBlocks_zero₁₂ .., ?_⟩
  have : (x.comp x').X.submatrix id (e.sumCongr e') = fromCols (x.X.submatrix id e) (x.b.map res * x'.X.submatrix id e') := by ext _ (_ | _) <;> rfl
  rw [this, mul_fromCols, p, ← Matrix.mul_assoc, ← Matrix.map_mul, s.comm, Matrix.map_mul, Matrix.mul_assoc, q]
  simp only [fromCols_mul_fromBlocks, mul_fromCols, Matrix.map_mul, Matrix.mul_add, Matrix.mul_assoc]
  ext _ (_ | _) <;> simp [add_assoc]

theorem Square.unit {a b : GL I (Witt ι)} (e : g * a.1 = b.1 * h) : Square g (unit a) (unit b) h 1 := ⟨e, .refl _, 1, 0, det_one, by ext _ ⟨⟩⟩

variable (x) in
theorem Square.refl : Square 1 x x 1 1 := ⟨by simp, .refl _, 1, 0, det_one, by simp⟩

theorem Square.map (s : Square g x y h u) (f : R →+* S) (c : ∀ c, f (ι c) = κ c) :
    Square (g.map (Witt.map f c)) (x.map f c) (y.map f c) (h.map (Witt.map f c)) (f u) := by
  obtain ⟨e, C, Y, rfl, p⟩ := s.ratio
  exact ⟨by simp only [← Matrix.map_mul, s.comm], e, C.map f, Y.map f, (f.map_det C).symm,
    by simpa [Matrix.map_add, Matrix.map_mul, Function.comp_def, submatrix_map] using congr(($p).map f)⟩

structure Splits (x : Inclusion I ι) (T : Finset I) (A A' : GL I (Witt ι)) : Prop where
  eq : A.1 * wt ι T * A'.1 = x.b
  marks : ∃ e : T ≃ x.σ, (A⁻¹.1.map res * x.X).submatrix Subtype.val e = (1 : Matrix T T R)

variable {T : Finset I} {A A' B B' : GL I (Witt ι)}

theorem Splits.map (s : x.Splits T A A') (f : R →+* S) (c : ∀ c, f (ι c) = κ c) :
    (x.map f c).Splits T (A.map (Witt.map f c).toRingHom) (A'.map (Witt.map f c).toRingHom) where
  eq := by simp only [← s.eq, Matrix.map_mul, map_wt]; rfl
  marks := s.marks.imp fun e h => by rw [← Matrix.map_one f f.map_zero f.map_one, ← h, ← submatrix_map, Matrix.map_mul]; rfl

theorem Splits.kill (s : x.Splits T A A') : (A⁻¹.1.map res).submatrix ((↑) : T → I) id * x.b.map res = 0 := by
  ext i j
  change (A⁻¹.1.map res * x.b.map res) i j = 0
  rw [← Matrix.map_mul, ← s.eq, mul_assoc, Units.inv_mul_cancel_left, map_apply, wt, diagonal_mul]; simp

theorem Square.minor (s : Square g x y h u) (a : x.Splits T A A') (b : y.Splits T B B') :
    (Matrix.of fun i j : T => res ((B⁻¹.1 * g * A.1) i j)).det ^ 2 = u ^ 2 := by
  obtain ⟨e, C, Y, rfl, p⟩ := s.ratio
  obtain ⟨α, l⟩ := a.marks
  obtain ⟨β, r⟩ := b.marks
  have para (i : T) (j) (n : j ∉ T) : res ((B⁻¹.1 * g * A.1) i j) = 0 := by
    have : B⁻¹.1 * g * A.1 * wt ι T = wt ι T * (B'.1 * h * A'⁻¹.1) := by
      simpa [-coe_units_inv, ← a.eq, ← b.eq, mul_assoc] using congr(B⁻¹.1 * $s.comm * A'⁻¹.1)
    simpa [-coe_units_inv, wt, n] using congr(res ($this i j))
  have key : (Matrix.of fun i j : T => res ((B⁻¹.1 * g * A.1) i j)) = C.submatrix β (α.trans e.symm) := by
    have := congr((B⁻¹.1.map res).submatrix ((↑) : T → I) id * $p)
    rw [Matrix.mul_add, ← Matrix.mul_assoc _ (y.b.map res), b.kill, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc _ y.X] at this
    rw [← one_mul (C.submatrix _ _), ← r, submatrix_mul_equiv, ← mul_one (of _), ← l]
    ext i j
    refine .trans (b := ((B⁻¹.1 * g * A.1).map res * (A⁻¹.1.map res * x.X)) i (e (e.symm (α j)))) ?_ (.trans ?_ congr($this i (e.symm (α j))))
    · rw [e.apply_symm_apply, mul_apply, mul_apply]
      exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun l n => by rw [map_apply, para i l (by simpa using n), zero_mul]) fun _ => rfl
    · rw [← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv_cancel_right, Matrix.map_mul, Matrix.mul_assoc]; rfl
  rw [key, ← β.symm_symm, ← (α.trans e.symm).symm_symm, ← reindex_apply, det_reindex, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]; simp

theorem exists_splits (card : T.card = x.length) {c : Matrix I I (Witt ι)} (k : x.b * c = ϖ ι • 1)
    (deep : ∃ Z : Matrix I T R, x.b.map res * Z = (1 : Matrix I I R).submatrix id (↑)) : ∃ A A', x.Splits T A A' := by
  obtain ⟨Z, z⟩ := deep
  let e : T ≃ x.σ := Fintype.equivOfCardEq (by simpa)
  obtain ⟨C, Y, s⟩ : ∃ (C : Matrix T I R) (Y : Matrix I I R), x.X.submatrix id e * C + x.b.map res * Y = 1 :=
    let ⟨C, Y, h⟩ := x.spans; ⟨C.submatrix e id, Y, by simpa⟩
  set E : Matrix I T R := (1 : Matrix I I R).submatrix id (↑)
  have ee : Eᵀ * E = 1 := by ext i j; simp [E, mul_apply, one_apply, eq_comm]
  have d : (wt ι T).map res = 1 - E * Eᵀ := by
    ext i j
    rw [Matrix.sub_apply, show (E * Eᵀ) i j = _ from T.sum_coe_sort fun l => (1 : Matrix I I R) i l * (1 : Matrix I I R) j l]
    simp [wt, diagonal_apply, one_apply, apply_ite res]; grind
  have d' : (wt ι Tᶜ).map res = E * Eᵀ := by rw [← sub_sub_cancel 1 (E * Eᵀ), ← d]; ext i j; simp [wt, diagonal_apply, one_apply, apply_ite res]; grind
  obtain ⟨X, W, hX, ex⟩ : ∃ X W : Matrix I T R, x.X.submatrix id e = X + x.b.map res * W ∧ Eᵀ * X = 1 :=
    ⟨_, Z * (Eᵀ * x.X.submatrix id e - 1), (sub_add_cancel ..).symm, by
      rw [← Matrix.mul_assoc _ Z, z, Matrix.mul_sub Eᵀ, ← Matrix.mul_assoc, ee]; simp⟩
  rw [hX, Matrix.add_mul, add_assoc, Matrix.mul_assoc, ← mul_add] at s
  let A := (X * Eᵀ).map (teich ι) * diagonal (fun i => if i ∈ T then 1 else 0) + x.b * ((W * C + Y).map (teich ι) * diagonal fun i => if i ∈ T then 0 else 1)
  have r (M : Matrix I I R) : (M.map (teich ι)).map res = M := rfl
  have ra : A.map res = X * Eᵀ + (1 - X * C) * (1 - E * Eᵀ) := by
    have p : (diagonal fun i => if i ∈ T then 1 else (0 : Witt ι)).map res = E * Eᵀ := by simp [← d', wt, apply_ite res]
    have q : (diagonal fun i => if i ∈ T then 0 else (1 : Witt ι)).map res = 1 - E * Eᵀ := by simp [← d, wt, apply_ite res]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, r, Matrix.map_mul, Matrix.map_mul, r, p, q, ← mul_assoc, ← sub_eq_of_eq_add' s.symm,
      Matrix.mul_assoc X, ← Matrix.mul_assoc Eᵀ, ee, Matrix.one_mul]
  have ee' {τ : Type} (M : Matrix T τ R) : Eᵀ * (E * M) = M := by rw [← Matrix.mul_assoc, ee, Matrix.one_mul]
  have u : IsUnit A := by
    rw [isUnit_matrix_iff, ra]
    refine .of_mul_eq_one (1 - X * Eᵀ + E * (Eᵀ + C * (1 - X * Eᵀ))) ?_
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, ee',
      show Eᵀ * (X * Eᵀ) = Eᵀ by rw [← Matrix.mul_assoc, ex, Matrix.one_mul]]
    abel
  obtain ⟨B, hB⟩ : ∃ B, x.b * B = A * wt ι T := by
    have : diagonal (fun i => if i ∈ T then 1 else 0) * wt ι T = ϖ ι • diagonal fun i => if i ∈ T then 1 else 0 := by
      rw [wt, diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext1 i; by_cases h : i ∈ T <;> simp [h]
    rw [add_mul, mul_assoc, this, mul_smul_comm, ← smul_one_mul, ← k, mul_assoc, mul_assoc, ← mul_add]; exact ⟨_, rfl⟩
  have v : IsUnit B := by
    obtain ⟨w, h⟩ := x.det
    have : ϖ ι ^ T.card * (w.1 * B.det) = ϖ ι ^ T.card * A.det := by simpa [← h, card, wt, mul_assoc, mul_comm A.det] using congr(($hB).det)
    replace : res (w.1 * B.det) ^ F.p ^ T.card = res A.det ^ F.p ^ T.card := by simpa [coeff_ϖ_pow_mul, res_apply] using congr(($this).coeff T.card)
    rw [isUnit_iff_isUnit_det] at u ⊢
    exact isUnit_of_mul_isUnit_right (Witt.isUnit_iff.2 ((isUnit_pow_iff (by simp)).1 (this ▸ (u.map res).pow _)))
  have eq : u.unit.1 * wt ι T * v.unit⁻¹.1 = x.b := (Units.mul_inv_eq_iff_eq_mul _).2 hB.symm
  refine ⟨u.unit, v.unit⁻¹, eq, e, ?_⟩
  have : X = A.map res * E := by simp [ra, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, ee]
  have inv {τ : Type} (M : Matrix I τ R) : u.unit⁻¹.1.map res * (A.map res * M) = M := by rw [← Matrix.mul_assoc, ← Matrix.map_mul, u.val_inv_mul]; simp
  refine .trans (b := Eᵀ * (u.unit⁻¹.1.map res * x.X.submatrix id e)) (by ext i j; simp [E, mul_apply, one_apply]) ?_
  rw [hX, ← eq, this]
  simp only [Matrix.mul_add, Matrix.map_mul, Matrix.mul_assoc, u.unit_spec, inv, d, Matrix.sub_mul, Matrix.mul_sub, ee, ee', Matrix.one_mul, sub_self, add_zero]

end Inclusion

end ArthurParameters.Ambient
