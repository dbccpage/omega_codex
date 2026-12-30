import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.KOne
open Matrix

variable {A ι κ : Type} [Ring A] {x y z : K₁ A}

theorem mk_mul {n : ℕ} (g h : GL (Fin n) A) : K₁.mk (g * h) = K₁.mk g * K₁.mk h :=
  congrArg Abelianization.of <| PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := K₁.relations A)
    (y := .of ⟨n, g⟩ * .of ⟨n, h⟩) (.inl ⟨n, g, h, rfl⟩)

theorem mk_one {n : ℕ} : K₁.mk (1 : GL (Fin n) A) = 1 := (MonoidHom.mk' _ mk_mul).map_one

def HasClass (M : Matrix ι ι A) (x : K₁ A) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ ι) (g : GL (Fin n) A), g.val = M.submatrix e e ∧ K₁.mk g = x

variable {M M' : Matrix ι ι A} {N : Matrix κ κ A}

theorem hasClass_mk {n : ℕ} (g : GL (Fin n) A) : HasClass g.val (K₁.mk g) :=
  ⟨n, .refl _, g, rfl, rfl⟩

theorem HasClass.exists_eq (h : HasClass M x) {n : ℕ} (e : Fin n ≃ ι) :
    ∃ g : GL (Fin n) A, g.val = M.submatrix e e ∧ K₁.mk g = x := by
  obtain ⟨m, f, g, hg, rfl⟩ := h
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨e.trans f.symm⟩
  let p : Equiv.Perm (Fin n) →* GL (Fin n) A := permMatrixHom.toHomUnits
  let σ : Equiv.Perm (Fin n) := e.trans f.symm
  refine ⟨p σ⁻¹ * g * p σ, ?_, ?_⟩
  · change σ.toPEquiv.toMatrix * g.val * σ.symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, hg]
    ext i j
    simp [σ]
  · rw [mk_mul, mul_comm, ← mk_mul, map_inv, mul_inv_cancel_left]

theorem HasClass.unique (hx : HasClass M x) (hy : HasClass M y) : x = y := by
  obtain ⟨n, e, g, hg, rfl⟩ := hx
  obtain ⟨h, hh, rfl⟩ := hy.exists_eq e
  rw [Units.ext (hg.trans hh.symm)]

theorem HasClass.submatrix (h : HasClass M x) (f : κ ≃ ι) : HasClass (M.submatrix f f) x := by
  obtain ⟨n, e, g, hg, hx⟩ := h
  exact ⟨n, e.trans f.symm, g, by ext; simp [hg], hx⟩

variable [Fintype ι]

theorem HasClass.mul (hx : HasClass M x) (hy : HasClass M' y) : HasClass (M * M') (x * y) := by
  obtain ⟨n, e, g, hg, rfl⟩ := hx
  obtain ⟨h, hh, rfl⟩ := hy.exists_eq e
  exact ⟨n, e, g * h, by simp [hg, hh], mk_mul g h⟩

variable [DecidableEq ι]

theorem hasClass_one : HasClass (1 : Matrix ι ι A) 1 :=
  ⟨_, (Fintype.equivFin ι).symm, 1, by simp, mk_one⟩

theorem exists_hasClass (M' : Matrix ι ι A) (h : M * M' = 1) (h' : M' * M = 1) :
    ∃ x, HasClass M x :=
  let e := (Fintype.equivFin ι).symm
  ⟨_, _, e, ⟨M.submatrix e e, M'.submatrix e e, by simp [h], by simp [h']⟩, rfl, rfl⟩

theorem HasClass.exists_inv (h : HasClass M x) :
    ∃ M', M * M' = 1 ∧ M' * M = 1 ∧ HasClass M' x⁻¹ := by
  obtain ⟨n, e, g, hg, rfl⟩ := h
  obtain rfl : M = g.val.submatrix e.symm e.symm := by simp [hg]
  refine ⟨g⁻¹.val.submatrix e.symm e.symm, by simp, by simp, .submatrix ?_ _⟩
  exact ⟨n, .refl _, g⁻¹, rfl, (MonoidHom.mk' _ mk_mul).map_inv g⟩

theorem HasClass.fromBlocks_one (h : HasClass N x) :
    HasClass (fromBlocks N 0 0 (1 : Matrix ι ι A)) x := by
  obtain ⟨n, e, g, hg, rfl⟩ := h
  let G : GL (Fin (n + Fintype.card ι)) A :=
    ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks g.val 0 0 1),
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks g⁻¹.val 0 0 1),
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  refine ⟨_, finSumFinEquiv.symm.trans (e.sumCongr (Fintype.equivFin ι).symm), G, ?_,
    congrArg Abelianization.of <| PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := K₁.relations A)
      (.inr ⟨n, _, g, G, rfl, rfl⟩)⟩
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [G, hg, one_apply]

theorem HasClass.one_fromBlocks (h : HasClass N x) :
    HasClass (fromBlocks (1 : Matrix ι ι A) 0 0 N) x := by
  simpa using h.fromBlocks_one.submatrix (.sumComm ι κ)

variable [Fintype κ] [DecidableEq κ]

theorem HasClass.one_add_mul_comm {X : Matrix ι κ A} {Y : Matrix κ ι A}
    (h : HasClass (1 + X * Y) x) : HasClass (1 + Y * X) x := by
  obtain ⟨W, hW, hW', -⟩ := h.exists_inv
  obtain ⟨y, hy⟩ : ∃ y, HasClass (1 + Y * X) y := by
    refine exists_hasClass (1 - Y * W * X) ?_ ?_
    · have : (1 + Y * X) * (Y * W * X) = Y * ((1 + X * Y) * W) * X := by
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      simp [mul_sub, this, hW]
    · have : Y * W * X * (1 + Y * X) = Y * (W * (1 + X * Y)) * X := by
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      simp [sub_mul, this, hW']
  obtain ⟨u, hu⟩ : ∃ u, HasClass (fromBlocks 1 (-X) 0 1) u := by
    apply exists_hasClass (fromBlocks 1 X 0 1) <;> simp [fromBlocks_multiply]
  obtain ⟨l, hl⟩ : ∃ l, HasClass (fromBlocks 1 0 Y 1) l := by
    apply exists_hasClass (fromBlocks 1 0 (-Y) 1) <;> simp [fromBlocks_multiply]
  have : u * x * l = l * (y * u) := ((hu.mul h.fromBlocks_one).mul hl).unique <| by
    simpa [fromBlocks_multiply] using hl.mul (hy.one_fromBlocks.mul hu)
  rw [mul_comm l, mul_comm y, mul_left_inj, mul_right_inj] at this
  exact this ▸ hy

theorem hasClass_upper (X : Matrix ι κ A) : HasClass (fromBlocks 1 X 0 1) 1 := by
  have : HasClass (1 + fromCols (0 : Matrix κ ι A) (1 : Matrix κ κ A) *
      fromRows X (0 : Matrix κ κ A)) 1 := by
    simpa [fromCols_mul_fromRows] using hasClass_one
  have := this.one_add_mul_comm
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add] at this
  simpa using this

theorem hasClass_lower (Y : Matrix κ ι A) : HasClass (fromBlocks 1 0 Y 1) 1 := by
  simpa using (hasClass_upper Y).submatrix (.sumComm ι κ)

theorem HasClass.schur₁₁ (h : HasClass M x) (X : Matrix ι κ A) (Y : Matrix κ ι A) :
    HasClass (fromBlocks (M + X * Y) X Y 1) x := by
  simpa [fromBlocks_multiply] using ((hasClass_upper X).mul h.fromBlocks_one).mul (hasClass_lower Y)

theorem HasClass.schur₂₂ (h : HasClass N x) (X : Matrix ι κ A) (Y : Matrix κ ι A) :
    HasClass (fromBlocks 1 X Y (N + Y * X)) x := by
  simpa using (h.schur₁₁ Y X).submatrix (.sumComm ι κ)

theorem HasClass.homotopy {d : Matrix ι κ A} {h : Matrix κ ι A} (hM : HasClass M x)
    (hN : HasClass N y) (hd : M * d = d * N) (hz : HasClass (M + d * h) z) :
    HasClass (N + h * d) (z / x * y) := by
  obtain ⟨W, hW, hW', hx⟩ := hM.exists_inv
  have : HasClass (1 + d * (h * W)) (z / x) := by
    simpa [add_mul, hW, Matrix.mul_assoc, div_eq_mul_inv] using hz.mul hx
  have hWd : W * (d * N) = d := by rw [← hd, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  simpa [add_mul, Matrix.mul_assoc, hWd] using this.one_add_mul_comm.mul hN

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.KOne
