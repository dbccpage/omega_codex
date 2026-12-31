import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
open Matrix Function
namespace ArtinAllFields.Cx.Blk
open Ch Lc
attribute [-simp] coe_units_inv
variable {p n : ℕ} {K B B' : Type} [CommRing B] [CommRing B'] {b : Bool}

abbrev LeviBlockGroup (n : ℕ) (B : Type) [CommRing B] : Type := GL (Fin n) B × GL (Fin 1) B

def bl (g : GL (Fin (n + 1)) B) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) B := blocks.symm g.val
theorem blocks_apply₂ (g : GL (Fin (n + 1)) B) (i j) : bl g i j = g.val (finSumFinEquiv i) (finSumFinEquiv j) := rfl
theorem blocks_injective₂ : Injective (bl (n := n) (B := B)) := blocks.symm.injective.comp Units.val_injective
@[simp] theorem blocks_mul₂ (g g' : GL (Fin (n + 1)) B) : bl (g * g') = bl g * bl g' := map_mul blocks.symm _ _
@[simp] theorem blocks_levi (m : LeviBlockGroup n B) : bl (levi m) = fromBlocks m.1.val 0 0 m.2.val := blocks.symm_apply_apply _
@[simp] theorem blocks_rad (w : Fin n → B) : bl (rad b w) = if b then fromBlocks 1 (replicateCol _ w) 0 1 else fromBlocks 1 0 (replicateRow _ w) 1 :=
  blocks.symm_apply_apply _
@[simp] theorem blocks_map₂ (f : B →+* B') (g : GL (Fin (n + 1)) B) : bl (GeneralLinearGroup.map f g) = (bl g).map f := rfl

variable (b) in
def radicalCoordinates (g : GL (Fin (n + 1)) B) (i : Fin n) : B := if b then bl g (.inl i) (.inr 0) else bl g (.inr 0) (.inl i)
@[simp] theorem unrad_rad (w : Fin n → B) : radicalCoordinates b (rad b w) = w := by ext; cases b <;> simp [radicalCoordinates]

variable (b) in
def ad : LeviBlockGroup n B →* GL (Fin n) B := MonoidHom.toHomUnits
  ⟨⟨fun m => if b then m.2⁻¹.val 0 0 • m.1.val else m.2.val 0 0 • m.1⁻¹.valᵀ, by simp⟩, fun _ _ => by
    cases b <;> simp [Matrix.mul_apply (i := (0 : Fin 1)), smul_smul, mul_comm]⟩
theorem val_ad (m : LeviBlockGroup n B) : (ad b m).val = if b then m.2⁻¹.val 0 0 • m.1.val else m.2.val 0 0 • m.1⁻¹.valᵀ := rfl

theorem map_ad (f : B →+* B') (m : LeviBlockGroup n B) : GeneralLinearGroup.map f (ad b m) = ad b (m.map (GeneralLinearGroup.map f) (GeneralLinearGroup.map f)) := by
  ext i j; cases b <;> exact map_mul f _ _

theorem det_ad (m : LeviBlockGroup n B) : (ad b m).det = if b then (m.2.det ^ n / m.1.det)⁻¹ else m.2.det ^ n / m.1.det := by
  rw [div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow, ← map_inv, ← map_inv]
  ext; cases b <;> simp [val_ad, -map_inv]

theorem levi_rad (m : LeviBlockGroup n B) (w : Fin n → B) : levi m * rad b w = rad b ((ad b m).val *ᵥ w) * levi m := levi_mul_rad ..

theorem par_mul (w w' : Fin n → B) (m m' : LeviBlockGroup n B) : rad b w * levi m * (rad b w' * levi m') = rad b (w + (ad b m).val *ᵥ w') * levi (m * m') := by
  rw [mul_assoc, ← mul_assoc (levi m), levi_rad]; simp only [rad_add, map_mul, mul_assoc]

theorem par_inv (w : Fin n → B) (m : LeviBlockGroup n B) : (rad b w * levi m)⁻¹ = rad b ((ad b m⁻¹).val *ᵥ -w) * levi m⁻¹ := by
  rw [← levi_rad, rad_neg, map_inv, _root_.mul_inv_rev]

theorem blocks_rad_mul_levi_diagonal (w : Fin n → B) (m : LeviBlockGroup n B) : (bl (rad b w * levi m)).toBlocks₁₁ = m.1.val ∧ (bl (rad b w * levi m)).toBlocks₂₂ = m.2.val := by
  cases b <;> simp [fromBlocks_multiply]

theorem par_inj {w w' : Fin n → B} {m m' : LeviBlockGroup n B} (e : rad b w * levi m = rad b w' * levi m') : w = w' ∧ m = m' := by
  simpa using congrArg (split b) e

theorem blocks_rad_mul_levi_mul_rad (w y : Fin n → B) (m : LeviBlockGroup n B) : bl (rad false w * levi m * rad true y) = fromBlocks m.1.val (m.1.val * replicateCol (Fin 1) y)
    (replicateRow (Fin 1) w * m.1.val) (replicateRow (Fin 1) w * m.1.val * replicateCol (Fin 1) y + m.2.val) := by simp [fromBlocks_multiply]

theorem lu_factorization_unique {w w' y : Fin n → B} {m m' : LeviBlockGroup n B} (e : rad false w * levi m * rad true y = rad false w' * levi m') : y = 0 ∧ w = w' ∧ m = m' := by
  obtain rfl : y = 0 := by simpa [fromBlocks_multiply, ← Matrix.mul_assoc] using congr(m.1⁻¹.val * (bl $e).toBlocks₁₂)
  rw [rad_zero, mul_one] at e
  exact ⟨rfl, par_inj e⟩

theorem exists_lu_factorization {g : GL (Fin (n + 1)) B} (h : IsUnit (bl g).toBlocks₁₁) : ∃ w m y, g = rad false w * levi m * rad true y := by
  obtain ⟨A, hA⟩ := h
  have u : IsUnit (bl g) := g.isUnit.map blocks.symm
  let := A.invertible
  rw [← fromBlocks_toBlocks (bl g), ← hA, isUnit_fromBlocks_iff_of_invertible₁₁, invOf_units] at u
  have row (M : Matrix (Fin 1) (Fin n) B) : replicateRow (Fin 1) (M 0) = M := by ext i j; rw [Fin.fin_one_eq_zero i]; rfl
  have col (M : Matrix (Fin n) (Fin 1) B) : replicateCol (Fin 1) (Mᵀ 0) = M := by ext i j; rw [Fin.fin_one_eq_zero j]; rfl
  refine ⟨((bl g).toBlocks₂₁ * A⁻¹.val) 0, (A, u.unit), (A⁻¹.val * (bl g).toBlocks₁₂)ᵀ 0, blocks_injective₂ ((fromBlocks_toBlocks _).symm.trans ?_)⟩
  rw [blocks_rad_mul_levi_mul_rad, row, col, Matrix.mul_assoc _ _ A.val]
  simp [← Matrix.mul_assoc, ← hA]

section Top
variable [TopologicalSpace B]
theorem continuous_blocks₂ : Continuous (bl (n := n) (B := B)) := Units.continuous_val.matrix_submatrix _ _

variable [IsTopologicalRing B]
variable (b) in
theorem par_proper [T2Space B] {C : Set (GL (Fin (n + 1)) B)} (c : IsCompact C) :
    ∃ C₁ C₂, IsCompact C₁ ∧ IsCompact C₂ ∧ ∀ w m, rad b w * levi m ∈ C → w ∈ C₁ ∧ m ∈ C₂ := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin 1) : ∃ D : Set (GL (Fin k) B), IsCompact D ∧
      ∀ g ∈ C, ∀ m : GL (Fin k) B, (bl g).submatrix f f = m.val → (bl g⁻¹).submatrix f f = m⁻¹.val → m ∈ D := by
    have h := (continuous_blocks₂ (n := n) (B := B)).matrix_submatrix f f
    exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.image (h.prodMk (MulOpposite.continuous_op.comp (h.comp continuous_inv)))),
      fun g hg m e e' => ⟨g, hg, Prod.ext e (congrArg MulOpposite.op e')⟩⟩
  obtain ⟨D₁, c₁, h₁⟩ := key .inl
  obtain ⟨D₂, c₂, h₂⟩ := key .inr
  have u : Continuous (radicalCoordinates (n := n) (B := B) b) := continuous_pi fun i => by cases b <;> exact continuous_blocks₂.matrix_elem _ _
  refine ⟨_, _, (c.prod (c₁.prod c₂)).image (u.comp (continuous_fst.mul (continuous_levi.comp continuous_snd).inv)), c₁.prod c₂, fun w m h => ?_⟩
  have hm : m ∈ D₁ ×ˢ D₂ := ⟨h₁ _ h _ (blocks_rad_mul_levi_diagonal w m).1 (by rw [par_inv]; exact (blocks_rad_mul_levi_diagonal _ _).1), h₂ _ h _ (blocks_rad_mul_levi_diagonal w m).2 (by rw [par_inv]; exact (blocks_rad_mul_levi_diagonal _ _).2)⟩
  exact ⟨⟨(_, m), ⟨h, hm⟩, by simp⟩, hm⟩
end Top

variable [Field K] [NumberField K] (T : Set (Pl K)) (X : Side p K)

def pm : LeviBlockGroup n (Af K) →* LeviBlockGroup n (Af K) := (part T).prodMap (part T)
theorem partPair_apply (m : LeviBlockGroup n (Af K)) : pm T m = (part T m.1, part T m.2) := rfl
theorem part_levi_eq_levi_partPair (m : LeviBlockGroup n (Af K)) : part T (levi m) = levi (pm T m) := part_levi ..

theorem emb_par (w : Fin n → K) (m : LeviBlockGroup n K) : X.emb (rad b w * levi m) = X.cell b (algebraMap K _ ∘ w) (m.map X.emb X.emb) := by
  change X.nat (GeneralLinearGroup.map _ _) = _
  rw [map_mul, map_mul, map_rad, map_levi, nat_levi]; rfl

theorem cell_mul (w w' : Fin n → Af K) (m m' : LeviBlockGroup n (Af K)) :
    X.cell b w m * X.cell b w' m' = X.cell b (w + (ad b (m.map X.nat X.nat)).val *ᵥ w') (m * m') := (LeftInverse.injective X.nat_nat) <| by
  simp only [Side.cell, X.nat.map_mul, X.nat_nat, nat_levi, par_mul, Prod.map, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]

theorem emb_mul_cell (w : Fin n → K) (m : LeviBlockGroup n K) (w' m') : X.emb (rad b w * levi m) * X.cell b w' m' =
    X.cell b (algebraMap K _ ∘ w + (rat (ad b m)).val *ᵥ w') (m.map X.emb X.emb * m') := by
  rw [emb_par, cell_mul, rat, map_ad]
  simp only [Prod.map, Side.emb, MonoidHom.comp_apply, X.nat_nat]; rfl

theorem split_rat (w : Fin n → K) (m : LeviBlockGroup n K) (w') :
    split b (rat (rad b w * levi m) * rad b w') = (algebraMap K _ ∘ w + (rat (ad b m)).val *ᵥ w', m.map rat rat) := by
  simp only [rat]
  rw [map_mul, map_rad, map_levi, mul_assoc, levi_rad, ← mul_assoc, ← rad_add, split_eq, map_ad]; rfl

variable {T} {J : Type}
theorem mem_supportedOnPlaces {w : J → Af K} : w ∈ supportedOnPlaces J T ↔ idem T • w = w := ⟨by rintro ⟨w, rfl⟩; simp [smul_smul, idem_mul], fun h => ⟨w, h⟩⟩
theorem val_toPl_eq_idem_smul (w : J → Af K) : (toSupportedOnPlaces T w).1 = idem T • w := rfl
@[simp] theorem toPl_val_eq_self (w : supportedOnPlaces J T) : toSupportedOnPlaces T w.1 = w := Subtype.ext (mem_supportedOnPlaces.1 w.2)
theorem continuous_toPl_supportedOnPlaces : Continuous (toSupportedOnPlaces (J := J) T) := (continuous_const_smul (idem T)).subtype_mk _
theorem denseRange_toPl_algebraMap [Fintype J] : DenseRange fun w : J → K => toSupportedOnPlaces T (algebraMap K _ ∘ w) :=
  (Surjective.denseRange (f := toSupportedOnPlaces (J := J) T) fun w => ⟨_, toPl_val_eq_self w⟩).comp ArtinSoluble.Z.K.Ad.dense_diag continuous_toPl_supportedOnPlaces

end ArtinAllFields.Cx.Blk
