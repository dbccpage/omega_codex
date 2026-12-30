import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.BigCell
noncomputable section
open scoped Classical Kronecker
open Matrix Function
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
export ArtinAllFields.Cx.Blk (mem_supportedOnPlaces val_toPl_eq_idem_smul toPl_val_eq_self continuous_toPl_supportedOnPlaces denseRange_toPl_algebraMap)
export ArtinAllFields.Cx.End (sg part_ext)
attribute [-simp] coe_units_inv
variable {p n n' : ℕ} {K B B' : Type} [CommRing B] [CommRing B'] {b : Bool}

def bl (g : GL (Fin (n + n')) B) : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') B := blk.symm g.val
theorem toBlockMatrix_apply (g : GL (Fin (n + n')) B) (i j) : bl g i j = g.val (finSumFinEquiv i) (finSumFinEquiv j) := rfl
theorem toBlockMatrix_injective : Injective (bl (n := n) (n' := n') (B := B)) := blk.symm.injective.comp Units.val_injective
@[simp] theorem toBlockMatrix_mul (g g' : GL (Fin (n + n')) B) : bl (g * g') = bl g * bl g' := map_mul blk.symm _ _
@[simp] theorem toBlockMatrix_levi (m : LeviGroup n n' B) : bl (levi m) = fromBlocks m.1.val 0 0 m.2.val := blk.symm_apply_apply _
@[simp] theorem toBlockMatrix_unipotentRadical (w : Fin n × Fin n' → B) : bl (rad b w) = if b then fromBlocks 1 (mat w) 0 1 else fromBlocks 1 0 (mat w)ᵀ 1 :=
  blk.symm_apply_apply _
@[simp] theorem toBlockMatrix_map (f : B →+* B') (g : GL (Fin (n + n')) B) : bl (GeneralLinearGroup.map f g) = (bl g).map f := rfl

variable (b) in
def radicalCoordinate (g : GL (Fin (n + n')) B) (i : Fin n × Fin n') : B := if b then bl g (.inl i.1) (.inr i.2) else bl g (.inr i.2) (.inl i.1)
@[simp] theorem unrad_rad (w : Fin n × Fin n' → B) : radicalCoordinate b (rad b w) = w := by ext; cases b <;> simp [radicalCoordinate]

section
variable (b) (w w' : Fin n × Fin n' → B) (m : LeviGroup n n' B)
theorem rad_true : rad true w = ArtinAllFields.EF.Op.rad (mat w) := Units.ext rfl
theorem rad_add : rad b (w + w') = rad b w * rad b w' := Units.ext (radMat_mul b w w').symm
@[simp] theorem rad_zero : rad b (0 : Fin n × Fin n' → B) = 1 := Units.ext (radMat_zero b)
theorem rad_neg : rad b (-w) = (rad b w)⁻¹ := Units.ext rfl
theorem rad_injective : Injective (rad b : (Fin n × Fin n' → B) → _) := LeftInverse.injective unrad_rad
theorem map_rad (f : B →+* B') : (rad b w).map f = rad b (f ∘ w) := toBlockMatrix_injective <| by cases b <;> simp [fromBlocks_map] <;> rfl
theorem map_levi (f : B →+* B') : (levi m).map f = levi (m.1.map f, m.2.map f) := toBlockMatrix_injective <| by simp [fromBlocks_map]
theorem bl_invT_eq_transpose (g : GL (Fin (n + n')) B) : bl (inverseTranspose₇ g) = (bl g⁻¹)ᵀ := rfl
theorem inverseTranspose_levi : inverseTranspose₇ (levi m) = levi (inverseTranspose₇ m.1, inverseTranspose₇ m.2) := toBlockMatrix_injective <| by rw [bl_invT_eq_transpose, ← map_inv, toBlockMatrix_levi, toBlockMatrix_levi, fromBlocks_transpose]; rfl
theorem inverseTranspose_unipotentRadical : inverseTranspose₇ (rad b w) = rad (!b) (-w) := toBlockMatrix_injective <| by rw [bl_invT_eq_transpose, ← rad_neg]; cases b <;> simp [fromBlocks_transpose]
theorem det_eq_det_toBlockMatrix (g : GL (Fin (n + n')) B) : g.val.det = (bl g).det := (det_submatrix_equiv_self finSumFinEquiv _).symm
theorem det_levi : (levi m).det = m.1.det * m.2.det := by ext; simp [det_eq_det_toBlockMatrix]
@[simp] theorem det_rad : (rad b w).det = 1 := by ext; cases b <;> simp [det_eq_det_toBlockMatrix]

def ad : LeviGroup n n' B →* GL (Fin n × Fin n') B := MonoidHom.toHomUnits
  ⟨⟨fun m => if b then m.1.val ⊗ₖ m.2⁻¹.valᵀ else m.1⁻¹.valᵀ ⊗ₖ m.2.val, by simp⟩, fun _ _ => by cases b <;> simp [mul_kronecker_mul]⟩
variable {b}
theorem val_ad : (ad b m).val = if b then m.1.val ⊗ₖ m.2⁻¹.valᵀ else m.1⁻¹.valᵀ ⊗ₖ m.2.val := rfl
end

theorem map_ad (f : B →+* B') (m : LeviGroup n n' B) : GeneralLinearGroup.map f (ad b m) = ad b (m.map (GeneralLinearGroup.map f) (GeneralLinearGroup.map f)) := by
  ext i j; cases b <;> exact map_mul f _ _

theorem det_ad (m : LeviGroup n n' B) : (ad b m).det = if b then (m.2.det ^ n / m.1.det ^ n')⁻¹ else m.2.det ^ n / m.1.det ^ n' := by
  rw [div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow, ← inv_pow, ← map_inv, ← map_inv]
  ext; cases b <;> simp [val_ad, -map_inv, det_kronecker, mul_comm]

theorem levi_rad (m : LeviGroup n n' B) (w : Fin n × Fin n' → B) : levi m * rad b w = rad b ((ad b m).val *ᵥ w) * levi m := toBlockMatrix_injective <| by
  have k (A : Matrix (Fin n) (Fin n) B) (D : Matrix (Fin n') (Fin n') B) : mat (A ⊗ₖ D *ᵥ w) = A * mat w * Dᵀ := by
    ext i j; simp [mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_right_comm]
  cases b <;> simp [fromBlocks_multiply, val_ad, k, Matrix.mul_assoc]

theorem par_mul (w w' : Fin n × Fin n' → B) (m m' : LeviGroup n n' B) : rad b w * levi m * (rad b w' * levi m') = rad b (w + (ad b m).val *ᵥ w') * levi (m * m') := by
  rw [mul_assoc, ← mul_assoc (levi m), levi_rad]; simp only [rad_add, map_mul, mul_assoc]

theorem par_inv (w : Fin n × Fin n' → B) (m : LeviGroup n n' B) : (rad b w * levi m)⁻¹ = rad b ((ad b m⁻¹).val *ᵥ -w) * levi m⁻¹ := by
  rw [← levi_rad, rad_neg, map_inv, _root_.mul_inv_rev]

theorem diagonalBlocks_radical_mul_levi (w : Fin n × Fin n' → B) (m : LeviGroup n n' B) : (bl (rad b w * levi m)).toBlocks₁₁ = m.1.val ∧ (bl (rad b w * levi m)).toBlocks₂₂ = m.2.val := by
  cases b <;> simp [fromBlocks_multiply]

theorem par_inj {w w' : Fin n × Fin n' → B} {m m' : LeviGroup n n' B} (e : rad b w * levi m = rad b w' * levi m') : w = w' ∧ m = m' := by
  have h := diagonalBlocks_radical_mul_levi (b := b) w m
  rw [e, (diagonalBlocks_radical_mul_levi _ _).1, (diagonalBlocks_radical_mul_levi _ _).2] at h
  obtain rfl : m' = m := Prod.ext (Units.ext h.1) (Units.ext h.2)
  exact ⟨rad_injective b (mul_right_cancel e), rfl⟩

@[simp] theorem split_eq (w : Fin n × Fin n' → B) (m : LeviGroup n n' B) : split b (rad b w * levi m) = (w, m) :=
  have h := par_inj (Classical.epsilon_spec (p := fun x : _ × LeviGroup n n' B => rad b w * levi m = rad b x.1 * levi x.2) ⟨(w, m), rfl⟩).symm
  Prod.ext h.1 h.2
@[simp] theorem split_rad (w : Fin n × Fin n' → B) : split b (rad b w) = (w, 1) := by simpa using split_eq (b := b) w 1
@[simp] theorem split_levi (m : LeviGroup n n' B) : split b (levi m) = (0, m) := by simpa using split_eq (b := b) 0 m

theorem toBlockMatrix_lower_mul_levi_mul_upper (w y : Fin n × Fin n' → B) (m : LeviGroup n n' B) : bl (rad false w * levi m * rad true y) =
    fromBlocks m.1.val (m.1.val * mat y) ((mat w)ᵀ * m.1.val) ((mat w)ᵀ * m.1.val * mat y + m.2.val) := by simp [fromBlocks_multiply]

theorem lower_mul_levi_mul_upper_unique {w w' y : Fin n × Fin n' → B} {m m' : LeviGroup n n' B} (e : rad false w * levi m * rad true y = rad false w' * levi m') : y = 0 ∧ w = w' ∧ m = m' := by
  obtain rfl : y = 0 := by simpa [fromBlocks_multiply, ← Matrix.mul_assoc] using congr(m.1⁻¹.val * (bl $e).toBlocks₁₂)
  rw [rad_zero, mul_one] at e
  exact ⟨rfl, par_inj e⟩

theorem exists_block_lu_decomposition {g : GL (Fin (n + n')) B} (h : IsUnit (bl g).toBlocks₁₁) : ∃ w m y, g = rad false w * levi m * rad true y := by
  obtain ⟨A, hA⟩ := h
  have u : IsUnit (bl g) := g.isUnit.map blk.symm
  let := A.invertible
  rw [← fromBlocks_toBlocks (bl g), ← hA, isUnit_fromBlocks_iff_of_invertible₁₁, invOf_units] at u
  refine ⟨mat.symm ((bl g).toBlocks₂₁ * A⁻¹.val)ᵀ, (A, u.unit), mat.symm (A⁻¹.val * (bl g).toBlocks₁₂), toBlockMatrix_injective ((fromBlocks_toBlocks _).symm.trans ?_)⟩
  rw [toBlockMatrix_lower_mul_levi_mul_upper, mat.apply_symm_apply, mat.apply_symm_apply, transpose_transpose, Matrix.mul_assoc _ _ A.val]
  simp [← Matrix.mul_assoc, ← hA]

theorem exists_rad_levi_iff {γ : GL (Fin (n + n')) B} : (∃ w m, γ = rad b w * levi m) ↔ if b then (bl γ).toBlocks₂₁ = 0 else (bl γ).toBlocks₁₂ = 0 := by
  refine ⟨by rintro ⟨w, m, rfl⟩; cases b <;> simp [fromBlocks_multiply], fun h => ?_⟩
  have u : IsUnit (bl γ) := γ.isUnit.map blk.symm
  rw [← fromBlocks_toBlocks (bl γ)] at u
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> simp only [h, isUnit_fromBlocks_zero₂₁, isUnit_fromBlocks_zero₁₂] at u <;>
    obtain ⟨w, m, y, rfl⟩ := exists_block_lu_decomposition u.1 <;> rw [toBlockMatrix_lower_mul_levi_mul_upper] at h
  · obtain rfl : y = 0 := by simpa [← Matrix.mul_assoc] using congr(m.1⁻¹.val * $h)
    exact ⟨w, m, by simp⟩
  · obtain rfl : w = 0 := by simpa [Matrix.mul_assoc] using congr($h * m.1⁻¹.val)
    exact ⟨_, m, by rw [rad_zero, one_mul, levi_rad]⟩

def sp : (Fin (n + n') → B) ≃ₗ[B] (Fin n → B) × (Fin n' → B) := (LinearEquiv.funCongrLeft B B finSumFinEquiv).trans (.sumArrowLequivProdArrow _ _ B B)

theorem sp_mulVec_eq_toBlocks (g : GL (Fin (n + n')) B) (x) : sp (g.val *ᵥ x) =
    ((bl g).toBlocks₁₁ *ᵥ (sp x).1 + (bl g).toBlocks₁₂ *ᵥ (sp x).2, (bl g).toBlocks₂₁ *ᵥ (sp x).1 + (bl g).toBlocks₂₂ *ᵥ (sp x).2) := by
  ext i <;> exact Fin.sum_univ_add fun j => g.val _ j * x j

section Top
variable [TopologicalSpace B]
theorem continuous_toBlockMatrix : Continuous (bl (n := n) (n' := n') (B := B)) := Units.continuous_val.matrix_submatrix _ _

variable [IsTopologicalRing B]

@[fun_prop] theorem continuous_levi : Continuous (levi : LeviGroup n n' B → _) := continuous_of_val <|
  (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_fst) continuous_const continuous_const
    (Units.continuous_val.comp continuous_snd)).matrix_submatrix _ _

@[fun_prop] theorem continuous_rad (b) : Continuous (rad b : (Fin n × Fin n' → B) → _) := by
  have c : Continuous fun w : Fin n × Fin n' → B => mat w := continuous_matrix fun _ _ => continuous_apply _
  have : Continuous (radMat b : (Fin n × Fin n' → B) → _) := Continuous.matrix_submatrix (by
    cases b
    exacts [.matrix_fromBlocks continuous_const continuous_const c.matrix_transpose continuous_const,
      .matrix_fromBlocks continuous_const c continuous_const continuous_const]) finSumFinEquiv.symm finSumFinEquiv.symm
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩

variable (b) in
theorem par_proper [T2Space B] {C : Set (GL (Fin (n + n')) B)} (c : IsCompact C) :
    ∃ C₁ C₂, IsCompact C₁ ∧ IsCompact C₂ ∧ ∀ w m, rad b w * levi m ∈ C → w ∈ C₁ ∧ m ∈ C₂ := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin n') : ∃ D : Set (GL (Fin k) B), IsCompact D ∧
      ∀ g ∈ C, ∀ m : GL (Fin k) B, (bl g).submatrix f f = m.val → (bl g⁻¹).submatrix f f = m⁻¹.val → m ∈ D := by
    have h := (continuous_toBlockMatrix (n := n) (n' := n') (B := B)).matrix_submatrix f f
    exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.image (h.prodMk (MulOpposite.continuous_op.comp (h.comp continuous_inv)))),
      fun g hg m e e' => ⟨g, hg, Prod.ext e (congrArg MulOpposite.op e')⟩⟩
  obtain ⟨D₁, c₁, h₁⟩ := key .inl
  obtain ⟨D₂, c₂, h₂⟩ := key .inr
  have u : Continuous (radicalCoordinate (n := n) (n' := n') (B := B) b) := continuous_pi fun i => by cases b <;> exact continuous_toBlockMatrix.matrix_elem _ _
  refine ⟨_, _, (c.prod (c₁.prod c₂)).image (u.comp (continuous_fst.mul (continuous_levi.comp continuous_snd).inv)), c₁.prod c₂, fun w m h => ?_⟩
  have hm : m ∈ D₁ ×ˢ D₂ := ⟨h₁ _ h _ (diagonalBlocks_radical_mul_levi w m).1 (by rw [par_inv]; exact (diagonalBlocks_radical_mul_levi _ _).1), h₂ _ h _ (diagonalBlocks_radical_mul_levi w m).2 (by rw [par_inv]; exact (diagonalBlocks_radical_mul_levi _ _).2)⟩
  exact ⟨⟨(_, m), ⟨h, hm⟩, by simp⟩, hm⟩
end Top

variable [Field K] (b)

theorem mem_endSub {x : Fin (n + n') → K} : x ∈ endSub n n' K b ↔ if b then (sp x).2 = 0 else (sp x).1 = 0 := by
  change (∀ i : Fin (n + n'), i.1 ∉ endType n n' b → x i = 0) ↔ _
  rw [Fin.forall_fin_add]
  cases b <;> simp [endType, sp, funext_iff, (Fin.is_lt _).not_ge]

theorem mem_par {F : CoordSubspace K n} {γ : GeneralLinearOver K n} : γ ∈ par F ↔ ∀ x ∈ F, γ.val *ᵥ x ∈ F :=
  ⟨fun h => Submodule.map_le_iff_le_comap.1 (le_of_eq h), fun h => Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 h)
    (Submodule.equivMapOfInjective γ.val.mulVecLin (mulVec_injective_of_isUnit γ.isUnit) F).finrank_eq.symm⟩

theorem mem_par_end {γ : GeneralLinearOver K (n + n')} : γ ∈ par (endSub n n' K b) ↔ ∃ w m, γ = rad b w * levi m := by
  rw [exists_rad_levi_iff, mem_par, sp.symm.surjective.forall]
  cases b <;> simp [mem_endSub, sp_mulVec_eq_toBlocks, ext_iff_mulVec (B := 0)]
  rw [forall_comm]; simp

theorem rad_mem_par (w : Fin n × Fin n' → K) : rad b w ∈ par (endSub n n' K b) := (mem_par_end b).2 ⟨w, 1, by simp⟩
theorem levi_mem_par (m : GeneralLinearOver K n × GeneralLinearOver K n') : levi m ∈ par (endSub n n' K b) := (mem_par_end b).2 ⟨0, m, by simp⟩

theorem split_spec {b} {γ : GeneralLinearOver K (n + n')} (h : γ ∈ par (endSub n n' K b)) : rad b (split b γ).1 * levi (split b γ).2 = γ := by
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h; simp

theorem split_mul_snd {b} {γ δ : GeneralLinearOver K (n + n')} (h : γ ∈ par (endSub n n' K b)) (h' : δ ∈ par (endSub n n' K b)) :
    (split b (γ * δ)).2 = (split b γ).2 * (split b δ).2 := by
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h
  obtain ⟨w', m', rfl⟩ := (mem_par_end b).1 h'
  simp only [par_mul, split_eq]

variable [NumberField K] (T : Set (Pl K)) (X : Side p K) (v : Pl K) {S : Set (Pl K)}

section adelic
variable (w : Fin n × Fin n' → Af K) (m : GA K n × GA K n')

@[simp] theorem localComponent_levi : evG v (levi m) = levi (evG v m.1, evG v m.2) := map_levi ..
@[simp] theorem localComponent_unipotentRadical : evG v (rad b w) = rad b (ev v ∘ w) := map_rad ..

theorem ev_idem_smul : ev v ∘ (idem T • w) = if v ∈ T then ev v ∘ w else 0 := by
  split_ifs with h <;> funext i <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem part_levi : part T (levi m) = levi (part T m.1, part T m.2) := ga_ext fun v => by by_cases v ∈ T <;> simp [*, Prod.mk_one_one]
theorem part_rad : part T (rad b w) = rad b (idem T • w) := ga_ext fun v => by by_cases v ∈ T <;> simp [*, ev_idem_smul]
theorem nat_levi : X.nat (levi m) = levi (X.nat m.1, X.nat m.2) := ga_ext fun v => by by_cases v ∈ X.P <;> simp [*, inverseTranspose_levi]

theorem nat_rad : X.nat (rad b w) = part X.P (rad (!b) (-w)) * part X.Pᶜ (rad b w) :=
  ga_ext fun v => by by_cases v ∈ X.P <;> simp [*, inverseTranspose_unipotentRadical, rad_neg]

theorem rat_levi (m : GeneralLinearOver K n × GeneralLinearOver K n') : rat (levi m) = levi (rat m.1, rat m.2) := map_levi ..
theorem rat_rad (w : Fin n × Fin n' → K) : rat (rad b w) = rad b (algebraMap K (Af K) ∘ w) := map_rad ..
theorem emb_levi (m : GeneralLinearOver K n × GeneralLinearOver K n') : X.emb (levi m) = levi (X.emb m.1, X.emb m.2) := by simp [Side.emb, rat_levi, nat_levi]
theorem emb_rad (w : Fin n × Fin n' → K) : X.emb (rad b w) = X.nat (rad b (algebraMap K (Af K) ∘ w)) := congrArg X.nat (rat_rad b w)
theorem cls_levi : X.cls (levi m) = X.cls m.1 * X.cls m.2 := by simp [Side.cls, nat_levi, det_levi]
@[simp] theorem cls_rad : X.cls (rad b w) = 1 := idele_ext fun v => by simp
end adelic

variable {b}

def rationalToAdelicGLProd : GL (Fin n × Fin n') K →* GL (Fin n × Fin n') (Af K) := GeneralLinearGroup.map (algebraMap K _)

theorem leviPart_apply (m : LeviGroup n n' (Af K)) : pm T m = (part T m.1, part T m.2) := rfl
theorem part_levi_eq_levi_leviPart (m : LeviGroup n n' (Af K)) : part T (levi m) = levi (pm T m) := part_levi ..

theorem emb_par (w : Fin n × Fin n' → K) (m : LeviGroup n n' K) : X.emb (rad b w * levi m) = cell X b (algebraMap K _ ∘ w) (m.map X.emb X.emb) := by
  change X.nat (GeneralLinearGroup.map _ _) = _
  rw [map_mul, map_mul, map_rad, map_levi, nat_levi]; rfl

theorem cell_mul (w w' : Fin n × Fin n' → Af K) (m m' : LeviGroup n n' (Af K)) :
    cell X b w m * cell X b w' m' = cell X b (w + (ad b (m.map X.nat X.nat)).val *ᵥ w') (m * m') := (LeftInverse.injective X.nat_nat) <| by
  simp only [cell, X.nat.map_mul, X.nat_nat, nat_levi, par_mul, Prod.map, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]

theorem emb_mul_cell (w : Fin n × Fin n' → K) (m : LeviGroup n n' K) (w' m') : X.emb (rad b w * levi m) * cell X b w' m' =
    cell X b (algebraMap K _ ∘ w + (rationalToAdelicGLProd (ad b m)).val *ᵥ w') (m.map X.emb X.emb * m') := by
  rw [emb_par, cell_mul, rationalToAdelicGLProd, map_ad]
  simp only [Prod.map, Side.emb, MonoidHom.comp_apply, X.nat_nat]; rfl

theorem split_rat (w : Fin n × Fin n' → K) (m : LeviGroup n n' K) (w') :
    split b (rat (rad b w * levi m) * rad b w') = (algebraMap K _ ∘ w + (rationalToAdelicGLProd (ad b m)).val *ᵥ w', m.map rat rat) := by
  simp only [rat, rationalToAdelicGLProd]
  rw [map_mul, map_rad, map_levi, mul_assoc, levi_rad, ← mul_assoc, ← rad_add, split_eq, map_ad]; rfl

theorem continuous_leviPart₄ : Continuous (pm (n := n) (n' := n') T) := (continuous_part T).prodMap (continuous_part T)

def nu (S : Set (Pl K)) (b : Bool) (w : Fin n × Fin n' → Af K) : GA K (n + n') := mix S (rad false (sg K b • w), rad b w)

theorem nu_add (w w' : Fin n × Fin n' → Af K) : nu S b (w + w') = nu S b w * nu S b w' := by simp only [nu, ← map_mul, smul_add, rad_add, Prod.mk_mul_mk]
theorem part_nu (w : Fin n × Fin n' → Af K) : part S (nu S b w) = part S (rad false (sg K b • w)) := by simp [nu, mix_eq, part_part]
theorem compl_nu (w : Fin n × Fin n' → Af K) : part Sᶜ (nu S b w) = part Sᶜ (rad b w) := by simp [nu, mix_eq, part_part]
@[fun_prop] theorem continuous_nu : Continuous (nu (n := n) (n' := n') S b) := by unfold nu; fun_prop

theorem localComponent_nu_eq_ite (w : Fin n × Fin n' → Af K) : evG v (nu S b w) = if v ∈ S then evG v (rad false (sg K b • w)) else evG v (rad b w) := evalGL_mix ..

variable {X} [Fact p.Prime] {v}

theorem nat_rad_eq (lev : IsLev p S) (w : Fin n × Fin n' → Af K) :
    X.nat (rad b w) = nu S b (idem (X.cellPlaces S b) • w) * part S (rad true (-sg K b • idem (X.cellPlaces S b)ᶜ • w)) := ga_ext fun v => by
  have le : v ∈ X.P → v ∈ S := fun h => lev.wild (X.nonempty.2.le h)
  rw [nat_rad]
  cases b <;> by_cases h : v ∈ X.P <;> by_cases k : v ∈ S <;> simp [localComponent_nu_eq_ite, sg, rad_neg, ← part_rad, -localComponent_unipotentRadical, Side.cellPlaces, h, k] at le ⊢

theorem cell_eq (lev : IsLev p S) {w} (h : w ∈ supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) (m) : cell X b w m = nu S b w * levi m := by
  obtain ⟨w, rfl⟩ := h
  simp [cell, nat_rad_eq lev, smul_smul, idem_mul]

theorem nu_idem (T : Set (Pl K)) (w : Fin n × Fin n' → Af K) : nu S b (idem T • w) = part T (nu S b w) := by
  simp only [nu, smul_comm (sg K b) (idem T), ← part_rad, mix_eq, map_mul, part_part, Set.inter_comm]

theorem mem_cellPlaces (lev : IsLev p S) : v ∈ X.cellPlaces S b ↔ (v ∈ S → (v ∈ X.P ↔ b)) := by
  have le : v ∈ X.P → v ∈ S := fun h => lev.wild (X.nonempty.2.le h)
  cases b <;> simp [Side.cellPlaces] <;> tauto

end ArtinAllFields.EF.Sh.Face
