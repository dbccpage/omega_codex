import Gln.ArtinConjecture.AllFields.EveryField.Operators.FaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
variable {K B B' : Type} {p a b N : ℕ} [Field K] [CommRing B] [CommRing B']

section
variable (l l' : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (w w' : Matrix (Fin a) (Fin b) B) (g g' : GL (Fin a) B × GL (Fin b) B) (i i' : Fin a) (j j' : Fin b)
@[simp] theorem tri_cc : tri l w (i.castAdd b) (i'.castAdd b) = l.1 i i' := by simp [tri, blk]
@[simp] theorem tri_castAdd_natAdd : tri l w (i.castAdd b) (j.natAdd a) = w i j := by simp [tri, blk]
@[simp] theorem tri_natAdd_castAdd : tri l w (j.natAdd a) (i.castAdd b) = 0 := by simp [tri, blk]
@[simp] theorem tri_nn : tri l w (j.natAdd a) (j'.natAdd a) = l.2 j j' := by simp [tri, blk]

scoped macro "blockwise" : tactic => `(tactic| refine Matrix.ext (Fin.addCases (fun _ => Fin.addCases (fun _ => ?_) fun _ => ?_) fun _ => Fin.addCases (fun _ => ?_) fun _ => ?_))

def unblock (y : SquareMatrix₁₃ (a + b) B) : (SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) × Matrix (Fin a) (Fin b) B :=
  ((y.submatrix (.castAdd b) (.castAdd b), y.submatrix (.natAdd a) (.natAdd a)), (y + yᵀ).submatrix (.castAdd b) (.natAdd a))

@[simp] theorem unblock_tri : unblock (tri l w) = (l, w) := by ext <;> simp [unblock]
theorem tri_inj {l l' : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B} {w w'} : tri l w = tri l' w' ↔ l = l' ∧ w = w' := ⟨fun h => by simpa using congrArg unblock h, by simp +contextual⟩
theorem tri_add : tri l w + tri l' w' = tri (l + l') (w + w') := by blockwise <;> simp
theorem smul_tri {R : Type} [SMulZeroClass R B] (r : R) : r • tri l w = tri (r • l) (r • w) := by blockwise <;> simp
@[simp] theorem tri_zero : tri (0 : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) 0 = 0 := by blockwise <;> simp
theorem map_tri (f : B →+* B') : (tri l w).map f = tri (l.1.map f, l.2.map f) (w.map f) := by blockwise <;> simp
theorem det_tri : (tri l w).det = l.1.det * l.2.det := by simp [tri, blk]
theorem tri_mulVec (x) : (tri l w *ᵥ x) ∘ Fin.castAdd b = l.1 *ᵥ x ∘ Fin.castAdd b + w *ᵥ x ∘ Fin.natAdd a ∧ (tri l w *ᵥ x) ∘ Fin.natAdd a = l.2 *ᵥ x ∘ Fin.natAdd a := by
  constructor <;> ext <;> simp [mulVec, dotProduct, Fin.sum_univ_add]
theorem eq_tri {y : SquareMatrix₁₃ (a + b) B} (h : ∀ i j, y (.natAdd a j) (.castAdd b i) = 0) : y = tri (unblock y).1 (unblock y).2 := by blockwise <;> simp [unblock, h]

def ad : Matrix (Fin a) (Fin b) B →ₗ[B] Matrix (Fin a) (Fin b) B := ⟨⟨(g.1.val * · * g.2⁻¹.val), by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
theorem ad_apply : ad g w = g.1.val * w * g.2⁻¹.val := rfl
@[simp] theorem ad_one : ad 1 w = w := by simp [ad_apply]
theorem ad_mul : ad (g * g') w = ad g (ad g' w) := by simp [ad_apply, Matrix.mul_assoc, -coe_units_inv]

theorem val_rad : (Op.rad w).val = tri 1 w := rfl
theorem val_levi : (Op.levi g).val = tri (g.1.val, g.2.val) 0 := rfl
theorem rad_add : Op.rad (w + w') = Op.rad w * Op.rad w' := Units.ext (by simp [val_rad, tri_mul, add_comm])
@[simp] theorem rad_zero : Op.rad (0 : Matrix (Fin a) (Fin b) B) = 1 := Units.ext tri_one
theorem rad_inv : (Op.rad w)⁻¹ = Op.rad (-w) := Units.ext rfl
theorem val_par : (Op.rad w * Op.levi g).val = tri (g.1.val, g.2.val) (w * g.2.val) := by simp [val_rad, val_levi, tri_mul]
theorem par_mul : Op.rad w * Op.levi g * (Op.rad w' * Op.levi g') = Op.rad (w + ad g w') * Op.levi (g * g') := Units.ext <| by
  rw [Units.val_mul]; simp only [val_par]; simp [tri_mul, ad_apply, Matrix.add_mul, Matrix.mul_assoc, add_comm, -coe_units_inv]
theorem det_par : (Op.rad w * Op.levi g).det = g.1.det * g.2.det := Units.ext <| by rw [GeneralLinearGroup.val_det_apply, val_par, det_tri]; rfl
@[simp] theorem parts_eq : parts (Op.rad w * Op.levi g) = (w, g) := by
  have h : _ = Op.rad (parts _).1 * Op.levi (parts _).2 := Classical.epsilon_spec (p := fun x : _ × _ => Op.rad w * Op.levi g = Op.rad x.1 * Op.levi x.2) ⟨(w, g), rfl⟩
  generalize parts (Op.rad w * Op.levi g) = x at h
  have k := congrArg Units.val h
  simp only [val_par, tri_inj, Prod.mk.injEq, Units.val_inj, ← Prod.ext_iff] at k
  rw [k.1, mul_left_inj] at h
  rw [k.1, (tri_inj.1 (congrArg Units.val h)).2]
@[simp] theorem parts_rad : parts (Op.rad w) = (w, 1) := by simpa using parts_eq w 1
@[simp] theorem parts_one : parts (1 : GL (Fin (a + b)) B) = (0, 1) := by rw [← rad_zero, parts_rad]

variable [TopologicalSpace B] [IsTopologicalRing B] {Y : Type} [TopologicalSpace Y]
@[fun_prop] theorem continuous_tri {l : Y → SquareMatrix₁₃ a B × SquareMatrix₁₃ b B} {w : Y → _} (h : Continuous l) (k : Continuous w) : Continuous fun y => tri (l y) (w y) :=
  (h.fst.matrix_fromBlocks k continuous_const h.snd).matrix_reindex _ _
@[fun_prop] theorem continuous_unblock : Continuous (unblock (a := a) (b := b) (B := B)) := by unfold unblock; fun_prop
@[fun_prop] theorem continuous_ad {g : Y → GL (Fin a) B × GL (Fin b) B} {w : Y → _} (h : Continuous g) (k : Continuous w) : Continuous fun y => ad (g y) (w y) :=
  ((Units.continuous_val.comp h.fst).matrix_mul k).matrix_mul (Units.continuous_coe_inv.comp h.snd)
def affHomeo : Matrix (Fin a) (Fin b) B ≃ₜ Matrix (Fin a) (Fin b) B :=
  .trans ⟨⟨ad g, ad g⁻¹, fun _ => by simp [← ad_mul], fun _ => by simp [← ad_mul]⟩, continuous_ad continuous_const continuous_id, continuous_ad continuous_const continuous_id⟩ (.addLeft w)
theorem isClosedEmbedding_tri [T2Space B] : Topology.IsClosedEmbedding (uncurry (tri (a := a) (b := b) (B := B))) :=
  LeftInverse.isClosedEmbedding (f := unblock) (fun _ => unblock_tri ..) continuous_unblock (continuous_tri continuous_fst continuous_snd)
end

theorem mem_std {x} : x ∈ std K a b ↔ x ∘ Fin.natAdd a = 0 := .rfl
theorem mem_parab_std {y} : y ∈ parab (std K a b, std K a b) ↔ ∃ l w, y = tri l w := by
  refine ⟨fun h => ⟨_, _, eq_tri fun i j => ?_⟩, ?_⟩
  · simpa using congrFun (mem_std.1 (h (Pi.single (i.castAdd b) 1) (mem_std.2 (funext fun j => Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega) _)))) j
  · rintro ⟨l, w, rfl⟩ x h
    rw [mem_std, (tri_mulVec ..).2, mem_std.1 h, mulVec_zero]

variable [NumberField K]
theorem mem_par_std {γ : GeneralLinearOver K (a + b)} : γ ∈ par (std K a b) ↔ γ ∈ parSet K a b := by
  refine (Lc.mem_par.trans mem_parab_std).trans ⟨fun ⟨l, w, h⟩ => ?_, fun ⟨w, g, h⟩ => ⟨_, _, h ▸ val_par w g⟩⟩
  have u := γ.isUnit
  rw [h, isUnit_iff_isUnit_det, det_tri, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at u
  obtain ⟨⟨g, e⟩, g', e'⟩ := u
  exact ⟨w * g'⁻¹.val, (g, g'), Units.ext (by rw [val_par, Matrix.mul_assoc, g'.inv_mul, Matrix.mul_one, e, e', h])⟩
theorem rad_mem (w) : Op.rad w ∈ par (std K a b) := mem_par_std.2 ⟨w, 1, by simp⟩
theorem parts_mul {γ δ} (h : γ ∈ par (std K a b)) (k : δ ∈ par (std K a b)) : (parts (γ * δ)).2 = (parts γ).2 * (parts δ).2 := by
  obtain ⟨w, g, rfl⟩ := mem_par_std.1 h; obtain ⟨w', g', rfl⟩ := mem_par_std.1 k
  simp only [par_mul, parts_eq]
theorem det_parts {γ} (h : γ ∈ par (std K a b)) : γ.det = (parts γ).2.1.det * (parts γ).2.2.det := by
  obtain ⟨w, g, rfl⟩ := mem_par_std.1 h; rw [det_par, parts_eq]
theorem frame_mul {γ} (h : γ ∈ par (std K a b)) (g) : frame (γ * g) = (parts γ).2 * frame g := by
  rw [frame, Lc.toPar_mul h, parts_mul h (Lc.toPar_mem ..), frame]

variable (K a b) in
abbrev PP : Subgroup (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) := (par (std K a b)).prod (par (std K a b))
theorem mem_parabolicPair_iff {γ} : γ ∈ PP K a b ↔ γ ∈ parSet K a b ×ˢ parSet K a b := and_congr mem_par_std mem_par_std

variable (X : Side p K) (γ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) (T : Set (Pl K))
def toParabolicPair : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b) := (toPar (std K a b) γ.1, toPar (std K a b) γ.2)
theorem toPP_mem_PP : toParabolicPair γ ∈ PP K a b := ⟨Lc.toPar_mem .., Lc.toPar_mem ..⟩
def lv₁ : GeneralLinearOver K a × GeneralLinearOver K a := ((parts γ.1).2.1, (parts γ.2).2.1)
def lv₂ : GeneralLinearOver K b × GeneralLinearOver K b := ((parts γ.1).2.2, (parts γ.2).2.2)
def moveLevi : LeviMatrix₄ K a b → LeviMatrix₄ K a b := Prod.map (move .univ (lv₁ γ)) (move .univ (lv₂ γ))
def mvL : LeviMatrix₄ K a b → LeviMatrix₄ K a b := Prod.map (X.mvMat (lv₁ γ)) (X.mvMat (lv₂ γ))
def tp : LeviMatrix₄ K a b →ₗ[Af K] LeviMatrix₄ K a b := ⟨⟨fun l => (l.1ᵀ, l.2ᵀ), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem leviTranspose_apply (l : LeviMatrix₄ K a b) : tp l = (l.1ᵀ, l.2ᵀ) := rfl

section
variable {M M' : Type} [AddCommGroup M] [Module (Af K) M] [AddCommGroup M'] [Module (Af K) M'] (x y z : M)
def sp : M := idem T • x + idem Tᶜ • y
@[simp] theorem splice_self : sp T x x = x := by rw [sp, ← add_smul, idem_add_compl, one_smul]
@[simp] theorem idem_smul_splice : idem T • sp T x y = idem T • x := by simp [sp, smul_smul, idem_mul]
@[simp] theorem idem_sp' : idem Tᶜ • sp T x y = idem Tᶜ • y := by simp [sp, smul_smul, idem_mul]
@[simp] theorem splice_splice_left : sp T (sp T x y) z = sp T x z := by rw [sp, idem_smul_splice, sp]
@[simp] theorem right_stability : sp T x (sp T y z) = sp T x z := by rw [sp, idem_sp', sp]
theorem map_splice (f : M →ₗ[Af K] M') : f (sp T x y) = sp T (f x) (f y) := by simp [sp]
theorem sp_eq : idem T • (x - y) + y = sp T x y := by rw [sp, Lc.idem_compl]; module
theorem splice_mul_splice (x x' : Rad K a b) (y y' : Rad K b N) : sp T x x' * sp T y y' = sp T (x * y) (x' * y') := by
  simp [sp, Matrix.add_mul, Matrix.mul_add, smul_smul, idem_mul]
theorem ev_splice (x y : Rad K a b) (v) : (sp T x y).map (ev v) = if v ∈ T then x.map (ev v) else y.map (ev v) := by
  by_cases v ∈ T <;> simp [sp, Matrix.map_add, Lc.map_idem_smul, *]
end

def radicalOriginMap : LeviMatrix₄ K a b →ₗ[Af K] Rad K a b := ⟨⟨fun l => (parts γ.2).1.map (algebraMap K (Af K)) * l.2 - l.1 * (parts γ.1).1.map (algebraMap K (Af K)),
  fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]⟩, by simp [smul_sub]⟩
def org (l : LeviMatrix₄ K a b) : Rad K a b := sp X.P (radicalOriginMap γ.swap (tp l)) (radicalOriginMap γ l)
def lin : GA K a × GA K b := (mix X.P (rat (lv₁ γ).1, rat (lv₁ γ).2), mix X.P (rat (lv₂ γ).2, rat (lv₂ γ).1))

theorem continuous_org_apply : Continuous (org X γ) := by
  unfold org; simp only [sp, radicalOriginMap, tp, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop
theorem org_map_smul (r : Af K) (l) : org X γ (r • l) = r • org X γ l := by simp only [org, sp, map_smul, smul_add, smul_comm r]

theorem move_univ (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y) : move .univ γ y = (rat γ.2).val * y * (rat γ.1⁻¹).val := by simp only [move, Lc.part_univ]
def moveHomeo (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Mat K N N ≃ₜ Mat K N N :=
  ⟨⟨move T γ, move T γ⁻¹, fun _ => by simp [move, mul_assoc, -coe_units_inv], fun _ => by simp [move, mul_assoc, -coe_units_inv]⟩,
    (continuous_const.mul continuous_id).mul continuous_const, (continuous_const.mul continuous_id).mul continuous_const⟩
theorem mvMat_splice (γ : GeneralLinearOver K N × GeneralLinearOver K N) (x y) : X.mvMat γ (sp X.P xᵀ y) = sp X.P (move .univ γ.swap x)ᵀ (move .univ γ y) := by
  have e (g : GeneralLinearOver K N) : (X.emb g).val = sp X.P (rat g)⁻¹.valᵀ (rat g).val := rfl
  simp only [Side.mvMat, ← map_inv, e, splice_mul_splice, move_univ, transpose_mul, inv_inv, Prod.swap, mul_assoc]

@[simp] theorem unblock_blockMat (l) (z : Rad K a b) : unblock (blockMat X l z) = (l, z) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> ext1 <;> simp [unblock, blockMat, Lc.idem_compl, sub_mul]
theorem isClosedEmbedding_blockMat : Topology.IsClosedEmbedding (uncurry (blockMat (a := a) (b := b) X)) :=
  LeftInverse.isClosedEmbedding (f := unblock) (fun _ => unblock_blockMat ..) continuous_unblock (by unfold uncurry blockMat; fun_prop)
theorem blockMat_splice (l l') (z z' : Rad K a b) : blockMat X (sp X.P (tp l) l') (sp X.P z z') = sp X.P (tri l z)ᵀ (tri l' z') := by
  rw [blockMat, idem_smul_splice, idem_sp']; blockwise <;> simp [sp, leviTranspose_apply]
theorem blockMat_eq (l) (z : Rad K a b) : blockMat X l z = sp X.P (tri (tp l) z)ᵀ (tri l z) := by
  rw [← blockMat_splice, show tp (tp l) = l from rfl, splice_self, splice_self]
theorem det_splice (x y : Mat K N N) : (sp T x y).det = sp T x.det y.det := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ev_splice]
  by_cases v ∈ T <;> simp [sp, ArtinSoluble.Z.K.Ad.ev_idem, RingHom.map_det, *]
theorem det_blockMat (l) (z : Rad K a b) : (blockMat X l z).det = l.1.det * l.2.det := by simp [blockMat_eq, det_splice, det_tri, leviTranspose_apply]

variable {γ} {δ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)} (h : γ ∈ PP K a b)
include h
theorem toPP_mul_eq_mul_toPP : toParabolicPair (γ * δ) = γ * toParabolicPair δ := Prod.ext (Lc.toPar_mul h.1 _) (Lc.toPar_mul h.2 _)

theorem move_tri (l w) : move .univ γ (tri l w) = tri (moveLevi γ l) (radicalOriginMap γ (moveLevi γ l) + ad (rat (lv₁ γ).2, rat (lv₂ γ).1) w) := by
  obtain ⟨_, _⟩ := γ
  obtain ⟨⟨m, g, rfl⟩, m', g', rfl⟩ := mem_parabolicPair_iff.1 h
  have e {N} (g : GeneralLinearOver K N) : (rat g).val = g.val.map (algebraMap K _) := rfl
  simp only [moveLevi, move_univ, lv₁, lv₂, radicalOriginMap, parts_eq, Prod.map, ad_apply, _root_.mul_inv_rev, ← map_inv, rad_inv, map_mul, Units.val_mul]
  simp only [e, val_rad, val_levi, map_tri, tri_mul]
  simp [Prod.mul_def, tri_inj, Matrix.mul_assoc, Matrix.add_mul, Matrix.map_neg, -coe_units_inv]
  abel

theorem mvMat_blockMat (l z) : X.mvMat γ (blockMat X l z) = blockMat X (mvL X γ l) (org X γ (mvL X γ l) + ad (lin X γ) z) := by
  have k {N} (γ) (y : Mat K N N) := mvMat_splice X γ yᵀ y
  simp only [transpose_transpose, splice_self] at k
  have e : mvL X γ l = sp X.P (tp (moveLevi γ.swap (tp l))) (moveLevi γ l) := Prod.ext (k ..) (k ..)
  have v {N} (x y : GA K N) : (mix X.P (x, y)).val = sp X.P x.val y.val := rfl
  rw [blockMat_eq, mvMat_splice, move_tri h, move_tri (γ := γ.swap) ⟨h.2, h.1⟩, ← blockMat_splice, e]
  congr 1
  conv_rhs => rw [← splice_self X.P z, ad_apply, lin, ← map_inv, Prod.inv_mk, v, v, splice_mul_splice, splice_mul_splice]
  simp only [org, map_splice, splice_splice_left, right_stability]
  simp only [sp, smul_add]; exact add_add_add_comm ..

variable (k : δ ∈ PP K a b)
include k
theorem leviPart_mul₃ : lv₁ (γ * δ) = lv₁ γ * lv₁ δ ∧ lv₂ (γ * δ) = lv₂ γ * lv₂ δ := by simp [lv₁, lv₂, parts_mul h.1 k.1, parts_mul h.2 k.2]
theorem lin_mul : lin X (γ * δ) = lin X γ * lin X δ := by simp only [lin, leviPart_mul₃ h k, Prod.mk_mul_mk, ← map_mul]; rfl
theorem origin_mul_eq_add (l) : org X (γ * δ) (mvL X γ l) = org X γ (mvL X γ l) + ad (lin X γ) (org X δ l) := by
  obtain ⟨l, rfl⟩ : ∃ x, mvL X δ x = l := (Tr.mvHomeo X _).surjective.prodMap (Tr.mvHomeo X _).surjective l
  have e := congrArg unblock (Tr.mvMat_mul X γ δ (blockMat X l 0))
  simp only [mvMat_blockMat X (mul_mem h k), mvMat_blockMat X h, mvMat_blockMat X k, unblock_blockMat, Prod.mk.injEq, map_zero, add_zero] at e
  rw [← e.2, e.1]

end ArtinAllFields.EF.Op.KernelFaces
