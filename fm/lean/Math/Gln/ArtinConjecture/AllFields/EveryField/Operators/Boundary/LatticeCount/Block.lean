import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise Kronecker
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
export ArtinAllFields.EF.Sh.Face (rad_add rad_zero rad_neg rad_injective det_rad split_eq continuous_levi continuous_rad mem_endSub mem_par_end rad_mem_par levi_mem_par
  split_spec split_mul_snd part_levi part_rad nat_levi rat_levi rat_rad emb_levi cls_levi)
variable {p n n' : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (b : Bool)
  (y y' : LeviMatrix₃ n n' K) (z z' w : Fin n × Fin n' → Af K) (m m' : LA n n' K) (i j : Fin n) (k l : Fin n') (S : Set (Pl K))

def cols : Set (Pl K) := if b then X.Pᶜ else X.P
theorem blockMat_eq_fromBlocks : blockMat X b y z = blk (fromBlocks y.1 (idem (cols X b) • mat z) (idem (cols X b)ᶜ • (mat z)ᵀ) y.2) := by
  rw [← blk.symm_apply_eq]
  refine Matrix.ext ?_
  rintro (i | i) (j | j) <;> cases b <;> simp [blockMat, radMat, cols, one_apply]
@[local simp] theorem blockMat_castAdd_castAdd : blockMat X b y z (i.castAdd n') (j.castAdd n') = y.1 i j := by simp [blockMat_eq_fromBlocks, blk]
@[local simp] theorem blockMat_castAdd_natAdd : blockMat X b y z (i.castAdd n') (k.natAdd n) = idem (cols X b) * z (i, k) := by simp [blockMat_eq_fromBlocks, blk]
@[local simp] theorem blockMat_natAdd_castAdd : blockMat X b y z (k.natAdd n) (i.castAdd n') = idem (cols X b)ᶜ * z (i, k) := by simp [blockMat_eq_fromBlocks, blk]
@[local simp] theorem blockMat_natAdd_natAdd : blockMat X b y z (k.natAdd n) (l.natAdd n) = y.2 k l := by simp [blockMat_eq_fromBlocks, blk]

def LeftKroneckerFactor : Matrix (Fin n × Fin n') (Fin n × Fin n') (Af K) := idem (cols X b) • y.1 ⊗ₖ 1 + idem (cols X b)ᶜ • (1 : Mat K n n) ⊗ₖ y.2
def RightKroneckerFactor : Matrix (Fin n × Fin n') (Fin n × Fin n') (Af K) := idem (cols X b)ᶜ • y.1ᵀ ⊗ₖ 1 + idem (cols X b) • (1 : Mat K n n) ⊗ₖ y.2ᵀ
theorem blockMat_mul_blockMat : blockMat X b y z * blockMat X b y' z' = blockMat X b (y * y') (LeftKroneckerFactor X b y *ᵥ z' + RightKroneckerFactor X b y' *ᵥ z) := by
  have a (A : Mat K n n) (z : Fin n × Fin n' → Af K) (i k) : (A ⊗ₖ (1 : Mat K n' n') *ᵥ z) (i, k) = ∑ j, A i j * z (j, k) := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  have c (A : Mat K n' n') (z : Fin n × Fin n' → Af K) (i k) : ((1 : Mat K n n) ⊗ₖ A *ᵥ z) (i, k) = ∑ j, A k j * z (i, j) := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  simp only [LeftKroneckerFactor, RightKroneckerFactor, add_mulVec, smul_mulVec]
  refine Matrix.ext fun i j => ev_ext fun v => ?_
  by_cases h : v ∈ cols X b <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add, ev_idem, h, a, c, mul_comm] <;> exact add_comm _ _
theorem smul_blockMat (c : Af K) : c • blockMat X b y z = blockMat X b (c • y) (c • z) := Matrix.ext fun i j => by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_left_comm]

def dg (Y : Mat K (n + n') (n + n')) : LeviMatrix₃ n n' K := (Y.submatrix (Fin.castAdd n') (Fin.castAdd n'), Y.submatrix (Fin.natAdd n) (Fin.natAdd n))
def zOf (Y : Mat K (n + n') (n + n')) (i : Fin n × Fin n') : Af K := Y (i.1.castAdd n') (i.2.natAdd n) + Y (i.2.natAdd n) (i.1.castAdd n')
@[simp] theorem diagBlocks_blockMat : dg (blockMat X b y z) = y := Prod.ext (Matrix.ext (by simp [dg])) (Matrix.ext (by simp [dg]))
@[simp] theorem offDiagBlock_blockMat : zOf (blockMat X b y z) = z := funext fun i => by simp [zOf, ← add_mul, idem_compl]
theorem continuous_diagBlocks : Continuous (dg (n := n) (n' := n') (K := K)) := (continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)
theorem cont_zOf : Continuous (zOf (n := n) (n' := n') (K := K)) := continuous_pi fun _ => (continuous_id.matrix_elem _ _).add (continuous_id.matrix_elem _ _)
theorem continuous_blockMat : Continuous fun x : LeviMatrix₃ n n' K × _ => blockMat X b x.1 x.2 := continuous_matrix fun i j => by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [blockMat_castAdd_castAdd, blockMat_castAdd_natAdd, blockMat_natAdd_castAdd, blockMat_natAdd_natAdd]
  exacts [continuous_fst.fst.matrix_elem _ _, by fun_prop, by fun_prop, continuous_fst.snd.matrix_elem _ _]

def Int' {N : ℕ} (Y : Mat K N N) : Prop := ∀ i j, Y i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K
theorem integral_blockMat_iff : Int' (blockMat X b y z) ↔ (Int' y.1 ∧ Int' y.2) ∧ ∀ i, z i ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
  have e (S : Set (Pl K)) : idem S ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by by_cases h : v ∈ S <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, h]
  refine ⟨fun h => ?_, fun ⟨⟨a, c⟩, h⟩ i j => ?_⟩
  · rw [← diagBlocks_blockMat X b y z]
    exact ⟨⟨fun _ _ => h _ _, fun _ _ => h _ _⟩, by rw [← offDiagBlock_blockMat X b y z]; exact fun _ => add_mem (h _ _) (h _ _)⟩
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [blockMat_castAdd_castAdd, blockMat_castAdd_natAdd, blockMat_natAdd_castAdd, blockMat_natAdd_natAdd]
  exacts [a _ _, mul_mem (e _) (h _), mul_mem (e _) (h _), c _ _]

def vl : LA n n' K →* LeviMatrix₃ n n' K := (Units.coeHom _).prodMap (Units.coeHom _)
theorem leviVal_apply : vl m = (m.1.val, m.2.val) := rfl
def sg : Af K := idem X.P - idem X.Pᶜ
@[simp] theorem sign_smul_sign_smul : sg X • sg X • w = w := funext fun _ => ev_ext fun v => by by_cases h : v ∈ X.P <;> simp [sg, ev_idem, h]
theorem levi_val_eq_blockMat : (levi m).val = blockMat X b (vl m) 0 := by simp [blockMat_eq_fromBlocks, vl, levi, ArtinAllFields.EF.Op.tri]
theorem radical_val_eq_blockMat : (X.nat (rad b w)).val = blockMat X b 1 (sg X • -w) := mat_ext fun v => by
  rw [map_nat, ← rad_neg]
  refine Matrix.ext fun i j => ?_
  split_ifs with h <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> cases b <;> 
    simp [rad, radMat, blk, cols, sg, ev_idem, h, one_apply, eq_comm]

def kr : LA n n' K →* GL (Fin n × Fin n') (Af K) := MonoidHom.toHomUnits ⟨⟨fun m => m.1.val ⊗ₖ m.2.val, by simp⟩, by simp [mul_kronecker_mul]⟩
def lm : LA n n' K →* GL (Fin n × Fin n') (Af K) := kr.comp ((part (cols X b)).prodMap (part (cols X b)ᶜ))
theorem leftMul_val_eq_kronecker : (lm X b m).val = (part (cols X b) m.1).val ⊗ₖ (part (cols X b)ᶜ m.2).val := rfl
theorem lm_val : (lm X b m).val = LeftKroneckerFactor X b (vl m) := Matrix.ext fun i j => ev_ext fun v => by
  by_cases k : v ∈ cols X b <;> simp [leftMul_val_eq_kronecker, val_part, LeftKroneckerFactor, leviVal_apply, ev_idem, k]
theorem continuous_leviVal : Continuous (vl (n := n) (n' := n') (K := K)) := Units.continuous_val.prodMap Units.continuous_val
theorem cont_lm : Continuous fun m : LA n n' K => (lm X b m).val := by
  simp only [leftMul_val_eq_kronecker]
  exact continuous_matrix fun i j => ((Units.continuous_val.comp (continuous_part (cols X b))).fst'.matrix_elem i.1 j.1).mul
    ((Units.continuous_val.comp (continuous_part (cols X b)ᶜ)).snd'.matrix_elem i.2 j.2)

def zt : (Fin n × Fin n' → Af K) ≃ₜ (Fin n × Fin n' → Af K) :=
  ⟨⟨fun w => (lm X b m⁻¹).val *ᵥ (sg X • w), fun z => sg X • (lm X b m).val *ᵥ z, fun _ => by simp, fun _ => by simp⟩,
    continuous_const.matrix_mulVec (continuous_const_smul (sg X)), (continuous_const.matrix_mulVec continuous_id).const_smul (sg X)⟩
theorem offDiagEquiv_apply : zt X b m w = (lm X b m⁻¹).val *ᵥ (sg X • w) := rfl
theorem offDiagEquiv_symm_apply : (zt X b m).symm z = sg X • (lm X b m).val *ᵥ z := rfl
theorem offDiagEquiv_add : zt X b m (w + z) = zt X b m w + zt X b m z := by simp only [offDiagEquiv_apply, smul_add, mulVec_add]
theorem smul_offDiagEquiv (c : Af K) : c • zt X b m w = zt X b m (c • w) := by simp only [offDiagEquiv_apply, mulVec_smul, smul_comm c]
theorem cell_inv : (cell X b w m)⁻¹.val = blockMat X b (vl m⁻¹) (zt X b m w) := by
  rw [cell, _root_.mul_inv_rev, ← map_inv, ← map_inv, ← rad_neg, Units.val_mul, levi_val_eq_blockMat X b, radical_val_eq_blockMat, blockMat_mul_blockMat, offDiagEquiv_apply, lm_val]; simp
theorem cell_val_eq_blockMat : (cell X b w m).val = blockMat X b (vl m) (RightKroneckerFactor X b (vl m) *ᵥ (sg X • -w)) := by
  rw [cell, Units.val_mul, levi_val_eq_blockMat X b, radical_val_eq_blockMat, blockMat_mul_blockMat, one_mul, mulVec_zero, zero_add]
theorem part_cell : part S (cell X b w m) = cell X b (idem S • w) (pm S m) := by
  rw [cell, map_mul, ← X.nat_part, part_rad, Sh.Face.part_levi_eq_levi_leviPart]; rfl
theorem nat_cell : X.nat (cell X b w m) = rad b w * levi (X.nat m.1, X.nat m.2) := by rw [cell, map_mul, X.nat_nat, nat_levi]
theorem leviPart_eq_iff : pm S m = pm S m' ↔ idem S • vl m = idem S • vl m' := by simp [Sh.Face.leviPart_apply, part_eq_iff, leviVal_apply]
theorem part_lm : part S (lm X b m) = lm X b (pm S m) := Units.ext <| Matrix.ext fun i j => ev_ext fun v => by
  simp only [val_part, lm_val, LeftKroneckerFactor, leviVal_apply, Sh.Face.leviPart_apply]
  rw [← one_kronecker_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply]
  by_cases h : v ∈ S <;> by_cases k : v ∈ cols X b <;> simp [ev_idem, h, k]

variable (n n') in
def BlockAdelicParabolic : Subgroup (GA K (n + n')) where
  carrier := {a | ∃ w m, cell X b w m = a}
  one_mem' := ⟨0, 1, by simp [cell]⟩
  mul_mem' := by rintro _ _ ⟨w, m, rfl⟩ ⟨w', m', rfl⟩; exact ⟨_, _, (Sh.Face.cell_mul ..).symm⟩
  inv_mem' := by
    rintro _ ⟨w, m, rfl⟩
    exact ⟨_, _, (Sh.Face.cell_mul X 0 (-w) m⁻¹ 1).symm.trans (by simp [cell, rad_neg])⟩
def pc : BlockAdelicParabolic n n' X b := ⟨_, w, m, rfl⟩
@[simp] theorem parabolicCell_val : (pc X b w m).1 = cell X b w m := rfl
theorem continuous_parabolicCell : Continuous fun x : _ × LA n n' K => pc X b x.1 x.2 :=
  (((continuous_nat X).comp (continuous_rad b).fst').mul continuous_levi.snd').subtype_mk _
theorem parabolicCell_mul : pc X b w m * pc X b z m' = pc X b (w + (Sh.Face.ad b (m.map X.nat X.nat)).val *ᵥ z) (m * m') := Subtype.ext (Sh.Face.cell_mul ..)

def ql : par (endSub n n' K b) →* GeneralLinearOver K n × GeneralLinearOver K n' := .mk' (fun γ => (split b γ.1).2) fun γ δ => split_mul_snd γ.2 δ.2
def el : GeneralLinearOver K n × GeneralLinearOver K n' →* LA n n' K := X.emb.prodMap X.emb
theorem emb_eq (γ : par (endSub n n' K b)) : cell X b (algebraMap K _ ∘ (split b γ.1).1) (el X (ql b γ)) = X.emb γ.1 :=
  (Sh.Face.emb_par X _ _).symm.trans (congrArg _ (split_spec γ.2))
def ep : par (endSub n n' K b) →* BlockAdelicParabolic n n' X b := (X.emb.comp (par _).subtype).codRestrict _ fun γ => ⟨_, _, emb_eq X b γ⟩
@[simp] theorem parabolicEmb_val (γ : par (endSub n n' K b)) : (ep X b γ).1 = X.emb γ.1 := rfl
theorem parabolicEmb_eq_parabolicCell (γ : par (endSub n n' K b)) : ep X b γ = pc X b (algebraMap K _ ∘ (split b γ.1).1) (el X (ql b γ)) := Subtype.ext (emb_eq X b γ).symm

section
variable {X b}
theorem exists_parabolicCell_eq (a : BlockAdelicParabolic n n' X b) : ∃ w m, pc X b w m = a := a.2.imp fun _ => .imp fun _ h => Subtype.ext h
def pp : BlockAdelicParabolic n n' X b →* BlockAdelicParabolic n n' X b := ((part S).comp (BlockAdelicParabolic n n' X b).subtype).codRestrict _ <| by rintro ⟨_, w, m, rfl⟩; exact ⟨_, _, (part_cell ..).symm⟩
@[simp] theorem parabolicPart_val (a : BlockAdelicParabolic n n' X b) : (pp S a).1 = part S a.1 := rfl
theorem parabolicPart_parabolicCell : pp S (pc X b w m) = pc X b (idem S • w) (pm S m) := Subtype.ext (part_cell ..)
def wOf (a : BlockAdelicParabolic n n' X b) : Fin n × Fin n' → Af K := (split b (X.nat a.1)).1
def lv : BlockAdelicParabolic n n' X b →* LA n n' K := .mk' (fun a => (split b (X.nat a.1)).2.map X.nat X.nat) fun a c => by
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq a
  obtain ⟨w', m', rfl⟩ := exists_parabolicCell_eq c
  simp only [parabolicCell_mul, parabolicCell_val, nat_cell, split_eq, Prod.map, X.nat_nat]
@[simp] theorem unipotentCoord_parabolicCell : wOf (pc X b w m) = w := by simp [wOf, nat_cell]
@[simp] theorem leviProj_parabolicCell : lv (pc X b w m) = m := by simp [lv, nat_cell, X.nat_nat]
@[simp] theorem parabolicCell_unipotentCoord_leviProj (a : BlockAdelicParabolic n n' X b) : pc X b (wOf a) (lv a) = a := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq a; simp
@[simp] theorem leviProj_parabolicEmb (γ : par (endSub n n' K b)) : lv (ep X b γ) = el X (ql b γ) := by rw [parabolicEmb_eq_parabolicCell, leviProj_parabolicCell]
@[simp] theorem leviProj_parabolicPart (a : BlockAdelicParabolic n n' X b) : lv (pp S a) = pm S (lv a) := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq a; simp [parabolicPart_parabolicCell]
theorem diagBlocks_val_eq_leviVal (a : BlockAdelicParabolic n n' X b) : dg a.1.val = vl (lv a) := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq a; simp [cell_val_eq_blockMat]
theorem continuous_leviProj : Continuous (lv : BlockAdelicParabolic n n' X b → _) :=
  have := (continuous_diagBlocks.comp (Units.continuous_val.comp continuous_subtype_val)).congr (diagBlocks_val_eq_leviVal (X := X) (b := b) (n := n) (n' := n'))
  (continuous_of_val (f := (MonoidHom.fst _ _).comp lv) this.fst).prodMk (continuous_of_val (f := (MonoidHom.snd _ _).comp lv) this.snd)
theorem cont_wOf : Continuous (wOf : BlockAdelicParabolic n n' X b → _) := by
  refine ((((cont_lm X b).comp continuous_leviProj).matrix_mulVec (cont_zOf.comp (Units.continuous_coe_inv.comp continuous_subtype_val))).const_smul (sg X)).congr fun a => ?_
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq a
  simp [cell_inv, offDiagEquiv_apply]
theorem isCompact_parabolic_preimage {C} (c : IsCompact C) : IsCompact {a : BlockAdelicParabolic n n' X b | a.1 ∈ C} := by
  obtain ⟨C₁, C₂, a, k, h⟩ := Sh.Face.par_proper b (c.image (continuous_nat X))
  refine ((a.prod (k.image ((continuous_nat X).prodMap (continuous_nat X)))).image (continuous_parabolicCell X b)).of_isClosed_subset
    (c.isClosed.preimage continuous_subtype_val) fun x hx => ?_
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq x
  have := h _ _ ⟨_, hx, nat_cell X b w m⟩
  exact ⟨(w, m), ⟨this.1, _, this.2, by simp [X.nat_nat]⟩, rfl⟩
end

variable (R) in
def wt : LA n n' K →* Rˣ := (eps p .univ R).comp (GeneralLinearGroup.det.comp (lm X b))
theorem eps_part (x : (Af K)ˣ) : eps p S R x = eps p .univ R (part S x) := by simp [eps]
theorem wt_eq : wt R X b m = eps p .univ R (X.cls m.1 ^ n') * tw R X b m / eps p X.P R (X.cls m.1 ^ n' * X.cls m.2 ^ n) := by
  rw [tw, ← map_one (eps p (.univ : Set (Pl K)) R), ← apply_ite, eps_part X.P, ← map_mul, ← map_div]
  refine congrArg (eps p .univ R) (idele_ext fun v => ?_)
  have : (lm X b m).det = GeneralLinearGroup.det (part (cols X b) m.1) ^ n' * GeneralLinearGroup.det (part (cols X b)ᶜ m.2) ^ n :=
    Units.ext (by simp [leftMul_val_eq_kronecker, det_kronecker])
  by_cases h : v ∈ X.P <;> cases b <;> simp [cols, h, this]

theorem orientation_cell : tw R X b m * X.orientationGenerator R (cell X b w m) (cell X b z m') =
    wt R X b (m * m'⁻¹) * ((eps p .univ R (X.cls m.1 / X.cls m'.1)⁻¹ : R) ^ n' * tw R X b m' * (X.orientationGenerator R m.1 m'.1 * X.orientationGenerator R m.2 m'.2)) := by
  rw [map_mul (wt R X b), map_inv (wt R X b)]
  simp only [Side.orientationGenerator, ← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_inj]
  simp only [wt_eq, Side.orientationGenerator, cell, map_mul, map_div, map_pow, map_inv, cls_nat, det_rad, cls_levi, map_one, one_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv]
  module

theorem orientation_emb (γ δ : par (endSub n n' K b)) : X.orientationGenerator R (X.emb γ.1) (X.emb δ.1) = wt R X b (el X (ql b γ) * (el X (ql b δ))⁻¹) *
    (X.orientationGenerator R (X.emb (split b γ.1).2.1) (X.emb (split b δ.1).2.1) * X.orientationGenerator R (X.emb (split b γ.1).2.2) (X.emb (split b δ.1).2.2)) := by
  have e (x : Kˣ) : eps p .univ R (princ x) = 1 := by simpa [eps_part ∅] using eps_princ (p := p) (R := R) .univ x
  have t (g : GeneralLinearOver K n × GeneralLinearOver K n') : tw R X b (el X g) = 1 := by simp [tw, el, X.cls_emb, e]
  rw [← emb_eq, ← emb_eq, ← one_mul (X.orientationGenerator R (cell X _ _ _) _), ← Units.val_one, ← t (ql b γ), orientation_cell, t]
  simp [el, ql, X.cls_emb, e]

end ArtinAllFields.EF.Op.Bd.LatticeCount
