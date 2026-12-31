import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
open Blk (pm)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (b : Bool)
  (y y' : LeviMatrix₅ n K) (z z' w : Fin n → Af K) (m m' : LA n K) (i j : Fin n) (S : Set (Pl K))

def cols : Set (Pl K) := if b then X.Pᶜ else X.P
@[local simp] theorem blockMat_castSucc_castSucc : blockMat X b y z i.castSucc j.castSucc = y.1 i j := by cases b <;> simp [blockMat, blocks, radMat, one_apply]
@[local simp] theorem blockMat_castSucc_last : blockMat X b y z i.castSucc (.last n) = idem (cols X b) * z i := by cases b <;> simp [blockMat, blocks, radMat, cols]
@[local simp] theorem blockMat_last_castSucc : blockMat X b y z (.last n) i.castSucc = idem (cols X b)ᶜ * z i := by
  cases b <;> simp [blockMat, blocks, radMat, cols, i.castSucc_ne_last.symm]
@[local simp] theorem blockMat_last_last : blockMat X b y z (.last n) (.last n) = y.2 0 0 := by cases b <;> simp [blockMat, blocks, radMat]

def LeftMultiplierMatrix : Mat K n n := idem (cols X b) • y.1 + idem (cols X b)ᶜ • y.2 0 0 • 1
def RightMultiplierMatrix : Mat K n n := idem (cols X b)ᶜ • y.1ᵀ + idem (cols X b) • y.2 0 0 • 1
theorem blockMat_mul : blockMat X b y z * blockMat X b y' z' = blockMat X b (y * y') (LeftMultiplierMatrix X b y *ᵥ z' + RightMultiplierMatrix X b y' *ᵥ z) := by
  simp only [LeftMultiplierMatrix, RightMultiplierMatrix, add_mulVec, smul_mulVec, one_mulVec]
  refine Matrix.ext fun i j => ev_ext fun v => ?_
  by_cases h : v ∈ cols X b <;> induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc (n := n), ev_idem, h, mulVec, dotProduct, mul_comm, add_comm]
theorem smul_blockMat₂ (c : Af K) : c • blockMat X b y z = blockMat X b (c • y) (c • z) := Matrix.ext fun i j => by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [mul_left_comm]

def dg (Y : Mat K (n + 1) (n + 1)) : LeviMatrix₅ n K := (Y.submatrix Fin.castSucc Fin.castSucc, Y.submatrix (fun _ => .last n) fun _ => .last n)
def zOf (Y : Mat K (n + 1) (n + 1)) (i : Fin n) : Af K := Y i.castSucc (.last n) + Y (.last n) i.castSucc
@[simp] theorem diagonalBlocks_blockMat : dg (blockMat X b y z) = y := Prod.ext (Matrix.ext (by simp [dg])) (Matrix.ext (by simp [dg]))
@[simp] theorem offDiagonal_blockMat : zOf (blockMat X b y z) = z := funext fun i => by simp [zOf, ← add_mul, idem_compl]
theorem continuous_diagonalBlocks : Continuous (dg (n := n) (K := K)) := (continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)
theorem cont_zOf : Continuous (zOf (n := n) (K := K)) := continuous_pi fun _ => (continuous_id.matrix_elem _ _).add (continuous_id.matrix_elem _ _)
theorem continuous_blockMat₂ : Continuous fun x : LeviMatrix₅ n K × _ => blockMat X b x.1 x.2 := continuous_matrix fun i j => by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [blockMat_castSucc_castSucc, blockMat_castSucc_last, blockMat_last_castSucc, blockMat_last_last]
  exacts [continuous_fst.snd.matrix_elem _ _, by fun_prop, by fun_prop, continuous_fst.fst.matrix_elem _ _]

def Int' {N : ℕ} (Y : Mat K N N) : Prop := ∀ i j, Y i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K
theorem integral_blockMat_iff₂ : Int' (blockMat X b y z) ↔ (Int' y.1 ∧ Int' y.2) ∧ ∀ i, z i ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
  have e (S : Set (Pl K)) : idem S ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by by_cases h : v ∈ S <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, h]
  refine ⟨fun h => ?_, fun ⟨⟨a, c⟩, h⟩ i j => ?_⟩
  · rw [← diagonalBlocks_blockMat X b y z]
    exact ⟨⟨fun _ _ => h _ _, fun _ _ => h _ _⟩, by rw [← offDiagonal_blockMat X b y z]; exact fun _ => add_mem (h _ _) (h _ _)⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [blockMat_castSucc_castSucc, blockMat_castSucc_last, blockMat_last_castSucc, blockMat_last_last]
  exacts [c _ _, mul_mem (e _) (h _), mul_mem (e _) (h _), a _ _]

def vl : LA n K →* LeviMatrix₅ n K := (Units.coeHom _).prodMap (Units.coeHom _)
theorem leviVal_apply₂ : vl m = (m.1.val, m.2.val) := rfl
def sg : Af K := idem X.P - idem X.Pᶜ
@[simp] theorem sign_smul_sign_smul₂ : sg X • sg X • w = w := funext fun _ => ev_ext fun v => by by_cases h : v ∈ X.P <;> simp [sg, ev_idem, h]
theorem levi_val_eq_blockMat₂ : (levi m).val = blockMat X b (vl m) 0 := Matrix.ext fun i j => by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [vl]
theorem radical_val_eq_blockMat₂ : (X.nat (rad b w)).val = blockMat X b 1 (sg X • -w) := mat_ext fun v => by
  rw [map_nat, ← rad_neg]
  refine Matrix.ext fun i j => ?_
  split_ifs with h <;> induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> cases b <;> simp [cols, sg, ev_idem, h, one_apply, eq_comm]

def lm : LA n K →* GA K n := (mix (cols X b)).comp (.prodMap (.id _) ((GeneralLinearGroup.scalar _).comp GeneralLinearGroup.det))
theorem lm_val : (lm X b m).val = LeftMultiplierMatrix X b (vl m) := by simp [lm, val_mix, LeftMultiplierMatrix, vl, smul_one_eq_diagonal]
theorem continuous_leviVal₂ : Continuous (vl (n := n) (K := K)) := Units.continuous_val.prodMap Units.continuous_val
theorem cont_lm : Continuous fun m : LA n K => (lm X b m).val := by
  simp only [lm_val, LeftMultiplierMatrix]
  exact (continuous_leviVal₂.fst.const_smul (idem (cols X b))).add (((continuous_leviVal₂.snd.matrix_elem 0 0).smul continuous_const).const_smul (idem (cols X b)ᶜ))

def zt : (Fin n → Af K) ≃ₜ (Fin n → Af K) :=
  ⟨⟨fun w => (lm X b m⁻¹).val *ᵥ (sg X • w), fun z => sg X • (lm X b m).val *ᵥ z, fun _ => by simp, fun _ => by simp⟩,
    continuous_const.matrix_mulVec (continuous_const_smul (sg X)), (continuous_const.matrix_mulVec continuous_id).const_smul (sg X)⟩
theorem inverseOffDiagonal_apply : zt X b m w = (lm X b m⁻¹).val *ᵥ (sg X • w) := rfl
theorem inverseOffDiagonal_symm_apply : (zt X b m).symm z = sg X • (lm X b m).val *ᵥ z := rfl
theorem inverseOffDiagonal_add : zt X b m (w + z) = zt X b m w + zt X b m z := by simp only [inverseOffDiagonal_apply, smul_add, mulVec_add]
theorem smul_inverseOffDiagonal (c : Af K) : c • zt X b m w = zt X b m (c • w) := by simp only [inverseOffDiagonal_apply, mulVec_smul, smul_comm c]
theorem cell_inv : (X.cell b w m)⁻¹.val = blockMat X b (vl m⁻¹) (zt X b m w) := by
  rw [Side.cell, _root_.mul_inv_rev, ← map_inv, ← map_inv, ← rad_neg, Units.val_mul, levi_val_eq_blockMat₂ X b, radical_val_eq_blockMat₂, blockMat_mul, inverseOffDiagonal_apply, lm_val]; simp
theorem cell_val_eq_blockMat₂ : (X.cell b w m).val = blockMat X b (vl m) (RightMultiplierMatrix X b (vl m) *ᵥ (sg X • -w)) := by
  rw [Side.cell, Units.val_mul, levi_val_eq_blockMat₂ X b, radical_val_eq_blockMat₂, blockMat_mul, one_mul, mulVec_zero, zero_add]
theorem part_cell : part S (X.cell b w m) = X.cell b (idem S • w) (pm S m) := by
  rw [Side.cell, map_mul, ← X.nat_part, part_rad, Blk.part_levi_eq_levi_partPair]; rfl
theorem nat_cell : X.nat (X.cell b w m) = rad b w * levi (X.nat m.1, X.nat m.2) := by rw [Side.cell, map_mul, X.nat_nat, nat_levi]
theorem leviPart_eq_iff₂ : pm S m = pm S m' ↔ idem S • vl m = idem S • vl m' := by simp [Blk.partPair_apply, part_eq_iff, leviVal_apply₂]
theorem part_lm : part S (lm X b m) = lm X b (pm S m) := Units.ext <| Matrix.ext fun i j => ev_ext fun v => by
  simp only [val_part, lm_val, LeftMultiplierMatrix, leviVal_apply₂, Blk.partPair_apply]
  by_cases h : v ∈ S <;> by_cases k : v ∈ cols X b <;> simp [ev_idem, h, k]

variable (n) in
def AdelicParabolicSubgroup : Subgroup (GA K (n + 1)) where
  carrier := {a | ∃ w m, X.cell b w m = a}
  one_mem' := ⟨0, 1, by simp [Side.cell]⟩
  mul_mem' := by rintro _ _ ⟨w, m, rfl⟩ ⟨w', m', rfl⟩; exact ⟨_, _, (Blk.cell_mul ..).symm⟩
  inv_mem' := by
    rintro _ ⟨w, m, rfl⟩
    exact ⟨_, _, (Blk.cell_mul X 0 (-w) m⁻¹ 1).symm.trans (by simp [Side.cell, rad_neg])⟩
def pc : AdelicParabolicSubgroup n X b := ⟨_, w, m, rfl⟩
@[simp] theorem parabolicCell_val₂ : (pc X b w m).1 = X.cell b w m := rfl
theorem continuous_parabolicCell₂ : Continuous fun x : _ × LA n K => pc X b x.1 x.2 :=
  (((continuous_nat X).comp (continuous_rad b).fst').mul continuous_levi.snd').subtype_mk _
theorem parabolicCell_mul₂ : pc X b w m * pc X b z m' = pc X b (w + (Blk.ad b (m.map X.nat X.nat)).val *ᵥ z) (m * m') := Subtype.ext (Blk.cell_mul ..)

def ql : par (endSub n K b) →* GeneralLinearOver K n × GeneralLinearOver K 1 := .mk' (fun γ => (split b γ.1).2) fun γ δ => split_mul_snd γ.2 δ.2
def el : GeneralLinearOver K n × GeneralLinearOver K 1 →* LA n K := X.emb.prodMap X.emb
theorem emb_eq (γ : par (endSub n K b)) : X.cell b (algebraMap K _ ∘ (split b γ.1).1) (el X (ql b γ)) = X.emb γ.1 :=
  (Blk.emb_par X _ _).symm.trans (congrArg _ (split_spec γ.2))
def ep : par (endSub n K b) →* AdelicParabolicSubgroup n X b := (X.emb.comp (par _).subtype).codRestrict _ fun γ => ⟨_, _, emb_eq X b γ⟩
@[simp] theorem parabolicEmbedding_val (γ : par (endSub n K b)) : (ep X b γ).1 = X.emb γ.1 := rfl
theorem parabolicEmbedding_eq_parabolicCell (γ : par (endSub n K b)) : ep X b γ = pc X b (algebraMap K _ ∘ (split b γ.1).1) (el X (ql b γ)) := Subtype.ext (emb_eq X b γ).symm

section
variable {X b}
theorem exists_parabolicCell_eq₂ (a : AdelicParabolicSubgroup n X b) : ∃ w m, pc X b w m = a := a.2.imp fun _ => .imp fun _ h => Subtype.ext h
def pp : AdelicParabolicSubgroup n X b →* AdelicParabolicSubgroup n X b := ((part S).comp (AdelicParabolicSubgroup n X b).subtype).codRestrict _ <| by rintro ⟨_, w, m, rfl⟩; exact ⟨_, _, (part_cell ..).symm⟩
@[simp] theorem parabolicPart_val₂ (a : AdelicParabolicSubgroup n X b) : (pp S a).1 = part S a.1 := rfl
theorem parabolicPart_parabolicCell₂ : pp S (pc X b w m) = pc X b (idem S • w) (pm S m) := Subtype.ext (part_cell ..)
def wOf (a : AdelicParabolicSubgroup n X b) : Fin n → Af K := (split b (X.nat a.1)).1
def lv : AdelicParabolicSubgroup n X b →* LA n K := .mk' (fun a => (split b (X.nat a.1)).2.map X.nat X.nat) fun a c => by
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ a
  obtain ⟨w', m', rfl⟩ := exists_parabolicCell_eq₂ c
  simp only [parabolicCell_mul₂, parabolicCell_val₂, nat_cell, split_eq, Prod.map, X.nat_nat]
@[simp] theorem radicalCoord_parabolicCell : wOf (pc X b w m) = w := by simp [wOf, nat_cell]
@[simp] theorem leviComponent_parabolicCell : lv (pc X b w m) = m := by simp [lv, nat_cell, X.nat_nat]
@[simp] theorem parabolicCell_radicalCoord_leviComponent (a : AdelicParabolicSubgroup n X b) : pc X b (wOf a) (lv a) = a := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ a; simp
@[simp] theorem leviComponent_parabolicEmbedding (γ : par (endSub n K b)) : lv (ep X b γ) = el X (ql b γ) := by rw [parabolicEmbedding_eq_parabolicCell, leviComponent_parabolicCell]
@[simp] theorem leviComponent_parabolicPart (a : AdelicParabolicSubgroup n X b) : lv (pp S a) = pm S (lv a) := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ a; simp [parabolicPart_parabolicCell₂]
theorem diagonalBlocks_val (a : AdelicParabolicSubgroup n X b) : dg a.1.val = vl (lv a) := by obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ a; simp [cell_val_eq_blockMat₂]
theorem continuous_leviComponent : Continuous (lv : AdelicParabolicSubgroup n X b → _) :=
  have := (continuous_diagonalBlocks.comp (Units.continuous_val.comp continuous_subtype_val)).congr (diagonalBlocks_val (X := X) (b := b) (n := n))
  (continuous_of_val (f := (MonoidHom.fst _ _).comp lv) this.fst).prodMk (continuous_of_val (f := (MonoidHom.snd _ _).comp lv) this.snd)
theorem cont_wOf : Continuous (wOf : AdelicParabolicSubgroup n X b → _) := by
  refine ((((cont_lm X b).comp continuous_leviComponent).matrix_mulVec (cont_zOf.comp (Units.continuous_coe_inv.comp continuous_subtype_val))).const_smul (sg X)).congr fun a => ?_
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ a
  simp [cell_inv, inverseOffDiagonal_apply]
theorem isCompact_adelicParabolic_preimage {C} (c : IsCompact C) : IsCompact {a : AdelicParabolicSubgroup n X b | a.1 ∈ C} := by
  obtain ⟨C₁, C₂, a, k, h⟩ := Blk.par_proper b (c.image (continuous_nat X))
  refine ((a.prod (k.image ((continuous_nat X).prodMap (continuous_nat X)))).image (continuous_parabolicCell₂ X b)).of_isClosed_subset
    (c.isClosed.preimage continuous_subtype_val) fun x hx => ?_
  obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ x
  have := h _ _ ⟨_, hx, nat_cell X b w m⟩
  exact ⟨(w, m), ⟨this.1, _, this.2, by simp [X.nat_nat]⟩, rfl⟩
end

variable (R) in
def wt : LA n K →* Rˣ := (eps p .univ R).comp (GeneralLinearGroup.det.comp (lm X b))
theorem eps_part (x : (Af K)ˣ) : eps p S R x = eps p .univ R (part S x) := by simp [eps]
theorem wt_eq : wt R X b m = eps p .univ R (X.cls m.1) * tw R X b m / eps p X.P R (X.cls m.1 * X.cls m.2 ^ n) := by
  rw [tw, ← map_one (eps p (.univ : Set (Pl K)) R), ← apply_ite, eps_part X.P, ← map_mul, ← map_div]
  refine congrArg (eps p .univ R) (idele_ext fun v => ?_)
  have : (evG v (GeneralLinearGroup.scalar (Fin n) m.2.det)).det = (evG v m.2).det ^ n := by rw [← evalUnits_det, GeneralLinearGroup.det_scalar]; simp
  by_cases h : v ∈ X.P <;> cases b <;> simp [lm, cols, h, this]

theorem orientation_cell₂ : tw R X b m * X.orientationGenerator R (X.cell b w m) (X.cell b z m') =
    wt R X b (m * m'⁻¹) * (eps p .univ R (X.cls m.1 / X.cls m'.1)⁻¹ * tw R X b m' * (X.orientationGenerator R m.1 m'.1 * X.orientationGenerator R m.2 m'.2)) := by
  rw [map_mul (wt R X b), map_inv (wt R X b)]
  simp only [Side.orientationGenerator, ← Units.val_mul, Units.val_inj]
  simp only [wt_eq, Side.orientationGenerator, Side.cell, map_mul, map_div, map_pow, map_inv, cls_nat, det_rad, cls_levi, map_one, one_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv]
  module

theorem orientation_embedding (γ δ : par (endSub n K b)) : X.orientationGenerator R (X.emb γ.1) (X.emb δ.1) = wt R X b (el X (ql b γ) * (el X (ql b δ))⁻¹) *
    (X.orientationGenerator R (X.emb (split b γ.1).2.1) (X.emb (split b δ.1).2.1) * X.orientationGenerator R (X.emb (split b γ.1).2.2) (X.emb (split b δ.1).2.2)) := by
  have e (x : Kˣ) : eps p .univ R (princ x) = 1 := by simpa [eps_part ∅] using eps_princ (p := p) (R := R) .univ x
  have t (g : GeneralLinearOver K n × GeneralLinearOver K 1) : tw R X b (el X g) = 1 := by simp [tw, el, X.cls_emb, e]
  rw [← emb_eq, ← emb_eq, ← one_mul (X.orientationGenerator R (X.cell _ _ _) _), ← Units.val_one, ← t (ql b γ), orientation_cell₂, t]
  simp [el, ql, X.cls_emb, e]

end ArtinAllFields.Bd.LatticeCount₂
