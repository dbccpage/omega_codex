import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] {n : ℕ}
open Classical in
def toGL (b : Matrix (Fin n) (Fin n) R) : GL (Fin n) R := if h : IsUnit b then h.unit else 1
theorem toGL_val {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : (toGL b).val = b := by simp [toGL, h]
theorem toGL_coe (a : GL (Fin n) R) : toGL a.val = a := Units.ext (toGL_val a.isUnit)
theorem toGL_not {b : Matrix (Fin n) (Fin n) R} (h : ¬ IsUnit b) : toGL b = 1 := by simp [toGL, h]
theorem unit_open : IsOpen {b : Matrix (Fin n) (Fin n) R | IsUnit b} := by
  simp only [Matrix.isUnit_iff_isUnit_det]
  exact Units.isOpen.preimage (continuous_id.matrix_det)
theorem inv_contAt {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : ContinuousAt (fun c : Matrix (Fin n) (Fin n) R => c⁻¹) b := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 h
  exact continuousAt_matrix_inv _ (hu ▸ NormedRing.inverse_continuousAt u)
theorem toGL_contAt {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : ContinuousAt toGL b := by
  rw [gl_closedEmb.isInducing.continuousAt_iff]
  refine (continuousAt_id.prodMk (inv_contAt h)).congr ?_
  filter_upwards [unit_open.mem_nhds h] with c hc
  simp only [Function.comp, id, Matrix.coe_units_inv, toGL_val hc]
def Cell (n : ℕ) (R : Type) [CommRing R] : Set (Sp n R) := {g | IsUnit g.val.toBlocks₂₁}
def piC (g : Sp n R) : Matrix (Fin n) (Fin n) R := (g.val.toBlocks₂₁)⁻¹ * g.val.toBlocks₂₂
def openCellLeviPart (g : Sp n R) : GL (Fin n) R := invTranspose (toGL (-g.val.toBlocks₂₁))
theorem continuous_toBlocks_lowerLeft : Continuous fun g : Sp n R => g.val.toBlocks₂₁ := continuous_matrix fun _ _ => continuous_symplectic_entry _ _
theorem continuous_toBlocks_lowerRight : Continuous fun g : Sp n R => g.val.toBlocks₂₂ := continuous_matrix fun _ _ => continuous_symplectic_entry _ _
theorem Cell_open : IsOpen (Cell n R) := unit_open.preimage continuous_toBlocks_lowerLeft
theorem invTranspose_invTranspose (a : GL (Fin n) R) : invTranspose (invTranspose a) = a := Units.ext (by simp [invTranspose])
theorem invTranspose_mul (a a' : GL (Fin n) R) : invTranspose (a * a') = invTranspose a * invTranspose a' := Units.ext (by simp [invTranspose])
theorem continuous_invTranspose₂ : Continuous (invTranspose : GL (Fin n) R → _) :=
  cont_gl (fun i j => gl_inv_entry_cont j i) fun i j => gl_entry_cont j i
theorem continuousOn_openCellCoordinate : ContinuousOn (piC : Sp n R → _) (Cell n R) := fun g hg =>
  ((ContinuousAt.comp (f := fun g : Sp n R => g.val.toBlocks₂₁) (inv_contAt hg) continuous_toBlocks_lowerLeft.continuousAt).mul
    continuous_toBlocks_lowerRight.continuousAt).continuousWithinAt
theorem continuousOn_openCellLeviPart : ContinuousOn (openCellLeviPart : Sp n R → _) (Cell n R) := fun g hg =>
  (continuous_invTranspose₂.continuousAt.comp (ContinuousAt.comp (f := fun g : Sp n R => -g.val.toBlocks₂₁)
    (toGL_contAt (IsUnit.neg hg)) continuous_toBlocks_lowerLeft.neg.continuousAt)).continuousWithinAt
theorem low_P (a : GL (Fin n) R) (b : Sym n R) (g : Sp n R) :
    (mS a * nS b * g).val.toBlocks₂₁ = (invTranspose a).val * g.val.toBlocks₂₁ ∧
    (mS a * nS b * g).val.toBlocks₂₂ = (invTranspose a).val * g.val.toBlocks₂₂ := by
  have : (mS a * nS b * g).val = (mS a * nS b).val * g.val := rfl
  rw [this, siegelLevi_mul_siegelUnipotent_val, ← fromBlocks_toBlocks g.val, fromBlocks_multiply]
  simp [invTranspose]
theorem Cell_P (a : GL (Fin n) R) (b : Sym n R) (g : Sp n R) : mS a * nS b * g ∈ Cell n R ↔ g ∈ Cell n R := by
  simp only [Cell, Set.mem_ofPred_eq, (low_P a b g).1, Units.isUnit_units_mul]
theorem openCellCoordinate_parabolic_mul (a : GL (Fin n) R) (b : Sym n R) (g : Sp n R) : piC (mS a * nS b * g) = piC g := by
  simp only [piC, (low_P a b g).1, (low_P a b g).2, Matrix.mul_inv_rev]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (invTranspose a).val, ← Matrix.coe_units_inv, Units.inv_mul, Matrix.one_mul]
theorem openCellLeviPart_parabolic_mul (a : GL (Fin n) R) (b : Sym n R) {g : Sp n R} (hg : g ∈ Cell n R) :
    openCellLeviPart (mS a * nS b * g) = a * openCellLeviPart g := by
  have h : IsUnit (-g.val.toBlocks₂₁) := IsUnit.neg hg
  have : toGL (-(mS a * nS b * g).val.toBlocks₂₁) = invTranspose a * toGL (-g.val.toBlocks₂₁) := by
    rw [← toGL_coe (invTranspose a * _), (low_P a b g).1, Units.val_mul, toGL_val h, Matrix.mul_neg]
  rw [openCellLeviPart, this, invTranspose_mul, invTranspose_invTranspose, openCellLeviPart]
theorem lowerBlocks_weyl_mul_unipotent (β : Sym n R) : (wSp n R * nS β).val.toBlocks₂₁ = -1 ∧ (wSp n R * nS β).val.toBlocks₂₂ = -β.1 := by
  have : (wSp n R * nS β).val = (wSp n R).val * (nS β).val := rfl
  rw [this, wSp_val, siegelUnipotent_val, fromBlocks_multiply]; simp
theorem weyl_mul_unipotent_mem_cell (β : Sym n R) : wSp n R * nS β ∈ Cell n R := by
  simp only [Cell, Set.mem_ofPred_eq, (lowerBlocks_weyl_mul_unipotent β).1]; exact isUnit_one.neg
theorem openCellCoordinate_weyl_mul_unipotent (β : Sym n R) : piC (wSp n R * nS β) = β.1 := by
  have : (-1 : Matrix (Fin n) (Fin n) R)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  rw [piC, (lowerBlocks_weyl_mul_unipotent β).1, (lowerBlocks_weyl_mul_unipotent β).2, this]; simp
theorem openCellLeviPart_weyl_mul_unipotent (β : Sym n R) : openCellLeviPart (wSp n R * nS β) = 1 := by
  rw [openCellLeviPart, (lowerBlocks_weyl_mul_unipotent β).1, neg_neg, ← Units.val_one, toGL_coe]; exact Units.ext (by simp [invTranspose])
theorem w_mem : wSp n R ∈ Cell n R := by simpa using weyl_mul_unipotent_mem_cell (n := n) (R := R) 0
theorem openCellCoordinate_weyl : piC (wSp n R) = 0 := by simpa using openCellCoordinate_weyl_mul_unipotent (n := n) (R := R) 0
theorem openCellLeviPart_weyl : openCellLeviPart (wSp n R) = 1 := by simpa using openCellLeviPart_weyl_mul_unipotent (n := n) (R := R) 0
theorem cell_dec {g : Sp n R} (hg : g ∈ Cell n R) :
    ∃ b β : Sym n R, β.1 = piC g ∧ g = mS (openCellLeviPart g) * nS b * (wSp n R * nS β) := by
  obtain ⟨a, b, β, rfl⟩ := exists_bigcell hg
  refine ⟨b, β, ?_, ?_⟩
  · rw [mul_assoc, openCellCoordinate_parabolic_mul, openCellCoordinate_weyl_mul_unipotent]
  · rw [mul_assoc, openCellLeviPart_parabolic_mul _ _ (weyl_mul_unipotent_mem_cell β), openCellLeviPart_weyl_mul_unipotent, mul_one]
theorem cut_closed {K : Set (Matrix (Fin n) (Fin n) R)} (hK : IsCompact K) :
    IsClosed {g | g ∈ Cell n R ∧ piC g ∈ K} := by
  have e : {g | g ∈ Cell n R ∧ piC g ∈ K} = Prod.fst '' {p : Sp n R × K |
      p.1.val.toBlocks₂₂ = p.1.val.toBlocks₂₁ * p.2.1} := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(g, ⟨_, h2⟩), ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, piC]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), Matrix.one_mul]
    · rintro ⟨⟨g, β⟩, h, rfl⟩
      simp only [Set.mem_ofPred_eq] at h
      have h1 : g ∈ Cell n R := by
        have : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
        rw [← fromBlocks_toBlocks g.val, ← fromBlocks_toBlocks (g⁻¹).val, fromBlocks_multiply] at this
        have := congrArg toBlocks₂₂ this
        rw [toBlocks_fromBlocks₂₂, h, Matrix.mul_assoc, ← Matrix.mul_add] at this
        have h1 : (1 : Mat n R).toBlocks₂₂ = 1 := by rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
        rw [h1] at this
        exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse this)
      refine ⟨h1, ?_⟩
      simp only [piC, h]
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), Matrix.one_mul]
      exact β.2
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [e]
  refine isClosedMap_fst_of_compactSpace _ (isClosed_eq (continuous_toBlocks_lowerRight.comp continuous_fst) ?_)
  exact (continuous_toBlocks_lowerLeft.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
theorem cut_cont {κ : Matrix (Fin n) (Fin n) R → ℂ} (hκ : Continuous κ) (hs : HasCompactSupport κ)
    {G : Sp n R → ℂ} (hG : ContinuousOn G (Cell n R)) :
    Continuous ((Cell n R).indicator fun g => κ (piC g) * G g) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases hg : g ∈ Cell n R
  · refine (((hκ.comp_continuousOn continuousOn_openCellCoordinate).mul hG).continuousAt (Cell_open.mem_nhds hg)).congr ?_
    filter_upwards [Cell_open.mem_nhds hg] with x hx
    simp [hx]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(cut_closed hs).isOpen_compl.mem_nhds (fun h => hg h.1)] with x hx
    by_cases h : x ∈ Cell n R
    · simp [h, image_eq_zero_of_notMem_tsupport (fun h' => hx ⟨h, h'⟩)]
    · simp [h]
end SymplecticTransfer.E5
