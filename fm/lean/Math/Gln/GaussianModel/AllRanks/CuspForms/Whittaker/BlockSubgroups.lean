import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerLatticeSupport
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Parabolic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp.Bessel
open RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix
variable {n m k k' : ℕ} {R S : Type} [CommRing R] [CommRing S] {g : GL (Fin n) R} {l : Fin n}

def diagGL : (Fin n → Rˣ) →* GL (Fin n) R := (Units.map (diagonalRingHom (Fin n) R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem coe_diagGL (a : Fin n → Rˣ) : (diagGL a).1 = diagonal fun i => (a i).1 := rfl
theorem det_diagGL (a : Fin n → Rˣ) : GeneralLinearGroup.det (diagGL a) = ∏ i, a i := Units.ext (by simp [coe_diagGL])

theorem continuous_diagGL [TopologicalSpace R] : Continuous (diagGL (n := n) (R := R)) := Units.continuous_iff.2
  ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal,
    (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal⟩

variable (n R) in
def block (k : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i : Fin n, k ≤ i → Pi.single i 1 ᵥ* g.1 = Pi.single i 1 ∧ g.1 *ᵥ Pi.single i 1 = Pi.single i 1}
  one_mem' _ _ := ⟨vecMul_one _, one_mulVec _⟩
  mul_mem' a b i l := by simp only [Units.val_mul, ← vecMul_vecMul, ← mulVec_mulVec, a i l, b i l, and_self]
  inv_mem' a i l := ⟨by conv_lhs => rw [← (a i l).1, vecMul_vecMul, Units.mul_inv, vecMul_one],
    by conv_lhs => rw [← (a i l).2, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩

theorem mem_block : g ∈ block n R k ↔ ∀ i j : Fin n, k ≤ i ∨ k ≤ j → g i j = if i = j then 1 else 0 := by
  change (∀ _, _) ↔ _
  simp only [single_one_vecMul, mulVec_single_one, funext_iff, row_apply, col_apply, Pi.single_apply]
  grind

theorem block_mono (l : k ≤ k') : block n R k ≤ block n R k' := fun _ m i h => m i (l.trans h)

theorem map_mem_block (f : R →+* S) (m : g ∈ block n R k) : GeneralLinearGroup.map f g ∈ block n S k :=
  mem_block.2 fun i j l => (congrArg f (mem_block.1 m i j l)).trans (by simp)

theorem isClosed_block [TopologicalSpace R] [T2Space R] : IsClosed (block n R k : Set (GL (Fin n) R)) := by
  simp only [← SetLike.setOfPred_mem_eq, mem_block, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem column_apply (x : Fin n → R) (i j) : column l x i j = (if i = j then 1 else 0) + if i < l ∧ j = l then x i else 0 := by
  rw [column, unipotent_apply]; grind

theorem column_mem_block (x : Fin n → R) : column l x ∈ block n R (l + 1) := mem_block.2 fun i j h => by rw [column_apply]; grind

theorem single_vecMul_column (x : Fin n → R) : Pi.single l 1 ᵥ* (column l x).1 = Pi.single l 1 := by
  ext j; simp [column_apply, Pi.single_apply, eq_comm]

theorem block_mulVec (m : g ∈ block n R k) (x) {i : Fin n} (h : k ≤ i) : (g.1 *ᵥ x) i = x i := by
  rw [← single_one_dotProduct i (g.1 *ᵥ x), dotProduct_mulVec, (m i h).1, single_one_dotProduct]

theorem block_mul_column (m : g ∈ block n R l) (x) : g * column l x = column l (g.1 *ᵥ x) * g := by
  have : g.1 *ᵥ cut l x = cut l (g.1 *ᵥ x) := funext fun i => by
    obtain h | h := lt_or_ge i l
    · simp only [cut, h, ite_true, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by have := mem_block.1 m i j; grind
    · simp [block_mulVec m _ h, cut, h.not_gt]
  ext1
  simp only [Units.val_mul, column_val, mul_add, add_mul, mul_one, one_mul, mul_vecMulVec, vecMulVec_mul, this, (m l le_rfl).1]

theorem column_mul_apply (x : Fin n → R) (g : GL (Fin n) R) (i j) : (column l x * g) i j = g i j + cut l x i * g l j := by
  simp [column_val, add_mul, vecMulVec_mul, vecMulVec_apply]

theorem exists_column_mul (m : g ∈ block n R (l + 1)) (e : Pi.single l 1 ᵥ* g.1 = Pi.single l 1) :
    ∃ v, (∀ i, l ≤ i → v i = 0) ∧ column l v * g ∈ block n R l := by
  refine ⟨cut l (-g · l), fun i h => ite_eq_right h.not_gt, mem_block.2 fun i j h => ?_⟩
  have := mem_block.1 m i j
  replace e := congrFun e j
  simp only [single_one_vecMul, row_apply, Pi.single_apply] at e
  simp only [column_mul_apply, cut]
  grind

def ratios (l : Fin n) (a : Fin n → Rˣ) : GL (Fin n) R := diagGL fun i => if i < l then a l / a i else 1

theorem ratios_mem_block (a : Fin n → Rˣ) : ratios l a ∈ block n R l := mem_block.2 fun i j h => by
  rw [ratios, coe_diagGL, diagonal_apply]
  exact ite_congr rfl (fun _ => by rw [ite_eq_right (by omega)]; rfl) fun _ => rfl

theorem column_mul_diagGL (a : Fin n → Rˣ) (x) : column l x * diagGL a = diagGL a * column l ((ratios l a).1 *ᵥ x) := by
  ext i j
  simp only [Units.val_mul, coe_diagGL, mul_diagonal, diagonal_mul, column_apply, ratios, mulVec_diagonal]
  split_ifs <;> simp_all [← mul_assoc, ← Units.val_mul, mul_comm]

def up : GL (Fin m) R →* GL (Fin (m + 1)) R := Constant.levi.comp (.inl ..)

theorem coe_up (y : GL (Fin m) R) : (up y).1 = Constant.blocks y.1 0 0 1 := rfl
theorem up_injective : Function.Injective (up (m := m) (R := R)) := fun _ _ e => Units.ext (by simpa [coe_up] using congr($e.1))
theorem map_up (f : R →+* S) (y : GL (Fin m) R) : GeneralLinearGroup.map f (up y) = up (GeneralLinearGroup.map f y) := by simp [up, Constant.map_levi]
theorem det_up (y : GL (Fin m) R) : GeneralLinearGroup.det (up y) = GeneralLinearGroup.det y := by simp [up]

theorem continuous_up [TopologicalSpace R] [IsTopologicalRing R] : Continuous (up (m := m) (R := R)) :=
  Constant.continuous_levi.comp (Continuous.prodMk_left 1)

theorem castAdd_ne (i : Fin m) (j : Fin 1) : i.castAdd 1 ≠ j.natAdd m := Fin.ne_of_lt (i.2.trans_le (m.le_add_right _))

theorem mem_block_last {g : GL (Fin (m + 1)) R} : g ∈ block (m + 1) R m ↔ ∃ y, up y = g := by
  have : g ∈ block (m + 1) R m ↔ ∃ A, g.1 = Constant.blocks A 0 0 1 := by
    obtain ⟨A, B, C, D, e⟩ := Constant.exists_blocks g.1
    simp only [mem_block, e, Constant.blocks_inj, exists_eq_left', Fin.forall_fin_add (m := m) (n := 1), Constant.blocks_apply, castAdd_ne,
      Ne.symm (castAdd_ne _ _)]
    simp [← Matrix.ext_iff, fun i : Fin m => i.2.not_ge]
  rw [this]
  refine ⟨fun ⟨A, e⟩ => ⟨.mk'' A ?_, Units.ext e.symm⟩, fun ⟨y, e⟩ => ⟨y, congr($e.symm.1)⟩⟩
  simpa [e, Constant.det_blocks] using isUnits_det_units g

theorem exists_diagGL_up (a : Fin (m + 1) → Rˣ) : ∃ b z, ∀ y, diagGL a * up y = up (b * y) * z := by
  obtain ⟨p, e⟩ : ∃ p, diagGL a = Constant.levi p := by
    refine ⟨(diagGL (a <| ·.castAdd 1), diagGL (a <| ·.natAdd m)), ?_⟩
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Constant.coe_levi, Constant.blocks_apply, coe_diagGL, diagonal_apply, castAdd_ne, Ne.symm (castAdd_ne _ _)] <;> simp
  exact ⟨p.1, Constant.levi (1, p.2), fun y => by simp only [e, up, MonoidHom.comp_apply, ← map_mul]; simp [Prod.mul_def]⟩

end Grand.Cusp.Bessel
