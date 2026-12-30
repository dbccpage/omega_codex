import Gln.GaussianModel.ArthurParameters.Statement.Group
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.ExchangeCondition
import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Cartan ι)

def dual : Cartan ι := ⟨C.Aᵀ, C.finite.transpose⟩

def realisation : CartanMatrix.Realisation ι ℤ (ι → ℤ) (ι → ℤ) where
  sRoot i := C.A i
  sCoroot i := Pi.single i 1
  matrix := C.A
  isCartan := C.finite
  pairing := (dotProductEquiv ℤ ι).toLinearMap
  isPerfPair := inferInstance
  pairingMatrix := by simp

def Root : Type := C.realisation.idx
def Weyl : Type := C.realisation.weylGroup

instance : Fintype C.Root := .ofFinite C.realisation.idx
instance : Fintype C.Weyl := .ofFinite C.realisation.weylGroup
instance : DecidableEq C.Root := Classical.decEq _
instance : Group C.Weyl := C.realisation.weylGroup.toGroup
instance : MulAction C.Weyl C.Root where
  smul w α := ⟨_, C.realisation.apply_mem_idx w.2 α.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def simple (i : ι) : C.Root := ⟨_, C.realisation.sPair_mem_idx i⟩

variable {C} (α β : C.Root) (v w : C.Weyl) (μ ν : ι → ℤ) (i : ι)

def Root.wt : ι → ℤ := α.1.1
def Root.co : ι → ℤ := α.1.2
def Root.refl : C.Weyl := ⟨_, C.realisation.reflectionPair_mem α.2⟩
def Weyl.wt : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) := w.1.1
def Weyl.co : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) := w.1.2

variable (C) in
abbrev s : C.Weyl := (C.simple i).refl

@[simp] theorem simple_wt : (C.simple i).wt = C.A i := rfl
@[simp] theorem simple_co : (C.simple i).co = Pi.single i 1 := rfl
@[simp] theorem A_self : C.A i i = 2 := C.finite.diag i
@[simp] theorem Root.smul_wt : (w • α).wt = w.wt α.wt := rfl
@[simp] theorem Root.smul_co : (w • α).co = w.co α.co := rfl
@[simp] theorem Root.wt_co : α.wt ⬝ᵥ α.co = 2 := C.realisation.pairing_fst_snd α.2
theorem Root.refl_wt : α.refl.wt μ = μ - (μ ⬝ᵥ α.co) • α.wt := rfl
theorem Root.refl_co : α.refl.co ν = ν - (α.wt ⬝ᵥ ν) • α.co := rfl
theorem Root.wt_injective : Function.Injective (wt (C := C)) := fun α β h => Subtype.ext (C.realisation.injOn_fst α.2 β.2 h)
theorem Root.co_injective : Function.Injective (co (C := C)) := fun α β h => Subtype.ext (C.realisation.injOn_snd α.2 β.2 h)
theorem Root.wt_ne_zero : α.wt ≠ 0 := fun h => by have := α.wt_co; rw [h] at this; simp at this
theorem Root.co_ne_zero : α.co ≠ 0 := fun h => by have := α.wt_co; rw [h] at this; simp at this

theorem simple_injective : Function.Injective C.simple := fun i j h => by
  simpa [Pi.single_apply] using congr(($h).co i).symm

namespace Weyl
@[simp] theorem one_wt : (1 : C.Weyl).wt μ = μ := rfl
@[simp] theorem one_co : (1 : C.Weyl).co ν = ν := rfl
@[simp] theorem mul_wt : (v * w).wt μ = v.wt (w.wt μ) := rfl
@[simp] theorem mul_co : (v * w).co ν = v.co (w.co ν) := rfl
@[simp] theorem inv_wt_wt : w⁻¹.wt (w.wt μ) = μ := by rw [← mul_wt, inv_mul_cancel, one_wt]
@[simp] theorem wt_inv_wt : w.wt (w⁻¹.wt μ) = μ := by rw [← mul_wt, mul_inv_cancel, one_wt]
@[simp] theorem inv_co_co : w⁻¹.co (w.co ν) = ν := by rw [← mul_co, inv_mul_cancel, one_co]
@[simp] theorem co_inv_co : w.co (w⁻¹.co ν) = ν := by rw [← mul_co, mul_inv_cancel, one_co]
@[simp] theorem wt_co : w.wt μ ⬝ᵥ w.co ν = μ ⬝ᵥ ν := C.realisation.pairing_apply_apply_of_mem_weyl w.2 μ ν
theorem wt_dot : w.wt μ ⬝ᵥ ν = μ ⬝ᵥ w⁻¹.co ν := by rw [← wt_co w μ, co_inv_co]
theorem dot_co : μ ⬝ᵥ w.co ν = w⁻¹.wt μ ⬝ᵥ ν := by rw [wt_dot, inv_inv]

variable {v w} in
theorem ext (h : ∀ μ, v.wt μ = w.wt μ) : v = w :=
  Subtype.ext (C.realisation.eq_of_mem_weylGroup_of_forall_apply_sRoot_eq v.2 w.2 fun _ => h _)

theorem exists_word : ∃ l : List ι, (l.map C.s).prod = w := by
  obtain ⟨w, h⟩ := w
  induction h using CartanMatrix.Realisation.weylGroup.induction with
  | mem i => exact ⟨[i], by simp only [List.map_cons, List.map_nil, List.prod_singleton]; rfl⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ p q =>
    obtain ⟨⟨k, p⟩, l, q⟩ := And.intro p q
    exact ⟨k ++ l, by rw [List.map_append, List.prod_append, p, q]; rfl⟩

@[elab_as_elim] theorem induction {P : C.Weyl → Prop} (one : P 1) (step : ∀ i w, P w → P (C.s i * w)) (w) : P w := by
  obtain ⟨l, rfl⟩ := w.exists_word
  induction l with
  | nil => exact one
  | cons i l ih => exact step i _ ih
end Weyl

namespace Root
theorem exists_simple : ∃ (w : C.Weyl) (i : ι), w • C.simple i = α :=
  let ⟨w, h, i, e⟩ := α.2; ⟨⟨w, h⟩, i, Subtype.ext e⟩

@[elab_as_elim] theorem induction {P : C.Root → Prop} (simple : ∀ i, P (C.simple i)) (step : ∀ i α, P α → P (C.s i • α)) (α) : P α := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  induction w using Weyl.induction with
  | one => exact simple i
  | step j w ih => exact step j _ ih

@[simp] theorem refl_mul_self : α.refl * α.refl = 1 := Weyl.ext fun μ => by simp [refl_wt]; module
@[simp] theorem refl_inv : α.refl⁻¹ = α.refl := inv_eq_of_mul_eq_one_left α.refl_mul_self
@[simp] theorem refl_refl : α.refl • α.refl • β = β := by simp [smul_smul]

instance instNeg : Neg C.Root := ⟨fun α => α.refl • α⟩
@[simp] theorem refl_self : α.refl • α = -α := rfl
@[simp] theorem neg_wt : (-α).wt = -α.wt := by rw [← refl_self, smul_wt, refl_wt, wt_co]; module
@[simp] theorem neg_co : (-α).co = -α.co := by rw [← refl_self, smul_co, refl_co, wt_co]; module
instance : InvolutiveNeg C.Root where neg_neg α := wt_injective (by simp)
@[simp] theorem smul_neg : w • -α = -(w • α) := wt_injective (by simp)
@[simp] theorem refl_neg : (-α).refl = α.refl := Weyl.ext (by simp [refl_wt])
@[simp] theorem neg_ne : -α ≠ α := fun h => by simpa using congr(($h).wt ⬝ᵥ α.co)
theorem refl_smul : (w • α).refl = w * α.refl * w⁻¹ := eq_mul_inv_of_mul_eq (Weyl.ext (by simp [refl_wt]))

theorem pairing_cases : α = β ∨ α = -β ∨ (α.wt ⬝ᵥ β.co, β.wt ⬝ᵥ α.co) ∈
    ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3), (-3, -1)} : Set (ℤ × ℤ)) := by
  refine or_iff_not_imp_left.2 fun p => or_iff_not_imp_left.2 fun q => ?_
  have e (α β : C.Root) : C.realisation.toRootPairing.pairingIn ℤ α β = α.wt ⬝ᵥ β.co :=
    C.realisation.toRootPairing.algebraMap_pairingIn ℤ α β
  rw [← e, ← e]
  exact C.realisation.toRootPairing.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' α β (wt_injective.ne p)
    fun h => q (wt_injective (by rw [neg_wt]; exact h))

variable {α β} in
theorem eq_of_two_le (p : 2 ≤ α.wt ⬝ᵥ β.co) (q : 2 ≤ β.wt ⬝ᵥ α.co) : α = β := by
  obtain h | rfl | h := pairing_cases α β
  · exact h
  · simp at p
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h; omega

variable {α β} in
theorem pairing_pos (p : 0 < α.wt ⬝ᵥ β.co) : 0 < β.wt ⬝ᵥ α.co := by
  obtain rfl | rfl | h := pairing_cases α β
  · exact p
  · simp at p
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h; omega

theorem exists_coeff : ∃ c : ι → ℤ, α.wt = c ᵥ* C.A ∧ ∀ i, (0 ≤ c i ↔ 0 ≤ α.co i) ∧ (0 < c i ↔ 0 < α.co i) := by
  obtain ⟨d, pos, h⟩ := C.finite.exists_posDef
  have symm (i j) : d i * C.A i j = d j * C.A j i := by simpa using h.isHermitian.apply j i
  suffices ∃ (c : ι → ℤ) (m : ℤ), 0 < m ∧ α.wt = c ᵥ* C.A ∧ ∀ i, d i * α.co i = m * c i by
    obtain ⟨c, m, p, e, f⟩ := this
    refine ⟨c, e, fun i => ⟨?_, ?_⟩⟩
    · rw [← mul_nonneg_iff_of_pos_left p, ← f, mul_nonneg_iff_of_pos_left (pos i)]
    · rw [← mul_pos_iff_of_pos_left p, ← f, mul_pos_iff_of_pos_left (pos i)]
  induction α using induction with
  | simple i => exact ⟨Pi.single i 1, d i, pos i, by simp; rfl, fun j => by by_cases e : j = i <;> simp [e]⟩
  | step j α ih =>
    obtain ⟨c, m, p, e, f⟩ := ih
    refine ⟨c - α.wt j • Pi.single j 1, m, p, by simp [refl_wt, sub_vecMul, smul_vecMul, ← e]; rfl, fun i => ?_⟩
    have : d j * (C.A j ⬝ᵥ α.co) = m * α.wt j := by
      simp only [e, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linear_combination C.A i j * f i - α.co i * symm i j
    by_cases e : i = j <;> simp [refl_co, e, mul_sub, f, this]
end Root

variable (C)
def IsDominant : Prop := ∀ i, 0 ≤ C.A i ⬝ᵥ ν
def IsRegular : Prop := ∀ α : C.Root, α.wt ⬝ᵥ ν ≠ 0

def reg : ι → ℤ := C.A.adjugate *ᵥ 1

theorem A_reg : C.A i ⬝ᵥ C.reg = C.A.det := by
  change (C.A *ᵥ C.A.adjugate *ᵥ 1) i = _
  simp [mul_adjugate, smul_mulVec]

theorem A_reg_pos : 0 < C.A i ⬝ᵥ C.reg := C.A_reg i ▸ C.finite.det_pos

def cone : AddSubmonoid (ι → ℤ) where
  carrier := {μ | ∃ c, 0 ≤ c ∧ μ = c ᵥ* C.A}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := fun ⟨c, p, e⟩ ⟨d, q, f⟩ => ⟨c + d, add_nonneg p q, by rw [e, f, add_vecMul]⟩

theorem A_mem_cone : C.A i ∈ C.cone := ⟨Pi.single i 1, by simp, by simp; rfl⟩

theorem vecMul_injective : Function.Injective (· ᵥ* C.A) := fun c d h =>
  sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero C.finite.det_pos.ne' (by simpa [sub_vecMul, sub_eq_zero] using h))

variable {C}
def Root.Pos : Prop := 0 < α.wt ⬝ᵥ C.reg
instance : DecidablePred (Root.Pos (C := C)) := fun _ => Int.decLt _ _

@[simp] theorem simple_pos : (C.simple i).Pos := C.A_reg_pos i

variable {α β μ ν i}
theorem IsDominant.nonneg (d : C.IsDominant ν) (h : μ ∈ C.cone) : 0 ≤ μ ⬝ᵥ ν := by
  obtain ⟨c, p, rfl⟩ := h
  rw [← dotProduct_mulVec]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (p i) (d i)

theorem cone_pos (d : ∀ i, 0 < C.A i ⬝ᵥ ν) (h : μ ∈ C.cone) (ne : μ ≠ 0) : 0 < μ ⬝ᵥ ν := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨i, h⟩ := Function.ne_iff.1 (show c ≠ 0 by rintro rfl; simp at ne)
  rw [← dotProduct_mulVec]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p i) (d i).le) ⟨i, by simp, mul_pos ((p i).lt_of_ne' h) (d i)⟩

theorem exists_apply_pos {c : ι → ℤ} (p : 0 ≤ c) (ne : c ≠ 0) : ∃ i, 0 < c i ∧ 0 < (c ᵥ* C.A) i := by
  obtain ⟨d, pos, h⟩ := C.finite.transpose.exists_posDef
  have := h.dotProduct_mulVec_pos ne
  rw [← mulVec_mulVec, mulVec_transpose] at this
  contrapose! this
  refine Finset.sum_nonpos fun i _ => ?_
  obtain e | e := (show 0 ≤ c i from p i).eq_or_lt
  · simp [← e]
  · rw [mulVec_diagonal]
    exact mul_nonpos_of_nonneg_of_nonpos e.le (mul_nonpos_of_nonneg_of_nonpos (pos i).le (this i e))

namespace Root
theorem eq_simple (p : 0 < α.co i) (q : ∀ j ≠ i, α.co j ≤ 0) : α = C.simple i := by
  obtain ⟨c, e, h⟩ := α.exists_coeff
  have key (x y : ι → ℤ) (p : 0 < x i) (q : ∀ j ≠ i, x j ≤ 0) (p' : y i = 2) (q' : ∀ j ≠ i, y j ≤ 0) : 2 ≤ x ⬝ᵥ y := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), p']
    exact le_add_of_le_of_nonneg (by omega) (Finset.sum_nonneg fun j m =>
      mul_nonneg_of_nonpos_of_nonpos (q j (Finset.ne_of_mem_erase m)) (q' j (Finset.ne_of_mem_erase m)))
  refine eq_of_two_le ?_ ?_
  · rw [simple_co, dotProduct_single_one, e]
    exact key _ _ ((h i).2.2 p) (fun j ne => by have := h j; have := q j ne; omega) (A_self i) fun j => C.finite.offDiag_nonpos j i
  · rw [dotProduct_comm]
    exact key _ _ p q (A_self i) fun j ne => C.finite.offDiag_nonpos i j ne.symm

theorem co_smul_nonneg (p : 0 ≤ α.co) (ne : α ≠ C.simple i) : 0 ≤ (C.s i • α).co := by
  have q (j) (h : j ≠ i) : 0 ≤ (C.s i • α).co j := by simpa [refl_co, h] using p j
  refine fun j => if h : j = i then not_lt.1 fun l => ne ?_ else q j h
  have : -(C.s i • α) = C.simple i := eq_simple (by simpa [h] using l) fun j h => by simpa using q j h
  simpa using congr(C.s i • $this)

variable (α) in
theorem co_nonneg_or : 0 ≤ α.co ∨ 0 ≤ (-α).co := by
  have key (i) (α : C.Root) (p : 0 ≤ α.co) : 0 ≤ (C.s i • α).co ∨ 0 ≤ (-(C.s i • α)).co :=
    if h : α = C.simple i then by simp [h] else .inl (co_smul_nonneg p h)
  induction α using induction with
  | simple i => simp
  | step i α ih => exact ih.elim (key i α) fun p => by simpa [or_comm] using key i _ p

theorem mem_cone_of_co (p : 0 ≤ α.co) : α.wt ∈ C.cone := let ⟨c, e, h⟩ := α.exists_coeff; ⟨c, fun i => (h i).1.2 (p i), e⟩
theorem pos_of_co (p : 0 ≤ α.co) : α.Pos := cone_pos C.A_reg_pos (mem_cone_of_co p) α.wt_ne_zero

@[simp] theorem neg_pos : (-α).Pos ↔ ¬α.Pos :=
  ⟨by simp [Pos]; omega, (α.co_nonneg_or.imp pos_of_co pos_of_co).resolve_left⟩

theorem pos_iff_co : α.Pos ↔ 0 ≤ α.co := ⟨fun p => α.co_nonneg_or.resolve_right fun q => neg_pos.1 (pos_of_co q) p, pos_of_co⟩
theorem Pos.mem_cone (p : α.Pos) : α.wt ∈ C.cone := mem_cone_of_co (pos_iff_co.1 p)
theorem Pos.smul (p : α.Pos) (ne : α ≠ C.simple i) : (C.s i • α).Pos := pos_of_co (co_smul_nonneg (pos_iff_co.1 p) ne)
end Root

variable (C)
theorem isRegular_reg : C.IsRegular C.reg := fun α h => by simpa [Root.Pos, h] using α.neg_pos

theorem exists_dominant (ν) : ∃ w : C.Weyl, C.IsDominant (w.co ν) := by
  obtain ⟨w, h⟩ := Finite.exists_max fun w : C.Weyl => 1 ⬝ᵥ w.co ν
  exact ⟨w, fun i => by simpa [Root.refl_co] using h (C.s i * w)⟩

theorem exists_dominant_wt (μ) : ∃ w : C.Weyl, 0 ≤ w.wt μ := by
  obtain ⟨w, h⟩ := Finite.exists_max fun w : C.Weyl => w.wt μ ⬝ᵥ C.reg
  exact ⟨w, fun i => by simpa [Root.refl_wt, C.A_reg_pos] using h (C.s i * w)⟩

variable {C}
theorem IsRegular.neg (h : C.IsRegular ν) : C.IsRegular (-ν) := fun α => by simpa using h α
theorem IsRegular.co (h : C.IsRegular ν) : C.IsRegular (w.co ν) := fun α => by rw [Weyl.dot_co]; exact h (w⁻¹ • α)

theorem IsRegular.exists_weyl (h : C.IsRegular ν) : ∃ w : C.Weyl, ∀ α : C.Root, α.Pos → 0 < (w • α).wt ⬝ᵥ ν := by
  obtain ⟨w, d⟩ := C.exists_dominant ν
  exact ⟨w⁻¹, fun α p => lt_of_le_of_ne' (by simpa [Weyl.wt_dot] using d.nonneg p.mem_cone) (h _)⟩

@[elab_as_elim] theorem Weyl.pos_induction {P : C.Weyl → Prop} (one : P 1)
    (step : ∀ w i, (w • C.simple i).Pos → P w → P (w * C.s i)) (w) : P w := by
  obtain ⟨l, rfl⟩ := w.exists_word
  refine word_induction (s := C.s) (P := fun l => P (l.map C.s).prod) (fun _ _ => Root.Pos.smul) simple_pos one
    (fun l i p h => by simpa using step _ i p h) (fun l₁ j l₂ i e h => ?_) l
  have : C.s j = _ := e ▸ Root.refl_smul _ _
  simpa [this, mul_assoc] using h

theorem Weyl.eq_one_of_pos (h : ∀ i, (w • C.simple i).Pos) : w = 1 := by
  induction w using Weyl.pos_induction with
  | one => rfl
  | step w i p => simpa [mul_smul, p] using h i

theorem IsDominant.co_le (d : C.IsDominant ν) : w.co ν ≤ ν := by
  induction w using Weyl.pos_induction with
  | one => rfl
  | step w i p ih => exact le_trans (by simpa [Root.refl_co] using smul_nonneg (d i) (Root.pos_iff_co.1 p)) ih

theorem IsDominant.co_eq (d : C.IsDominant ν) (e : C.IsDominant (w.co ν)) : w.co ν = ν :=
  (d.co_le w).antisymm (by simpa using e.co_le w⁻¹)

theorem sub_wt_mem_cone (d : 0 ≤ μ) : μ - w.wt μ ∈ C.cone := by
  induction w using Weyl.pos_induction with
  | one => simp
  | step w i p ih =>
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (d i)
    convert add_mem ih (nsmul_mem p.mem_cone k) using 1
    simp [Root.refl_wt, e]; abel

end ArthurParameters.Cartan
