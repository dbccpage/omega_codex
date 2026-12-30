import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber

open Matrix

variable {m α R : Type} [Fintype m] [DecidableEq m] [LinearOrder α] [CommRing R]

theorem toSquareBlock_mul_of_blockTriangular {M N : Matrix m m R} {b : m → α} (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) (c : α) :
    (M * N).toSquareBlock b c = M.toSquareBlock b c * N.toSquareBlock b c := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [toSquareBlock_def, of_apply, mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k => b k = c)) (by simp) (fun k => M i k * N k j)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have hk' : b k ≠ c := by simpa using hk
  rcases lt_or_gt_of_ne hk' with h | h
  · rw [hM (by rw [hi]; exact h), zero_mul]
  · rw [hN (by rw [hj]; exact h), mul_zero]

theorem toSquareBlock_one (b : m → α) (c : α) : (1 : Matrix m m R).toSquareBlock b c = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [toSquareBlock_def, one_apply, Subtype.ext_iff]

theorem blockTriangular_inv_unit {b : m → α} {q : GL m R} (h : (q : Matrix m m R).BlockTriangular b) :
    ((q⁻¹ : GL m R) : Matrix m m R).BlockTriangular b := by
  rw [coe_units_inv]
  haveI := q.invertible
  exact blockTriangular_inv_of_blockTriangular h

variable (b : m → α)

def blockTriangularUnitsSubgroup (R : Type) [CommRing R] : Subgroup (GL m R) where
  carrier := {q | (q : Matrix m m R).BlockTriangular b}
  one_mem' := by simpa using (blockTriangular_one : (1 : Matrix m m R).BlockTriangular b)
  mul_mem' := fun {x y} hx hy => by simpa using BlockTriangular.mul hx hy
  inv_mem' := fun {x} hx => blockTriangular_inv_unit hx

def bdiag (d : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) : Matrix m m R :=
  Matrix.of fun i j => if h : b j = b i then d (b i) ⟨i, rfl⟩ ⟨j, h⟩ else 0

theorem bdiag_apply_of (d : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) {i j : m} {c : α} (hi : b i = c) (hj : b j = c) :
    bdiag b d i j = d c ⟨i, hi⟩ ⟨j, hj⟩ := by
  subst hi
  simp [bdiag, hj]

theorem bdiag_apply_ne (d : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) {i j : m} (h : b i ≠ b j) :
    bdiag b d i j = 0 := by
  simp [bdiag, Ne.symm h]

theorem blockTriangular_bdiag (d : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) : (bdiag b d).BlockTriangular b :=
  fun _ _ h => bdiag_apply_ne b d h.ne'

theorem toSquareBlock_bdiag (d : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) (c : α) : (bdiag b d).toSquareBlock b c = d c := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [toSquareBlock_def, bdiag_apply_of b d hi hj]

theorem bdiag_mul (d e : ∀ c : α, Matrix {i // b i = c} {i // b i = c} R) :
    bdiag b (fun c => d c * e c) = bdiag b d * bdiag b e := by
  ext i j
  by_cases h : b i = b j
  · rw [bdiag_apply_of b _ rfl h.symm]
    have := congrFun (congrFun (toSquareBlock_mul_of_blockTriangular (blockTriangular_bdiag b d) (blockTriangular_bdiag b e) (b i)) ⟨i, rfl⟩) ⟨j, h.symm⟩
    rw [toSquareBlock_bdiag, toSquareBlock_bdiag] at this
    simpa [toSquareBlock_def] using this.symm
  · rw [bdiag_apply_ne b _ h, mul_apply]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hk : b i = b k
    · rw [bdiag_apply_ne b e (fun e' => h (hk.trans e')), mul_zero]
    · rw [bdiag_apply_ne b d hk, zero_mul]

theorem bdiag_one : bdiag b (fun c => (1 : Matrix {i // b i = c} {i // b i = c} R)) = 1 := by
  ext i j
  by_cases h : b i = b j
  · rw [bdiag_apply_of b _ rfl h.symm]
    simp [one_apply, Subtype.ext_iff]
  · rw [bdiag_apply_ne b _ h]
    simp [one_apply, show i ≠ j from fun e => h (e ▸ rfl)]

def bdU (R : Type) [CommRing R] : (∀ c : α, GL {i // b i = c} R) →* GL m R where
  toFun d := ⟨bdiag b (fun c => ((d c : GL _ R) : Matrix _ _ R)), bdiag b (fun c => (((d c)⁻¹ : GL _ R) : Matrix _ _ R)),
    by rw [← bdiag_mul]; simp only [Units.mul_inv]; exact bdiag_one b,
    by rw [← bdiag_mul]; simp only [Units.inv_mul]; exact bdiag_one b⟩
  map_one' := by ext1; simp only [Pi.one_apply, Units.val_one]; exact bdiag_one b
  map_mul' d e := by ext1; simp only [Pi.mul_apply, Units.val_mul]; exact bdiag_mul b _ _

theorem coe_blockDiagonalUnit (d : ∀ c : α, GL {i // b i = c} R) :
    ((bdU b R d : GL m R) : Matrix m m R) = bdiag b (fun c => ((d c : GL _ R) : Matrix _ _ R)) := rfl

theorem coe_blockDiagonalUnit_inv (d : ∀ c : α, GL {i // b i = c} R) :
    (((bdU b R d)⁻¹ : GL m R) : Matrix m m R) = bdiag b (fun c => (((d c)⁻¹ : GL _ R) : Matrix _ _ R)) := rfl

theorem blockDiagonalUnit_mem_blockTriangularSubgroup (d : ∀ c : α, GL {i // b i = c} R) : bdU b R d ∈ blockTriangularUnitsSubgroup b R := by
  show ((bdU b R d : GL m R) : Matrix m m R).BlockTriangular b
  rw [coe_blockDiagonalUnit]; exact blockTriangular_bdiag b _

theorem toSquareBlock_blockDiagonalUnit (d : ∀ c : α, GL {i // b i = c} R) (c : α) :
    ((bdU b R d : GL m R) : Matrix m m R).toSquareBlock b c = d c := by
  rw [coe_blockDiagonalUnit, toSquareBlock_bdiag]

def lev {q : GL m R} (h : q ∈ blockTriangularUnitsSubgroup b R) (c : α) : GL {i // b i = c} R :=
  ⟨(q : Matrix m m R).toSquareBlock b c, ((q⁻¹ : GL m R) : Matrix m m R).toSquareBlock b c,
    by rw [← toSquareBlock_mul_of_blockTriangular h (blockTriangular_inv_unit h)]; simp [toSquareBlock_one],
    by rw [← toSquareBlock_mul_of_blockTriangular (blockTriangular_inv_unit h) h]; simp [toSquareBlock_one]⟩

theorem lev_val {q : GL m R} (h : q ∈ blockTriangularUnitsSubgroup b R) (c : α) : ((lev b h c : GL _ R) : Matrix _ _ R) = (q : Matrix m m R).toSquareBlock b c := rfl

def blockUnipotentMatrices (R : Type) [CommRing R] : Set (GL m R) := {q | q ∈ blockTriangularUnitsSubgroup b R ∧ ∀ c, (q : Matrix m m R).toSquareBlock b c = 1}

theorem mem_blockTriangularSubgroup_of_blockUnipotent {q : GL m R} (h : q ∈ blockUnipotentMatrices b R) : q ∈ blockTriangularUnitsSubgroup b R := h.1

theorem inv_levi_mul_mem_blockUnipotentMatrices {q : GL m R} (h : q ∈ blockTriangularUnitsSubgroup b R) : (bdU b R (lev b h))⁻¹ * q ∈ blockUnipotentMatrices b R := by
  refine ⟨mul_mem (inv_mem (blockDiagonalUnit_mem_blockTriangularSubgroup b _)) h, fun c => ?_⟩
  rw [Units.val_mul, toSquareBlock_mul_of_blockTriangular (blockTriangular_inv_unit (blockDiagonalUnit_mem_blockTriangularSubgroup b _)) h, coe_blockDiagonalUnit_inv, toSquareBlock_bdiag, ← lev_val b h c, ← Units.val_mul, inv_mul_cancel,
    Units.val_one]

theorem conj_mem_blockUnipotentMatrices {p u : GL m R} (hp : p ∈ blockTriangularUnitsSubgroup b R) (hu : u ∈ blockUnipotentMatrices b R) : p * u * p⁻¹ ∈ blockUnipotentMatrices b R := by
  refine ⟨mul_mem (mul_mem hp hu.1) (inv_mem hp), fun c => ?_⟩
  rw [Units.val_mul, Units.val_mul, toSquareBlock_mul_of_blockTriangular (BlockTriangular.mul hp hu.1) (blockTriangular_inv_unit hp), toSquareBlock_mul_of_blockTriangular hp hu.1, hu.2 c, mul_one,
    ← toSquareBlock_mul_of_blockTriangular hp (blockTriangular_inv_unit hp), ← Units.val_mul, mul_inv_cancel, Units.val_one, toSquareBlock_one]

theorem mul_mem_blockUnipotentMatrices {u v : GL m R} (hu : u ∈ blockUnipotentMatrices b R) (hv : v ∈ blockUnipotentMatrices b R) : u * v ∈ blockUnipotentMatrices b R := by
  refine ⟨mul_mem hu.1 hv.1, fun c => ?_⟩
  rw [Units.val_mul, toSquareBlock_mul_of_blockTriangular hu.1 hv.1, hu.2 c, hv.2 c, mul_one]

def blockUnipotentOf (x : m → m → R) : Matrix m m R := 1 + Matrix.of fun i j => if b i < b j then x i j else 0

theorem blockTriangular_blockUnipotentOf (x : m → m → R) : (blockUnipotentOf b x).BlockTriangular b := by
  intro i j h
  have hij : i ≠ j := fun e => (lt_irrefl (b i)) (e ▸ h)
  simp [blockUnipotentOf, one_apply, hij, not_lt_of_gt h]

theorem toSquareBlock_blockUnipotentOf (x : m → m → R) (c : α) : (blockUnipotentOf b x).toSquareBlock b c = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [toSquareBlock_def, blockUnipotentOf, one_apply, Subtype.ext_iff, hi, hj]

theorem det_blockUnipotentOf (x : m → m → R) : (blockUnipotentOf b x).det = 1 := by
  rw [BlockTriangular.det (blockTriangular_blockUnipotentOf b x)]
  simp [toSquareBlock_blockUnipotentOf]

def uni (x : m → m → R) : GL m R :=
  ⟨blockUnipotentOf b x, (blockUnipotentOf b x).adjugate, by rw [mul_adjugate, det_blockUnipotentOf, one_smul], by rw [adjugate_mul, det_blockUnipotentOf, one_smul]⟩

theorem uni_val (x : m → m → R) : ((uni b x : GL m R) : Matrix m m R) = blockUnipotentOf b x := rfl

theorem uni_mem (x : m → m → R) : uni b x ∈ blockUnipotentMatrices b R := ⟨blockTriangular_blockUnipotentOf b x, toSquareBlock_blockUnipotentOf b x⟩

theorem eq_uni {u : GL m R} (hu : u ∈ blockUnipotentMatrices b R) : u = uni b (fun i j => (u : Matrix m m R) i j) := by
  ext i j
  rw [uni_val]
  simp only [blockUnipotentOf, Matrix.add_apply, of_apply]
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · have hij : i ≠ j := fun e => (lt_irrefl (b i)) (e ▸ h)
    simp [h, one_apply, hij]
  · have := congrFun (congrFun (hu.2 (b i)) ⟨i, rfl⟩) ⟨j, h.symm⟩
    simp only [toSquareBlock_def, of_apply] at this
    rw [this]
    simp [one_apply, Subtype.ext_iff, h]
  · have hij : i ≠ j := fun e => (lt_irrefl (b i)) (e ▸ h)
    rw [hu.1 h]
    simp [not_lt_of_gt h, one_apply, hij]

section map
variable {S : Type} [CommRing S] (f : R →+* S)

theorem map_mem_blockTriangularUnitsSubgroup {q : GL m R} (h : q ∈ blockTriangularUnitsSubgroup b R) : Matrix.GeneralLinearGroup.map f q ∈ blockTriangularUnitsSubgroup b S := by
  intro i j hij
  change f ((q : Matrix m m R) i j) = 0
  rw [h hij, map_zero]

theorem map_uni (y : m → m → R) : Matrix.GeneralLinearGroup.map f (uni b y) = uni b (fun i j => f (y i j)) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, uni_val, uni_val]
  simp only [blockUnipotentOf, Matrix.add_apply, of_apply, one_apply]
  split_ifs <;> simp

theorem map_blockDiagonalUnit (d : ∀ c : α, GL {i // b i = c} R) :
    Matrix.GeneralLinearGroup.map f (bdU b R d) = bdU b S (fun c => Matrix.GeneralLinearGroup.map f (d c)) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, coe_blockDiagonalUnit, coe_blockDiagonalUnit]
  by_cases h : b i = b j
  · rw [bdiag_apply_of b _ rfl h.symm, bdiag_apply_of b _ rfl h.symm, Matrix.GeneralLinearGroup.map_apply]
  · rw [bdiag_apply_ne b _ h, bdiag_apply_ne b _ h, map_zero]

end map

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber
