import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
abbrev FlagIndex (n : ℕ) := Fin (2 * n + 1)
abbrev MM (n : ℕ) (A : Type) := Matrix (FlagIndex n) (FlagIndex n) A
def M (g : GG n A) : MM n A := (mat g).submatrix (ixE n).symm (ixE n).symm
def sig (X : MM n A) : MM n A := of fun a b => star (X b.rev a.rev)
theorem sig_apply (X : MM n A) (a b) : sig X a b = star (X b.rev a.rev) := rfl
theorem sig_mul (X Y : MM n A) : sig (X * Y) = sig Y * sig X := by
  ext a b
  simp only [sig_apply, mul_apply, star_sum, star_mul']
  exact Fintype.sum_equiv Fin.revPerm _ _ fun c => by simp [mul_comm]
theorem sig_one : sig (1 : MM n A) = 1 := by ext a b; simp [sig_apply, one_apply, eq_comm, apply_ite star]
theorem sig_sig (X : MM n A) : sig (sig X) = X := by ext a b; simp [sig_apply]
theorem sig_add (X Y : MM n A) : sig (X + Y) = sig X + sig Y := by ext a b; simp [sig_apply]
theorem sig_sub (X Y : MM n A) : sig (X - Y) = sig X - sig Y := by ext a b; simp [sig_apply]
theorem M_mul (g h : GG n A) : M (g * h) = M g * M h := (submatrix_mul_equiv (mat g) (mat h) _ _ _).symm
theorem M_one : M (1 : GG n A) = 1 := submatrix_one_equiv _
theorem flagMatrix_apply_index (g : GG n A) (i j) : M g (ixE n i) (ixE n j) = mat g i j := by simp [M]
theorem M_inj {g h : GG n A} (e : M g = M h) : g = h :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => (flagMatrix_apply_index g i j).symm.trans (e ▸ flagMatrix_apply_index h i j)))
def AntidiagonalMatrix₅ (n : ℕ) (A : Type) [CommRing A] : MM n A := of fun a b => if b = a.rev then 1 else 0
theorem JJ_mul_apply (X : MM n A) (a b) : (AntidiagonalMatrix₅ n A * X) a b = X a.rev b := by simp [AntidiagonalMatrix₅, mul_apply]
theorem mul_antidiagonalMatrix_apply₃ (X : MM n A) (a b) : (X * AntidiagonalMatrix₅ n A) a b = X a b.rev := by
  simp only [AntidiagonalMatrix₅, mul_apply, of_apply]
  rw [Finset.sum_eq_single b.rev (fun c _ e => by rw [if_neg (by rintro rfl; simp at e), mul_zero]) (by simp)]; simp
theorem SG_submatrix_eq_JJ : (OddFormMatrix n A).submatrix (ixE n).symm (ixE n).symm = AntidiagonalMatrix₅ n A := by
  ext a b
  obtain ⟨a, rfl⟩ := (ixE n).surjective a
  obtain ⟨b, rfl⟩ := (ixE n).surjective b
  simp only [submatrix_apply, Equiv.symm_apply_apply, AntidiagonalMatrix₅, Fin.ext_iff, Fin.val_rev]
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp [OddFormMatrix, EvenFormMatrix, ixE, one_apply, Fin.ext_iff] <;>
    (try have := a.2) <;> (try have := b.2) <;> first | omega | (congr 1; ext; omega)
theorem sig_eq (X : MM n A) : sig X = AntidiagonalMatrix₅ n A * Xᴴ * AntidiagonalMatrix₅ n A := by
  ext a b; rw [mul_antidiagonalMatrix_apply₃, JJ_mul_apply]; rfl
theorem antidiagonalMatrix_mul_self₂ : AntidiagonalMatrix₅ n A * AntidiagonalMatrix₅ n A = 1 := by ext a b; rw [JJ_mul_apply]; simp [AntidiagonalMatrix₅, one_apply, eq_comm]
theorem M_sig (g : GG n A) : M g * sig (M g) = 1 := by
  have := congrArg (fun X => X.submatrix (ixE n).symm (ixE n).symm) (show mat g * OddFormMatrix n A * (mat g)ᴴ = OddFormMatrix n A from g.2)
  simp only [← submatrix_mul_equiv _ _ _ (ixE n).symm, SG_submatrix_eq_JJ, ← conjTranspose_submatrix] at this
  rw [sig_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M, this, antidiagonalMatrix_mul_self₂]
theorem M_inv (g : GG n A) : M g⁻¹ = sig (M g) := by
  rw [← Matrix.mul_one (M g⁻¹), ← M_sig g, ← Matrix.mul_assoc, ← M_mul, inv_mul_cancel, M_one, Matrix.one_mul]
theorem M_inv_apply (g : GG n A) (a b) : M g⁻¹ a b = star (M g b.rev a.rev) := by rw [M_inv]; rfl
theorem sig_M (g : GG n A) : sig (M g) * M g = 1 := mul_eq_one_comm.1 (M_sig g)
def mkM (X : MM n A) (h : X * sig X = 1) : GG n A := mkU oddFormMatrix_mul_self (X.submatrix (ixE n) (ixE n)) (by
  have e : OddFormMatrix n A = (AntidiagonalMatrix₅ n A).submatrix (ixE n) (ixE n) := by rw [← SG_submatrix_eq_JJ]; simp
  rw [e, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  rw [← Matrix.mul_one (X * _ * _), ← antidiagonalMatrix_mul_self₂, ← Matrix.mul_assoc, Matrix.mul_assoc X, Matrix.mul_assoc X, ← sig_eq, h,
    Matrix.one_mul])
@[simp] theorem M_mk (X : MM n A) (h) : M (mkM X h) = X := by simp [M, mkM, mkU, mat]
def mid (n : ℕ) : FlagIndex n := ⟨n, by omega⟩
theorem rev_eq {a : FlagIndex n} : a.rev = a ↔ a = mid n := by
  have := a.2; simp only [Fin.ext_iff, Fin.val_rev, mid]; omega
theorem rev_mid : (mid n).rev = mid n := rev_eq.2 rfl
def Iso (x : FlagIndex n → A) : Prop := ∑ b, x b * star (x b.rev) = 0
theorem row_iso (g : GG n A) {a} (h : a ≠ mid n) : Iso (M g a) := by
  have := congrFun (congrFun (M_sig g⁻¹⁻¹) a) a.rev
  rw [one_apply_ne (Ne.symm (mt rev_eq.1 h))] at this
  simpa [mul_apply, sig_apply, Iso] using this
theorem clear (x : FlagIndex n → A) (hx : Iso x) (b0) (hb : b0 ≠ mid n) (c : A) (hc : x b0 * c = 1) : ∃ T : GG n A,
    (∀ b, x b = x b0 * M T⁻¹ b0 b) ∧ ∀ a b, M T a b = (1 : MM n A) a b ∨
      (a = b0 ∧ b ≠ b0 ∧ (M T a b = -(c * x b) ∨ M T a b = star (c * x b))) ∨
      (b = b0.rev ∧ a.rev ≠ b0 ∧ M T a b = star (c * x a.rev)) := by
  have ne : b0.rev ≠ b0 := mt rev_eq.1 hb
  let y : FlagIndex n → A := fun b => if b = b0 ∨ b = b0.rev then 0 else c * x b
  let e : FlagIndex n → A := Pi.single b0 1
  let f : FlagIndex n → A := Pi.single b0.rev 1
  let z : FlagIndex n → A := fun a => star (y a.rev)
  obtain ⟨β, hβ⟩ : ∃ β, β = c * x b0.rev := ⟨_, rfl⟩
  have d1 : y ⬝ᵥ e = 0 := by simp [e, y]
  have d2 : f ⬝ᵥ e = 0 := by simp [e, f, ne.symm]
  have d3 : f ⬝ᵥ z = 0 := by simp [z, f, y]
  have ex : ∀ b, c * x b = e b + y b + β * f b := fun b => by
    by_cases p : b = b0
    · subst p; simp [e, f, y, ne.symm, mul_comm c, hc]
    by_cases q : b = b0.rev
    · subst q; simp [e, f, y, ne, hβ]
    · simp [e, f, y, p, q]
  have se : ∀ b, star (e b.rev) = f b := fun b => by simp [e, f, Pi.single_apply, apply_ite star, Fin.rev_eq_iff]
  have sf : ∀ b, star (f b.rev) = e b := fun b => by simp [e, f, Pi.single_apply, apply_ite star]
  have d4 : y ⬝ᵥ z = -(β + star β) := by
    have : ∑ b, c * x b * star (c * x b.rev) = 0 := by
      have := congrArg (c * star c * ·) hx
      simp only [Finset.mul_sum, mul_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
    simp only [ex, star_add, star_mul', se, sf] at this
    have : (e + y + β • f) ⬝ᵥ (f + z + star β • e) = 0 := this
    have a1 : e ⬝ᵥ f = 0 := by rw [dotProduct_comm, d2]
    have a2 : e ⬝ᵥ z = 0 := by simp [e, z, y]
    have a3 : e ⬝ᵥ e = 1 := by simp [e]
    have a4 : f ⬝ᵥ f = 1 := by simp [f]
    have a5 : y ⬝ᵥ f = 0 := by simp [f, y]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, d1, d2, d3, a1, a2, a3, a4, a5,
      smul_eq_mul] at this
    linear_combination this
  have s : sig (1 + vecMulVec e y - vecMulVec z f + β • vecMulVec e f) =
      1 + vecMulVec z f - vecMulVec e y + star β • vecMulVec e f := by
    rw [sig_add, sig_sub, sig_add, sig_one]
    ext a b
    simp [sig_apply, vecMulVec_apply, se, sf, z, mul_comm]
  refine ⟨(mkM (1 + vecMulVec e y - vecMulVec z f + β • vecMulVec e f) ?_)⁻¹, fun b => ?_, fun a b => ?_⟩
  · rw [s]
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, d1, d2, d3, d4, zero_smul, vecMulVec_zero, vecMulVec_smul]
    module
  · have := ex b
    have q : (1 : MM n A) b0 b = e b := by simp [e, one_apply, Pi.single_apply, eq_comm]
    simp [vecMulVec_apply, q, show e b0 = 1 by simp [e], show z b0 = 0 by simp [z, y]]
    linear_combination x b0 * this - x b * hc
  · rw [M_inv, M_mk, s]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    by_cases p : a = b0
    · subst p
      by_cases q : b = a
      · left; simp [q, e, f, y, ne.symm]
      rw [one_apply_ne (Ne.symm q)]
      by_cases q' : b = a.rev
      · right; left; simp [q', e, f, y, z, ne, hβ]
      · right; left; simp [q, q', e, f, y]
    by_cases q : b = b0.rev
    · by_cases q' : a.rev = b0
      · left; simp [p, e, z, y, q']
      · right; right
        rw [one_apply_ne (by rw [q]; rintro rfl; simp at q')]
        simp [p, q, q', e, f, z, y]
    · left; simp [p, q, e, f]
def Sg (g : GG n A) (a b : FlagIndex n) : Prop := ∀ b' ≠ b, M g a b' = 0
theorem Sg.row {g : GG n A} {a b} (h : Sg g a b) (T : GG n A) (c) : M (g * T) a c = M g a b * M T b c := by
  rw [M_mul, mul_apply, Finset.sum_eq_single b (fun x _ e => by rw [h x e, zero_mul]) (by simp)]
theorem Sg.one {g : GG n A} {a b} (h : Sg g a b) : M g a b * M g⁻¹ b a = 1 := by
  rw [← h.row, mul_inv_cancel, M_one, one_apply_eq]
theorem Sg.mul {g T : GG n A} {a b c} (h : Sg g a b) (h' : Sg T b c) : Sg (g * T) a c := fun x e => by
  rw [h.row, h' x e, mul_zero]
theorem Sg.inv {g : GG n A} {a b} (h : Sg g a b) : Sg g⁻¹ b a := fun c e => by
  have := h.row g⁻¹ c
  rw [mul_inv_cancel, M_one, one_apply_ne e.symm] at this
  linear_combination -M g⁻¹ b a * this - M g⁻¹ b c * h.one
theorem inv_ne {g : GG n A} {a b} : M g⁻¹ a b ≠ 0 ↔ M g b.rev a.rev ≠ 0 := by simp [M_inv_apply]
theorem Sg.col {g : GG n A} {a b} (h : Sg g a b) {c} (hc : M g c b.rev ≠ 0) : c = a.rev := by
  have : c.rev = a := not_not.1 fun e => inv_ne.2 (by simpa using hc) (h.inv _ e)
  simp [← this]
theorem Sg.ne [Nontrivial A] {g : GG n A} {a b} (h : Sg g a b) : M g a b ≠ 0 := left_ne_zero_of_mul_eq_one h.one
theorem Sg.sw [Nontrivial A] {g : GG n A} {a b b'} (h : Sg g a b) (h' : Sg g a.rev b') : b' = b.rev :=
  not_not.1 fun e => inv_ne.1 h.inv.ne (h' _ (Ne.symm e))
theorem perm_ex (π : Equiv.Perm (FlagIndex n)) (h : ∀ a, π a.rev = (π a).rev) :
    ∃ w : GG n A, ∀ a b, M w a b = if b = π a then 1 else 0 := by
  refine ⟨mkM (of fun a b => if b = π a then 1 else 0) ?_, fun a b => by rw [M_mk]; rfl⟩
  ext a b
  simp [mul_apply, sig_apply, h, one_apply, apply_ite star, eq_comm]
end UnitaryLift.Wh
