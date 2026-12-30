import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy

variable {L : Type} [Field L] {n0 n1 n2 : Type} [Fintype n0] [Fintype n1] [Fintype n2] [DecidableEq n1]
variable (d0 : Matrix n1 n0 L) (d1 : Matrix n2 n1 L)

def IsMiddleHomotopic (X Y : Matrix n1 n1 L) : Prop :=
  ∃ (h0 : Matrix n0 n1 L) (h1 : Matrix n1 n2 L), X - Y = d0 * h0 + h1 * d1

abbrev MiddleCycles : Submodule L (n1 → L) := LinearMap.ker d1.mulVecLin
abbrev MiddleBoundaries : Submodule L (MiddleCycles d1) := (LinearMap.range d0.mulVecLin).comap (MiddleCycles d1).subtype
abbrev MiddleHomologyQuotient := MiddleCycles d1 ⧸ MiddleBoundaries d0 d1

def Gd (P : Matrix n1 n1 L) : Prop :=
  (∀ x, d1 *ᵥ x = 0 → d1 *ᵥ (P *ᵥ x) = 0) ∧ ∀ y, ∃ y', P *ᵥ (d0 *ᵥ y) = d0 *ᵥ y'

variable {d0 d1}

def rz (P : Matrix n1 n1 L) (h : Gd d0 d1 P) : MiddleCycles d1 →ₗ[L] MiddleCycles d1 :=
  P.mulVecLin.restrict (p := MiddleCycles d1) (q := MiddleCycles d1) (fun x hx => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    exact h.1 x hx)

def pe (P : Matrix n1 n1 L) (h : Gd d0 d1 P) : Module.End L (MiddleHomologyQuotient d0 d1) :=
  (MiddleBoundaries d0 d1).mapQ (MiddleBoundaries d0 d1) (rz P h) (fun x hx => by
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, Matrix.mulVecLin_apply] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', hy'⟩ := h.2 y
    refine ⟨y', ?_⟩
    show d0 *ᵥ y' = P *ᵥ (x : n1 → L)
    rw [← hy', hy])

lemma homologyEnd_mk (P : Matrix n1 n1 L) (h : Gd d0 d1 P) (x : MiddleCycles d1) :
    pe P h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (rz P h x) := rfl

lemma coe_rz_eq_mulVec (P : Matrix n1 n1 L) (h : Gd d0 d1 P) (x : MiddleCycles d1) : ((rz P h x : MiddleCycles d1) : n1 → L) = P *ᵥ (x : n1 → L) := rfl

lemma mk_eq_zero (x : MiddleCycles d1) :
    (Submodule.Quotient.mk x : MiddleHomologyQuotient d0 d1) = 0 ↔ ∃ y, d0 *ᵥ y = (x : n1 → L) := by
  rw [Submodule.Quotient.mk_eq_zero]
  simp [Matrix.mulVecLin_apply]

lemma Gd.mul {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) : Gd d0 d1 (P * Q) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [← Matrix.mulVec_mulVec]; exact hP.1 _ (hQ.1 x hx)
  · obtain ⟨y1, h1⟩ := hQ.2 y
    obtain ⟨y2, h2⟩ := hP.2 y1
    exact ⟨y2, by rw [← Matrix.mulVec_mulVec, h1, h2]⟩

lemma Gd.add {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) : Gd d0 d1 (P + Q) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [Matrix.add_mulVec, Matrix.mulVec_add, hP.1 x hx, hQ.1 x hx, add_zero]
  · obtain ⟨y1, h1⟩ := hQ.2 y
    obtain ⟨y2, h2⟩ := hP.2 y
    exact ⟨y2 + y1, by rw [Matrix.add_mulVec, h1, h2, Matrix.mulVec_add]⟩

lemma Gd.smul {P : Matrix n1 n1 L} (c : L) (hP : Gd d0 d1 P) : Gd d0 d1 (c • P) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hP.1 x hx, smul_zero]
  · obtain ⟨y1, h1⟩ := hP.2 y
    exact ⟨c • y1, by rw [Matrix.smul_mulVec, h1, Matrix.mulVec_smul]⟩

lemma Gd.one : Gd d0 d1 (1 : Matrix n1 n1 L) := ⟨fun x hx => by simpa using hx, fun y => ⟨y, by simp⟩⟩

lemma Gd.neg {P : Matrix n1 n1 L} (hP : Gd d0 d1 P) : Gd d0 d1 (-P) := by
  simpa using hP.smul (-1)

lemma Gd.sub {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) : Gd d0 d1 (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

lemma Gd.pow {P : Matrix n1 n1 L} (hP : Gd d0 d1 P) (k : ℕ) : Gd d0 d1 (P ^ k) := by
  induction k with
  | zero => simpa using (Gd.one : Gd d0 d1 (1 : Matrix n1 n1 L))
  | succ k ih => rw [pow_succ]; exact ih.mul hP

lemma homologyEnd_mul {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) (h : Gd d0 d1 (P * Q)) :
    pe (P * Q) h = pe P hP * pe Q hQ := by
  ext x
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp [coe_rz_eq_mulVec, Matrix.mulVec_mulVec]

lemma homologyEnd_add {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) (h : Gd d0 d1 (P + Q)) :
    pe (P + Q) h = pe P hP + pe Q hQ := by
  ext x
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp [coe_rz_eq_mulVec, Matrix.add_mulVec]

lemma homologyEnd_smul {P : Matrix n1 n1 L} (c : L) (hP : Gd d0 d1 P) (h : Gd d0 d1 (c • P)) :
    pe (c • P) h = c • pe P hP := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, homologyEnd_mk, LinearMap.smul_apply]
  rw [← Submodule.Quotient.mk_smul]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp [coe_rz_eq_mulVec, Matrix.smul_mulVec]

lemma homologyEnd_one (h : Gd d0 d1 (1 : Matrix n1 n1 L)) : pe 1 h = 1 := by
  ext x
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp [coe_rz_eq_mulVec]

lemma homologyEnd_congr {P Q : Matrix n1 n1 L} (e : P = Q) (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) : pe P hP = pe Q hQ := by
  subst e; rfl

lemma pe_map_pow {P : Matrix n1 n1 L} (hP : Gd d0 d1 P) (k : ℕ) (h : Gd d0 d1 (P ^ k)) :
    pe (P ^ k) h = pe P hP ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact homologyEnd_one _
  | succ k ih =>
    rw [homologyEnd_congr (pow_succ P k) h ((hP.pow k).mul hP), homologyEnd_mul (hP.pow k) hP, ih (hP.pow k), pow_succ]

lemma pe_map_sub {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) (h : Gd d0 d1 (P - Q)) :
    pe (P - Q) h = pe P hP - pe Q hQ := by
  have h2 : pe (P - Q) h + pe Q hQ = pe P hP := by
    rw [← homologyEnd_add h hQ (by simpa using hP)]; congr 1; abel
  rw [← h2]; abel

lemma pe_eq_of_isMiddleHomotopic {P Q : Matrix n1 n1 L} (hP : Gd d0 d1 P) (hQ : Gd d0 d1 Q) (hPQ : IsMiddleHomotopic d0 d1 P Q) :
    pe P hP = pe Q hQ := by
  obtain ⟨h0, h1, e⟩ := hPQ
  ext x
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero]
  refine ⟨h0 *ᵥ (x : n1 → L), ?_⟩
  have hx : d1 *ᵥ (x : n1 → L) = 0 := LinearMap.mem_ker.mp x.2
  simp only [Submodule.coe_sub, coe_rz_eq_mulVec, ← Matrix.sub_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, add_zero]

end ArtinGaloisProofs.FiniteLevelHomotopy
