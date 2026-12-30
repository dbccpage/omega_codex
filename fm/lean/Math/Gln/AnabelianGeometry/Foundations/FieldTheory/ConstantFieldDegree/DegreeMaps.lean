import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusGaloisGroup

noncomputable section

namespace PadicSections
namespace G

variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)

omit [Field ka] [Algebra ka K] in
theorem absDeg_const_mem_M {x : AlgebraicClosure K}
    (hx : x ∈ constSet ka (AlgebraicClosure K)) : x ∈ M ka K l := by
  have h1 : x ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin _ _ hx
  exact (proL ka K l).algebraMap_mem ⟨x, h1⟩

theorem absDegE_sub_const {n : ℕ} (hn : 0 < n) {x : AlgebraicClosure K}
    (hx : x ∈ absDegE ka (AlgebraicClosure K) n) : x ∈ constSet ka (AlgebraicClosure K) :=
  ⟨n, hn, hx⟩

def absDegIn {n : ℕ} (hn : 0 < n) (x : absDegE ka (AlgebraicClosure K) n) : M ka K l :=
  ⟨x, absDeg_const_mem_M ka K l (absDegE_sub_const ka K hn x.2)⟩

theorem absDegIn_coe {n : ℕ} (hn : 0 < n) (x : absDegE ka (AlgebraicClosure K) n) :
    ((absDegIn ka K l hn x : M ka K l) : AlgebraicClosure K) = x := rfl

theorem galois_apply_mem_finiteConstantField {n : ℕ} (hn : 0 < n) (g : Gal ka K l) (x : absDegE ka (AlgebraicClosure K) n) :
    ((g (absDegIn ka K l hn x) : M ka K l) : AlgebraicClosure K) ∈ absDegE ka (AlgebraicClosure K) n := by
  rw [absDegE_mem]
  have hy : absDegIn ka K l hn x ^ (Nat.card ka ^ n) = absDegIn ka K l hn x :=
    Subtype.ext (by
      rw [IntermediateField.coe_pow, absDegIn_coe]
      exact x.2)
  rw [← IntermediateField.coe_pow, ← map_pow, hy]

theorem absDegIn_back {n : ℕ} (hn : 0 < n) (g : Gal ka K l) (x : absDegE ka (AlgebraicClosure K) n) :
    absDegIn ka K l hn ⟨_, galois_apply_mem_finiteConstantField ka K l hn g x⟩ = g (absDegIn ka K l hn x) := rfl

def absDegRes {n : ℕ} (hn : 0 < n) (g : Gal ka K l) :
    absDegE ka (AlgebraicClosure K) n ≃ₐ[ka] absDegE ka (AlgebraicClosure K) n where
  toFun x := ⟨_, galois_apply_mem_finiteConstantField ka K l hn g x⟩
  invFun x := ⟨_, galois_apply_mem_finiteConstantField ka K l hn g.symm x⟩
  left_inv x := by
    apply Subtype.ext
    show ((g.symm (absDegIn ka K l hn ⟨_, galois_apply_mem_finiteConstantField ka K l hn g x⟩) : M ka K l) :
      AlgebraicClosure K) = x
    rw [absDegIn_back, AlgEquiv.symm_apply_apply, absDegIn_coe]
  right_inv x := by
    apply Subtype.ext
    show ((g (absDegIn ka K l hn ⟨_, galois_apply_mem_finiteConstantField ka K l hn g.symm x⟩) : M ka K l) :
      AlgebraicClosure K) = x
    rw [absDegIn_back, AlgEquiv.apply_symm_apply, absDegIn_coe]
  map_mul' x y := by
    apply Subtype.ext
    have : absDegIn ka K l hn (x * y) = absDegIn ka K l hn x * absDegIn ka K l hn y := rfl
    show ((g (absDegIn ka K l hn (x * y)) : M ka K l) : AlgebraicClosure K) = _
    rw [this, map_mul]
    rfl
  map_add' x y := by
    apply Subtype.ext
    have : absDegIn ka K l hn (x + y) = absDegIn ka K l hn x + absDegIn ka K l hn y := rfl
    show ((g (absDegIn ka K l hn (x + y)) : M ka K l) : AlgebraicClosure K) = _
    rw [this, map_add]
    rfl
  commutes' c := by
    apply Subtype.ext
    have : absDegIn ka K l hn (algebraMap ka _ c) = algebraMap K (M ka K l) (algebraMap ka K c) :=
      Subtype.ext (by
        rw [absDegIn_coe]
        exact IsScalarTower.algebraMap_apply ka K (AlgebraicClosure K) c)
    show ((g (absDegIn ka K l hn (algebraMap ka _ c)) : M ka K l) : AlgebraicClosure K) = _
    rw [this, AlgEquiv.commutes]
    exact (IsScalarTower.algebraMap_apply ka K (AlgebraicClosure K) c).symm

theorem absDegRes_coe {n : ℕ} (hn : 0 < n) (g : Gal ka K l) (x : absDegE ka (AlgebraicClosure K) n) :
    ((absDegRes ka K l hn g x : absDegE ka (AlgebraicClosure K) n) : AlgebraicClosure K) =
      ((g (absDegIn ka K l hn x) : M ka K l) : AlgebraicClosure K) := rfl

def absDegResHom {n : ℕ} (hn : 0 < n) :
    Gal ka K l →* (absDegE ka (AlgebraicClosure K) n ≃ₐ[ka] absDegE ka (AlgebraicClosure K) n) where
  toFun := absDegRes ka K l hn
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

def absDegD (n : ℕ) : Gal ka K l →* Multiplicative (ZMod n) :=
  if hn : 0 < n then
    ((absDegPhiE ka (AlgebraicClosure K) hn).symm.toMonoidHom).comp (absDegResHom ka K l hn)
  else 1

theorem absDegD_pos {n : ℕ} (hn : 0 < n) (g : Gal ka K l) :
    absDegD ka K l n g = (absDegPhiE ka (AlgebraicClosure K) hn).symm (absDegRes ka K l hn g) := by
  rw [absDegD, dif_pos hn]; rfl

theorem absDegD_zero : absDegD ka K l 0 = 1 := by
  rw [absDegD, dif_neg (lt_irrefl 0)]

theorem absDegD_spec {n : ℕ} (hn : 0 < n) (g : Gal ka K l) (x : absDegE ka (AlgebraicClosure K) n) :
    ((g (absDegIn ka K l hn x) : M ka K l) : AlgebraicClosure K) =
      (x : AlgebraicClosure K) ^ (Nat.card ka ^ (Multiplicative.toAdd (absDegD ka K l n g)).val) := by
  have h : absDegRes ka K l hn g = absDegPhiE ka _ hn (absDegD ka K l n g) := by
    rw [absDegD_pos, MulEquiv.apply_symm_apply]
  rw [← absDegRes_coe, h, absDegPhiE_apply, absDegFr_pow_apply]

theorem absDegD_eq {n : ℕ} (hn : 0 < n) (g : Gal ka K l) (j : Multiplicative (ZMod n))
    (h : ∀ x : absDegE ka (AlgebraicClosure K) n,
      ((g (absDegIn ka K l hn x) : M ka K l) : AlgebraicClosure K) =
        (x : AlgebraicClosure K) ^ (Nat.card ka ^ (Multiplicative.toAdd j).val)) :
    absDegD ka K l n g = j := by
  rw [absDegD_pos ka K l hn, MulEquiv.symm_apply_eq]
  ext x
  rw [absDegRes_coe, h, absDegPhiE_apply, absDegFr_pow_apply]

end G
end PadicSections

end
