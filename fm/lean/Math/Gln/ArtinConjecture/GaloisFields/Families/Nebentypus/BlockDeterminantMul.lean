import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.NebentypusDeterminant

section gen
variable {L : Type*} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

def ltId : Ideal v.integer where
  carrier := {x | v (x : L) < 1}
  add_mem' {a b} ha hb := by
    show v ((a : L) + b) < 1
    exact v.map_add_lt ha hb
  zero_mem' := by
    show v ((0 : v.integer) : L) < 1
    simp
  smul_mem' c x hx := by
    show v ((c : L) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (le_trans (mul_le_mul' c.2 le_rfl) (one_mul _).le) hx

theorem det_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι L) (hM : ∀ i j, v (M i j) ≤ 1)
    (hN : ∀ i j, v (N i j) ≤ 1) (hMN : ∀ i j, v (M i j - N i j) < 1) : v (M.det - N.det) < 1 := by
  let M' : Matrix ι ι v.integer := fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ι ι v.integer := fun i j => ⟨N i j, hN i j⟩
  have hM' : M = v.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  have hN' : N = v.integer.subtype.mapMatrix N' := by
    ext i j
    rfl
  have key : Ideal.Quotient.mk (ltId v) M'.det = Ideal.Quotient.mk (ltId v) N'.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Ideal.Quotient.eq]
    exact hMN i j
  rw [Ideal.Quotient.eq] at key
  have e : M.det - N.det = ((M'.det - N'.det : v.integer) : L) := by
    rw [hM', hN', ← RingHom.map_det, ← RingHom.map_det]
    rfl
  rw [e]
  exact key

theorem det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L) (hM : ∀ i j, v (M i j) ≤ 1) :
    v M.det ≤ 1 := by
  let M' : Matrix ι ι v.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = v.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2
end gen

section spec
open ArtinGalois.Fam
open scoped Classical
variable {B : Base} {D : Datum B}

theorem lowerBlockDet_one (w : RamanujanSelberg.Pl D.K) (k : ℕ) : lowerBlockDet D k (1 : GL (Fin D.N) (w.adicCompletion D.K)) = 1 := by
  unfold lowerBlockDet
  have e : (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} =>
      (1 : GL (Fin D.N) (w.adicCompletion D.K)).val i j) = 1 := by
    ext i j
    simp [Matrix.one_apply, Subtype.ext_iff]
  rw [e, Matrix.det_one]

theorem valuation_lowerBlockDet_le_one {w : RamanujanSelberg.Pl D.K} {k : ℕ} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) :
    Valued.v (lowerBlockDet D k g) ≤ 1 :=
  det_le_one _ _ fun i j => hg.1 i j

theorem exp_neg_one_lt : WithZero.exp (-((1 : ℕ) : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem lowerBlockDet_mul_congr {w : RamanujanSelberg.Pl D.K} {k : ℕ} {g h : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w k 1)
    (hh : h ∈ BlockCongruenceSubgroup D w k 1) : Valued.v (lowerBlockDet D k (g * h) - lowerBlockDet D k g * lowerBlockDet D k h) < 1 := by
  have hm : ∀ (i j l : Fin D.N), Valued.v (g.val i l * h.val l j) ≤ 1 := fun i j l => by
    rw [map_mul]
    exact le_trans (mul_le_mul' (hg.1.1 i l) (hh.1.1 l j)) (one_mul 1).le
  unfold lowerBlockDet
  rw [← Matrix.det_mul]
  apply det_sub_lt
  · intro i j
    simp only [Matrix.of_apply, Units.val_mul, Matrix.mul_apply]
    exact Valuation.map_sum_le _ fun l _ => hm i j l
  · intro i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact Valuation.map_sum_le _ fun l _ => hm i j l
  · intro i j
    simp only [Matrix.of_apply, Units.val_mul, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin D.N => k ≤ l.val) (fun l => g.val i l * h.val l j),
      add_sub_cancel_left]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro l _
    rw [map_mul]
    by_cases hs : Str D w
    · have h1 := hg.2 i l (by rw [if_pos hs]; exact ⟨i.2, not_le.mp l.2⟩)
      exact lt_of_le_of_lt (le_trans (mul_le_mul' h1 (hh.1.1 l j)) (mul_one _).le) exp_neg_one_lt
    · have h1 := hh.2 l j (by rw [if_neg hs]; exact ⟨not_le.mp l.2, j.2⟩)
      exact lt_of_le_of_lt (le_trans (mul_le_mul' (hg.1.1 i l) h1) (one_mul _).le) exp_neg_one_lt
end spec

end ArtinGaloisProofs.NebentypusDeterminant
