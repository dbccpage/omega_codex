import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCartanBases
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
section
open Matrix UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
theorem conjTranspose_mul_sign_eq_smul {W : ComplexFinMatrix N} {e : ℂ} (he : star e = e) (he2 : e * e = 1) (h : W * Sg sg = e • (Sg sg * W)) :
    Wᴴ * Sg sg = e • (Sg sg * Wᴴ) := by
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, conjTranspose_Sg, he] at this
  rw [this, smul_smul, he2, one_smul]
theorem exists_eq_sum_compactBasis_of_commute {W : ComplexFinMatrix N} (h : W * Sg sg = Sg sg * W) : ∃ x : IK sg → ℂ, W = ∑ t, x t • X sg t := by
  have h' := conjTranspose_mul_sign_eq_smul sg (W := W) (e := 1) (by simp) (by simp) (by rw [one_smul]; exact h)
  rw [one_smul] at h'
  have hA : InCompactSubalgebra sg (W - Wᴴ) := ⟨by simp, by rw [Matrix.sub_mul, Matrix.mul_sub, h, h']⟩
  have hB : InCompactSubalgebra sg (Complex.I • (W + Wᴴ)) := ⟨by simp [conjTranspose_smul, add_comm], by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, h']⟩
  refine ⟨fun t => (1 / 2 : ℂ) * ck sg t (W - Wᴴ) + (-Complex.I / 2) * ck sg t (Complex.I • (W + Wᴴ)), ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, Complex.coe_smul]
  rw [← eq_sum_compactBasis sg hA, ← eq_sum_compactBasis sg hB, smul_smul,
    show -Complex.I / 2 * Complex.I = 1 / 2 by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
  module
theorem exists_eq_sum_noncompactBasis_of_anticommute {W : ComplexFinMatrix N} (h : W * Sg sg = -(Sg sg * W)) : ∃ y : NoncompactBasisIndex sg → ℂ, W = ∑ t, y t • Y sg t := by
  have h' := conjTranspose_mul_sign_eq_smul sg (W := W) (e := -1) (by simp) (by simp) (by rw [neg_one_smul]; exact h)
  rw [neg_one_smul] at h'
  have hA : InP sg (W + Wᴴ) := ⟨by simp [add_comm], by rw [Matrix.add_mul, Matrix.mul_add, h, h']; abel⟩
  have hB : InP sg (Complex.I • (W - Wᴴ)) := ⟨by simp [conjTranspose_smul, smul_sub]; abel, by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h, h']; module⟩
  refine ⟨fun t => (1 / 2 : ℂ) * cp sg t (W + Wᴴ) + (-Complex.I / 2) * cp sg t (Complex.I • (W - Wᴴ)), ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, Complex.coe_smul]
  rw [← eq_sum_noncompactBasis sg hA, ← eq_sum_noncompactBasis sg hB, smul_smul,
    show -Complex.I / 2 * Complex.I = 1 / 2 by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
  module
theorem re_zero (g : NoncompactBasisIndex sg → ℂ) (h : ∑ i, g i • Y sg i = 0) (j : NoncompactBasisIndex sg) : (g j).re = 0 := by
  have h2 : ∑ i, star (g i) • Y sg i = 0 := by
    have := congrArg conjTranspose h
    simpa only [conjTranspose_sum, conjTranspose_smul, (noncompactBasis_mem sg _).1, conjTranspose_zero] using this
  have h3 : ∑ i, (2 * (g i).re) • Y sg i = 0 := by
    rw [← add_zero (0 : ComplexFinMatrix N)]; nth_rewrite 1 [← h]; rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, Complex.star_def, Complex.add_conj, Complex.coe_smul]
  have h4 := congrArg (cv j.a j.b j.im) h3
  rw [entryCoordinate_sum] at h4
  simp only [entryCoordinate_smul] at h4
  have e : ∀ i, cv j.a j.b j.im (Y sg i) = if i = j then 1 else 0 := fun i => noncompactCoordinate_basis sg i j
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h4
  simpa [cv] using h4
theorem Y_indep : LinearIndependent ℂ (Y sg) := by
  refine Fintype.linearIndependent_iff.2 fun g h j => Complex.ext (re_zero sg g h j) ?_
  have := re_zero sg (fun i => Complex.I * g i) (by simp only [mul_smul, ← Finset.smul_sum, h, smul_zero]) j
  simpa using this
abbrev sb (a : Fin N) : Bool := decide (sg a = 1)
theorem signBool_eq_iff (a b : Fin N) : sb sg a = sb sg b ↔ sg a = sg b := by
  rcases un (sg a) with h | h <;> rcases un (sg b) with h' | h' <;> simp [sb, h, h']
def eCard : NoncompactBasisIndex sg ≃ {p : Fin N × Fin N // sb sg p.1 ≠ sb sg p.2} where
  toFun i := if i.im then ⟨(i.a, i.b), by simp [sb, i.h.1, i.h.2]⟩ else ⟨(i.b, i.a), by simp [sb, i.h.1, i.h.2]⟩
  invFun p := if h : sg p.1.1 = 1 then ⟨p.1.1, p.1.2, true, h, (un _).resolve_left fun h' => p.2 (by simp [sb, h, h'])⟩
    else ⟨p.1.2, p.1.1, false, by_contra fun h' => p.2 (by simp [sb, h, h']), (un _).resolve_left h⟩
  left_inv := by
    rintro ⟨a, b, m, ha, hb⟩; cases m <;> simp [ha, hb]
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩; by_cases h' : sg a = 1 <;> simp [h']
def unitaryCartanBases : PB (sb sg) (NoncompactBasisIndex sg) (IK sg) where
  X := X sg
  Y := Y sg
  c := cU sg
  c_anti := c_anti sg
  brXY a j := by simp only [Complex.coe_smul]; exact bracket_compact_noncompact_basis sg a j
  X_k x a b h := (compactBasis_inCompactSubalgebra sg x).ent sg fun e => h ((signBool_eq_iff sg a b).2 e)
  X_skew x := (compactBasis_inCompactSubalgebra sg x).1
  Y_p i a b h := (noncompactBasis_mem sg i).ent sg ((signBool_eq_iff sg a b).1 h)
  spanX a b h := exists_eq_sum_compactBasis_of_commute sg (by rw [Sg, sd, ds, (signBool_eq_iff sg a b).1 h, mul_comm])
  spanY a b h := exists_eq_sum_noncompactBasis_of_anticommute sg (by
    have : sg a ≠ sg b := fun e => h ((signBool_eq_iff sg a b).2 e)
    rw [Sg, sd, ds, ← single_neg']
    rcases un (sg a) with h | h <;> rcases un (sg b) with h' | h' <;> simp_all)
  card := Fintype.card_congr (eCard sg)
  indep := Y_indep sg
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
theorem tr_real {A B : ComplexFinMatrix N} (h : Bᴴ * Aᴴ = B * A) : (A * B).trace = ((2 * ip A B : ℝ) : ℂ) := by
  have e : star (A * B).trace = (A * B).trace := by rw [← trace_conjTranspose, conjTranspose_mul, h, trace_mul_comm]
  rw [ip, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact (Complex.conj_eq_iff_re.1 e).symm
theorem trace_noncompact_mul_compact_eq_zero {A B : ComplexFinMatrix N} (hA : InP sg A) (hB : InCompactSubalgebra sg B) : (A * B).trace = 0 := by
  have e : A * B = -(Sg sg * (A * B * Sg sg)) := by
    rw [Matrix.mul_assoc A, hB.2, ← Matrix.mul_assoc A, hA.2, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Sg_mul_self₂, Matrix.one_mul]
  have := congrArg trace e
  rw [trace_neg, trace_mul_comm (Sg sg), Matrix.mul_assoc, Sg_mul_self₂, Matrix.mul_one] at this
  linear_combination this / 2
def TT (W : ComplexFinMatrix N) : ComplexFinMatrix N := ∑ i, (W * Y sg i).trace • Y sg i - ∑ t, (W * X sg t).trace • X sg t
theorem TT_add (A B : ComplexFinMatrix N) : TT sg (A + B) = TT sg A + TT sg B := by
  simp only [TT, Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib]; abel
theorem TT_smul (c : ℂ) (A : ComplexFinMatrix N) : TT sg (c • A) = c • TT sg A := by
  simp only [TT, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_sub]
theorem TT_P {A : ComplexFinMatrix N} (hA : InP sg A) : TT sg A = (2 : ℂ) • A := by
  have e : ∀ i, (A * Y sg i).trace = 2 * (cp sg i A : ℂ) := fun i => by
    rw [tr_real (by rw [hA.1, (noncompactBasis_mem sg i).1]), cp_eq_ip_Y sg hA]; push_cast; rfl
  simp only [TT, e, trace_noncompact_mul_compact_eq_zero sg hA (compactBasis_inCompactSubalgebra sg _), zero_smul, Finset.sum_const_zero, sub_zero, mul_smul, ← Finset.smul_sum,
    Complex.coe_smul, ← eq_sum_noncompactBasis sg hA]
theorem TT_K {A : ComplexFinMatrix N} (hA : InCompactSubalgebra sg A) : TT sg A = (2 : ℂ) • A := by
  have e : ∀ t, (A * X sg t).trace = -2 * (ck sg t A : ℂ) := fun t => by
    rw [tr_real (by rw [hA.1, (compactBasis_inCompactSubalgebra sg t).1, Matrix.neg_mul, Matrix.mul_neg, neg_neg]), ck_eq_neg_ip_X sg hA]; push_cast; ring
  have e' : ∀ i, (A * Y sg i).trace = 0 := fun i => by rw [trace_mul_comm]; exact trace_noncompact_mul_compact_eq_zero sg (noncompactBasis_mem sg i) hA
  simp only [TT, e, e', zero_smul, Finset.sum_const_zero, zero_sub, mul_smul, ← Finset.smul_sum,
    Complex.coe_smul, ← eq_sum_compactBasis sg hA]
  rw [neg_smul, neg_neg]
theorem TT_G {A : ComplexFinMatrix N} (hA : InUnitaryLieAlgebra (Sg sg) A) : TT sg A = (2 : ℂ) • A := by
  rw [dec (Z := A), TT_add, TT_P sg (dec_p sg hA), TT_K sg (dec_k sg hA), ← smul_add]
theorem TT_eq (W : ComplexFinMatrix N) : TT sg W = (2 : ℂ) • W := by
  obtain ⟨A, B, hA, hB, rfl⟩ := gl_dec (hS sg) W
  rw [TT_add, TT_smul, TT_G sg hA, TT_G sg hB, smul_add, smul_comm]
theorem casimir_tensor_entry (a b c d : Fin N) : ∑ i, Y sg i a b * Y sg i c d - ∑ t, X sg t a b * X sg t c d =
    if a = d ∧ b = c then ((2 : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (TT_eq sg (single d c 1)) a) b
  simp only [TT, trace_mul_comm (single d c (1 : ℂ)), tr_single, mul_one, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, single_apply] at h
  simp only [mul_comm (Y sg _ a b), mul_comm (X sg _ a b), h, eq_comm (a := a), eq_comm (a := b)]
  split_ifs <;> simp
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
