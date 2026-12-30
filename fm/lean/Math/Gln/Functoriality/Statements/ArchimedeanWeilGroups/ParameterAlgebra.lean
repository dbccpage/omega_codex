import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
open NumberField Matrix Complex
open scoped Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ParameterAlgebra
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)
open SymmetricPowerDeduction (RI)
open SymmetricPowerDeduction.Loc
theorem res_add (a b : RealParameter₃) : restrictRealParameterToComplex (a + b) = restrictRealParameterToComplex a + restrictRealParameterToComplex b := Multiset.add_bind ..
theorem res_zero : restrictRealParameterToComplex 0 = 0 := rfl
theorem ind_add (a b : ComplexParameter₄) : weilInductionComplexReal (a + b) = weilInductionComplexReal a + weilInductionComplexReal b := Multiset.add_bind ..
theorem ind_zero : weilInductionComplexReal 0 = 0 := rfl
theorem res_inl (c : Bool × ℝ) (x : ℝ) : restrictRealParameterToComplex {(.inl c, x)} = {(0, (x : ℂ) + c.2 * I)} := Multiset.singleton_bind ..
theorem res_inr (c : ℕ+ × ℝ) (x : ℝ) : restrictRealParameterToComplex {(.inr c, x)} =
    {(((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * I), (-((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * I)} := Multiset.singleton_bind ..
theorem D_pos {k : ℕ} (h : 0 < k) (t : ℝ) : RI.D k t = {.inr (⟨k, h⟩, t)} := dif_pos h
theorem D_zero (t : ℝ) : RI.D 0 t = {.inl (false, t), .inl (true, t)} := dif_neg (lt_irrefl _)
theorem res_D (k : ℕ) (t x : ℝ) : restrictRealParameterToComplex ((RI.D k t).map fun c => (c, x)) =
    {((k : ℤ), (x : ℂ) + t * I), (-(k : ℤ), (x : ℂ) + t * I)} := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [D_zero, show ({.inl (false, t), .inl (true, t)} : Multiset RI) = {.inl (false, t)} + {.inl (true, t)} from rfl,
      Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, res_add, res_inl, res_inl]
    simp only [Nat.cast_zero, neg_zero]
    rfl
  · rw [D_pos h]
    simp only [Multiset.map_singleton, res_inr]
    rfl
theorem ind_single (a : ℤ × ℂ) : weilInductionComplexReal {a} = (RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re) := Multiset.singleton_bind ..
theorem cast_re_im (u : ℂ) : (u.re : ℂ) + u.im * I = u := Complex.re_add_im u
theorem resRC_weilInduction_singleton (a : ℤ × ℂ) : restrictRealParameterToComplex (weilInductionComplexReal {a}) = {a} + cjC {a} := by
  obtain ⟨l, u⟩ := a
  rw [ind_single, res_D]
  simp only [cast_re_im, cjC, Multiset.map_singleton, Multiset.insert_eq_cons, Multiset.singleton_add]
  rcases Int.natAbs_eq l with h | h
  · rw [← h]
  · rw [show ((l.natAbs : ℕ) : ℤ) = -l by omega, neg_neg, ← Multiset.singleton_add, ← Multiset.singleton_add, add_comm]
theorem conj_complexParameter_add (a b : ComplexParameter₄) : cjC (a + b) = cjC a + cjC b := Multiset.map_add ..
theorem res_ind (φ : ComplexParameter₄) : restrictRealParameterToComplex (weilInductionComplexReal φ) = φ + cjC φ := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, ind_add, res_add, ih, resRC_weilInduction_singleton, conj_complexParameter_add]; abel
theorem weilInduction_conj (φ : ComplexParameter₄) : weilInductionComplexReal (cjC φ) = weilInductionComplexReal φ := AutomorphicRepresentationsGL.CM.weilInductionComplexReal_map_neg φ
theorem conj_resRC_singleton (a : RI × ℝ) : cjC (restrictRealParameterToComplex {a}) = restrictRealParameterToComplex {a} := by
  obtain ⟨c | c, x⟩ := a
  · rw [res_inl]; simp [cjC]
  · rw [res_inr]
    simp only [cjC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, neg_neg]
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm]
theorem conj_resRC (φ : RealParameter₃) : cjC (restrictRealParameterToComplex φ) = restrictRealParameterToComplex φ := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih => rw [← Multiset.singleton_add, res_add, conj_complexParameter_add, ih, conj_resRC_singleton]
theorem card_res1 (a : RI × ℝ) : (restrictRealParameterToComplex {a}).card = a.1.dim := by
  obtain ⟨c | c, x⟩ := a
  · rw [res_inl]; rfl
  · rw [res_inr]; rfl
theorem card_res (φ : RealParameter₃) : (restrictRealParameterToComplex φ).card = dimR φ := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, res_add, Multiset.card_add, ih, card_res1]
    simp [dimR]
theorem tenC_add_left (a b c : ComplexParameter₄) : tensorComplexParameter₂ (a + b) c = tensorComplexParameter₂ a c + tensorComplexParameter₂ b c := Multiset.add_bind ..
theorem tensorComplexParameter_add_right₂ (a b c : ComplexParameter₄) : tensorComplexParameter₂ a (b + c) = tensorComplexParameter₂ a b + tensorComplexParameter₂ a c := by
  simp [tensorComplexParameter₂, Multiset.map_add, Multiset.bind_add]
theorem tenC_zero_left (a : ComplexParameter₄) : tensorComplexParameter₂ 0 a = 0 := rfl
theorem tensorComplexParameter_zero_right₂ (a : ComplexParameter₄) : tensorComplexParameter₂ a 0 = 0 := by simp [tensorComplexParameter₂]
theorem tensorComplexParameter_singleton_singleton (a b : ℤ × ℂ) : tensorComplexParameter₂ {a} {b} = {a + b} := by simp [tensorComplexParameter₂]
theorem tensorRealParameter_singleton_singleton (a b : RI × ℝ) : tensorRealParameter₂ {a} {b} = (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2) :=
  (Multiset.singleton_bind ..).trans (Multiset.singleton_bind ..)
theorem pr {l l' : ℤ} {u u' : ℂ} (h : l = l') (k : u = u') : ({(l, u)} : ComplexParameter₄) = {(l', u')} := by rw [h, k]
theorem pair (a b : ℤ × ℂ) : ({a, b} : ComplexParameter₄) = {a} + {b} := rfl
theorem four (p q : ℤ) (u v w : ℂ) (h : u + v = w) : ({(p + q, w), (-(p + q), w)} + {(p - q, w), (-(p - q), w)} : ComplexParameter₄) =
    tensorComplexParameter₂ {(p, u), (-p, u)} {(q, v), (-q, v)} := by
  simp only [pair, tenC_add_left, tensorComplexParameter_add_right₂, tensorComplexParameter_singleton_singleton, Prod.mk_add_mk, h]
  rw [show -(p + q) = -p + -q by ring, show p - q = p + -q by ring, show -(p + -q) = -p + q by ring]
  abel
theorem resRC_tensor_singleton (a b : RI × ℝ) : restrictRealParameterToComplex (tensorRealParameter₂ {a} {b}) = tensorComplexParameter₂ (restrictRealParameterToComplex {a}) (restrictRealParameterToComplex {b}) := by
  obtain ⟨c | c, x⟩ := a <;> obtain ⟨d | d, y⟩ := b <;> rw [tensorRealParameter_singleton_singleton]
  · rw [res_inl, res_inl, tensorComplexParameter_singleton_singleton]
    show restrictRealParameterToComplex ((({.inl (xor c.1 d.1, c.2 + d.2)} : Multiset RI)).map _) = _
    rw [Multiset.map_singleton, res_inl]
    simp only [Prod.mk_add_mk]
    exact pr (by simp) (by push_cast; ring)
  · rw [res_inl, res_inr, pair, tensorComplexParameter_add_right₂, tensorComplexParameter_singleton_singleton, tensorComplexParameter_singleton_singleton]
    show restrictRealParameterToComplex ((({.inr (d.1, c.2 + d.2)} : Multiset RI)).map _) = _
    rw [Multiset.map_singleton, res_inr, pair]
    simp only [Prod.mk_add_mk]
    exact congrArg₂ (· + ·) (pr (by simp) (by push_cast; ring)) (pr (by simp) (by push_cast; ring))
  · rw [res_inl, res_inr, pair, tenC_add_left, tensorComplexParameter_singleton_singleton, tensorComplexParameter_singleton_singleton]
    show restrictRealParameterToComplex ((({.inr (c.1, c.2 + d.2)} : Multiset RI)).map _) = _
    rw [Multiset.map_singleton, res_inr, pair]
    simp only [Prod.mk_add_mk]
    exact congrArg₂ (· + ·) (pr (by simp) (by push_cast; ring)) (pr (by simp) (by push_cast; ring))
  · rw [res_inr, res_inr]
    show restrictRealParameterToComplex ((RI.D _ _ + RI.D _ _).map _) = _
    rw [Multiset.map_add, res_add, res_D, res_D]
    have hw : (x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I) = ((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [← four _ _ _ _ _ hw]
    rcases Int.natAbs_eq (((c.1 : ℕ) : ℤ) - (d.1 : ℕ)) with h | h
    · rw [← h]; push_cast; rfl
    · rw [show ((((((c.1 : ℕ) : ℤ) - (d.1 : ℕ)).natAbs : ℕ)) : ℤ) = -(((c.1 : ℕ) : ℤ) - (d.1 : ℕ)) by omega, neg_neg]
      push_cast
      simp only [pair]
      abel
theorem tR_add_l (a b c : RealParameter₃) : tensorRealParameter₂ (a + b) c = tensorRealParameter₂ a c + tensorRealParameter₂ b c := add_tensorParameter (l := WeilDeligneTheory.locR) a b c
theorem tR_add_r (a b c : RealParameter₃) : tensorRealParameter₂ a (b + c) = tensorRealParameter₂ a b + tensorRealParameter₂ a c := tensorParameter_add (l := WeilDeligneTheory.locR) a b c
theorem tR_zero_r (a : RealParameter₃) : tensorRealParameter₂ a 0 = 0 := tensorParameter_zero (l := WeilDeligneTheory.locR) a
theorem tR_zero_l (a : RealParameter₃) : tensorRealParameter₂ 0 a = 0 := zero_tensorParameter (l := WeilDeligneTheory.locR) a
theorem resRC_tenR (φ ψ : RealParameter₃) : restrictRealParameterToComplex (tensorRealParameter₂ φ ψ) = tensorComplexParameter₂ (restrictRealParameterToComplex φ) (restrictRealParameterToComplex ψ) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, tR_add_l, res_add, res_add, tenC_add_left, ih]
    congr 1
    clear ih
    induction ψ using Multiset.induction_on with
    | empty => rw [tR_zero_r, res_zero, tensorComplexParameter_zero_right₂]
    | cons b ψ ih' =>
      rw [← Multiset.singleton_add, tR_add_r, res_add, res_add, tensorComplexParameter_add_right₂, ih', resRC_tensor_singleton]
theorem conj_tensorComplexParameter₂ (φ ψ : ComplexParameter₄) : cjC (tensorComplexParameter₂ φ ψ) = tensorComplexParameter₂ (cjC φ) (cjC ψ) := by
  simp only [cjC, tensorComplexParameter₂, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  congr 1
  ext a : 1
  refine Multiset.map_congr rfl fun b _ => ?_
  simp [add_comm]
theorem bind_D_inl (k : ℕ) (t : ℝ) (c : Bool × ℝ) :
    (RI.D k t).bind (fun q => RI.realWeilTensorDecomposition q (.inl c)) = RI.D k (t + c.2) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · obtain ⟨e, s⟩ := c
    rw [D_zero, D_zero, show ({.inl (false, t), .inl (true, t)} : Multiset RI) = {.inl (false, t)} + {.inl (true, t)} from rfl,
      Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind]
    cases e
    · rfl
    · show ({.inl (true, t + s)} + {.inl (false, t + s)} : Multiset RI) = {.inl (false, t + s)} + {.inl (true, t + s)}
      exact add_comm _ _
  · rw [D_pos h, D_pos h, Multiset.singleton_bind]; rfl
theorem bind_D_inr (k : ℕ) (t : ℝ) (d : ℕ+ × ℝ) : (RI.D k t).bind (fun q => RI.realWeilTensorDecomposition q (.inr d)) =
    RI.D (k + d.1) (t + d.2) + RI.D (((k : ℤ) - (d.1 : ℕ)).natAbs) (t + d.2) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [D_zero, show ({.inl (false, t), .inl (true, t)} : Multiset RI) = {.inl (false, t)} + {.inl (true, t)} from rfl,
      Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind,
      show (((0 : ℕ) : ℤ) - (d.1 : ℕ)).natAbs = (d.1 : ℕ) by simp, zero_add, D_pos d.1.pos]
    rfl
  · rw [D_pos h, Multiset.singleton_bind]; rfl
theorem tenR_map_singleton (S : Multiset RI) (x : ℝ) (b : RI × ℝ) : tensorRealParameter₂ (S.map fun c => (c, x)) {b} =
    (S.bind fun q => RI.realWeilTensorDecomposition q b.1).map fun c => (c, x + b.2) := by
  induction S using Multiset.induction_on with
  | empty => exact tR_zero_l _
  | cons q S ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, tR_add_l, ih, Multiset.map_singleton, tensorRealParameter_singleton_singleton,
      Multiset.add_bind, Multiset.singleton_bind, Multiset.map_add]
theorem tensor_weilInduction_singleton (a : ℤ × ℂ) (b : RI × ℝ) : tensorRealParameter₂ (weilInductionComplexReal {a}) {b} = weilInductionComplexReal (tensorComplexParameter₂ {a} (restrictRealParameterToComplex {b})) := by
  obtain ⟨l, u⟩ := a
  obtain ⟨c | d, y⟩ := b
  · rw [ind_single, tenR_map_singleton, res_inl, tensorComplexParameter_singleton_singleton, ind_single]
    simp only [Prod.mk_add_mk, add_zero]
    rw [bind_D_inl]
    simp
  · rw [ind_single, tenR_map_singleton, res_inr, pair, tensorComplexParameter_add_right₂, tensorComplexParameter_singleton_singleton, tensorComplexParameter_singleton_singleton, ind_add, ind_single, ind_single]
    simp only [Prod.mk_add_mk]
    rw [bind_D_inr, Multiset.map_add]
    simp only [add_im, add_re, ofReal_im, ofReal_re, mul_im, mul_re, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, sub_self]
    rcases le_total 0 l with h | h
    · rw [show (l + ((d.1 : ℕ) : ℤ)).natAbs = l.natAbs + (d.1 : ℕ) by omega,
        show (l + -((d.1 : ℕ) : ℤ)).natAbs = ((l.natAbs : ℤ) - (d.1 : ℕ)).natAbs by omega]
    · rw [show (l + ((d.1 : ℕ) : ℤ)).natAbs = ((l.natAbs : ℤ) - (d.1 : ℕ)).natAbs by omega,
        show (l + -((d.1 : ℕ) : ℤ)).natAbs = l.natAbs + (d.1 : ℕ) by omega, add_comm]
theorem tensor_weilInduction (φ : ComplexParameter₄) (ψ : RealParameter₃) : tensorRealParameter₂ (weilInductionComplexReal φ) ψ = weilInductionComplexReal (tensorComplexParameter₂ φ (restrictRealParameterToComplex ψ)) := by
  induction φ using Multiset.induction_on with
  | empty => exact tR_zero_l _
  | cons a φ ih =>
    rw [← Multiset.singleton_add, ind_add, tR_add_l, ih, tenC_add_left, ind_add]
    congr 1
    clear ih
    induction ψ using Multiset.induction_on with
    | empty => rw [tR_zero_r, res_zero, tensorComplexParameter_zero_right₂, ind_zero]
    | cons b ψ ih' =>
      rw [← Multiset.singleton_add, tR_add_r, res_add, tensorComplexParameter_add_right₂, ind_add, ih', tensor_weilInduction_singleton]
end ArchimedeanWeilGroup.ParameterAlgebra
end
