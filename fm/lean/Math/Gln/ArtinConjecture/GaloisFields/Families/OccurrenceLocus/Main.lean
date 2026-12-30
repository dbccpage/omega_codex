import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.OneDegree
import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.PaddedMatrices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_61
open ArtinGalois.Fam

section
variable {B Z : Type} [CommRing B] [CommRing Z] (C : MatrixComplex B Z)

theorem m_dP (j : ℕ) : C.d j * C.P j = C.d j := by
  conv_rhs => rw [← C.dP j]
  conv_lhs => rw [← C.dP j]
  rw [Matrix.mul_assoc _ (C.P j), C.Pid]

theorem projector_succ_mul_differential (j : ℕ) : C.P (j + 1) * C.d j = C.d j := by
  conv_rhs => rw [← C.dP j]
  conv_lhs => rw [← C.dP j]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C.Pid]

theorem m_Pop (z : Z) (j : ℕ) : C.P j * C.op z j = C.op z j := by
  conv_rhs => rw [← C.opP z j]
  conv_lhs => rw [← C.opP z j]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C.Pid]

theorem hom0 {a b : ∀ i, Matrix (Fin (C.rk i)) (Fin (C.rk i)) B} (h : ChainHomotopic C.d a b) :
    Hom2 (C.d 0) (0 : Matrix (Fin (C.rk 0)) (Fin 0) B) (a 0) (b 0) := by
  obtain ⟨h, h0, -⟩ := h
  exact ⟨0, h 0, by rw [h0, Matrix.zero_mul]; exact (zero_add (h 0 * C.d 0)).symm⟩

theorem homotopic_degree_succ_of_chainHomotopic {a b : ∀ i, Matrix (Fin (C.rk i)) (Fin (C.rk i)) B} (h : ChainHomotopic C.d a b) (j : ℕ) :
    Hom2 (C.d (j + 1)) (C.d j) (a (j + 1)) (b (j + 1)) := by
  obtain ⟨h, -, hS⟩ := h
  exact ⟨h j, h (j + 1), hS j⟩

def deg0 : Deg B Z (C.rk 0) 0 (C.rk 1) where
  P := C.P 0
  d := C.d 0
  e := 0
  op z := C.op z 0
  PP := C.Pid 0
  dP := m_dP C 0
  MulEqSelf := Matrix.mul_zero _
  de := Matrix.mul_zero _
  Pop z := m_Pop C z 0
  operator_differential_compat z := ⟨C.op z 1, C.opc z 0⟩
  ope z := ⟨0, by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
  opMul z z' := hom0 C (C.opMul z z')
  opAdd₂ z z' := hom0 C (C.opAdd₂ z z')
  op1 := hom0 C C.op1

def degreeDatumSucc (j : ℕ) : Deg B Z (C.rk (j + 1)) (C.rk j) (C.rk (j + 2)) where
  P := C.P (j + 1)
  d := C.d (j + 1)
  e := C.d j
  op z := C.op z (j + 1)
  PP := C.Pid _
  dP := m_dP C _
  MulEqSelf := projector_succ_mul_differential C j
  de := C.dd j
  Pop z := m_Pop C z _
  operator_differential_compat z := ⟨C.op z (j + 2), C.opc z (j + 1)⟩
  ope z := ⟨C.op z j, (C.opc z j).symm⟩
  opMul z z' := homotopic_degree_succ_of_chainHomotopic C (C.opMul z z') j
  opAdd₂ z z' := homotopic_degree_succ_of_chainHomotopic C (C.opAdd₂ z z') j
  op1 := homotopic_degree_succ_of_chainHomotopic C C.op1 j

end

theorem f61 : MatrixComplexFactorLocusClosed := by
  intro B Z _ _ C θ i
  rw [← isOpen_compl_iff]
  cases i with
  | zero =>
    convert (deg0 C).isOpen_not_fac θ using 1
    ext p
    have hB : ∀ {L : Type} [Field L] (f : B →+* L), (deg0 C).OneDegreeBoundaries f = C.Bd f 0 := by
      intro L _ f
      show LinearMap.range ((0 : Matrix (Fin (C.rk 0)) (Fin 0) B).map f).mulVecLin = ⊥
      rw [Matrix.map_zero _ (map_zero f), Matrix.mulVecLin_zero, LinearMap.range_zero]
    show ¬ C.Factor θ 0 p ↔ ¬ (deg0 C).Fac _ θ
    unfold MatrixComplex.Factor Deg.Fac
    rw [hB]
    rfl
  | succ j => exact (degreeDatumSucc C j).isOpen_not_fac θ

section pts
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (R : ℕ → ℕ)

theorem chainHomotopic_padM (hR : ∀ n i, C.rk n i ≤ R i) (t t' : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (h : ∀ n, ChainHomotopic (C.d n) (t n) (t' n)) :
    ChainHomotopic (fun i => paddedMatrixFamily (R i) (R (i + 1)) fun n => C.d n i) (fun i => paddedMatrixFamily (R i) (R i) fun n => t n i)
      (fun i => paddedMatrixFamily (R i) (R i) fun n => t' n i) := by
  choose k hk0 hkS using h
  refine ⟨fun i => paddedMatrixFamily (R (i + 1)) (R i) fun n => k n i, ?_, fun i => ?_⟩
  · rw [← pad_sub, ← pad_mul (fun n => hR n _)]
    exact congrArg _ (funext hk0)
  · rw [← pad_sub, ← pad_mul (fun n => hR n _), ← pad_mul (fun n => hR n _), ← pad_add]
    exact congrArg _ (funext fun n => hkS n i)

def toM (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) : MatrixComplex (bT D c) (bT D c) where
  rk := R
  P i := paddedMatrixFamily (R i) (R i) fun n => (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
  Pid i := by rw [← pad_mul (fun n => hR n _)]; simp
  d i := paddedMatrixFamily (R i) (R (i + 1)) fun n => C.d n i
  dP i := by rw [← pad_mul (fun n => hR n _), ← pad_mul (fun n => hR n _)]; simp
  dd i := by
    rw [← pad_mul (fun n => hR n _)]
    exact (congrArg _ (funext fun n => C.dd n i)).trans (pad_zero _ _)
  bnd := hb
  op t i := paddedMatrixFamily (R i) (R i) fun n => C.opT n (t.at n) i
  opP t i := by rw [← pad_mul (fun n => hR n _), ← pad_mul (fun n => hR n _)]; simp
  opc t i := by
    rw [← pad_mul (fun n => hR n _), ← pad_mul (fun n => hR n _)]
    exact congrArg _ (funext fun n => C.opT_isChain n _ i)
  opMul z z' := by
    have := chainHomotopic_padM C R hR (fun n => C.opT n ((z * z').at n)) (fun n i => C.opT n (z.at n) i * C.opT n (z'.at n) i)
      fun n => C.opT_mul n (z.at n) (z'.at n)
    simpa only [pad_mul (fun n => hR n _)] using this
  opAdd₂ z z' := by
    have := chainHomotopic_padM C R hR (fun n => C.opT n ((z + z').at n)) (fun n i => C.opT n (z.at n) i + C.opT n (z'.at n) i)
      fun n => C.opT_add n (z.at n) (z'.at n)
    simpa only [pad_add] using this
  op1 := chainHomotopic_padM C R hR (fun n => C.opT n ((1 : bT D c).at n)) (fun n i => 1) fun n => C.opT1 n

theorem bd_iff (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) {L : Type} [Field L]
    (y : bT D c →+* L) (i : ℕ) (x : Fin (rankAtPoint y fun n => C.rk n i) → L) :
    ev0 (R i) x ∈ (toM C R hR hb).Bd y i ↔ x ∈ BoundariesAtPoint₂ y C.rk C.d i := by
  cases i with
  | zero =>
    simp only [MatrixComplex.Bd, BoundariesAtPoint₂, Submodule.mem_bot]
    constructor
    · exact fun h => extendByZero_injective (y_ind y (hR · 0)).2 (h.trans (funext fun a => by simp [ev0]))
    · rintro rfl; funext a; simp [ev0]; rfl
  | succ j =>
    show (∃ w, (paddedMatrixFamily (R j) (R (j + 1)) fun n => C.d n j).map y *ᵥ w = ev0 _ x) ↔ ∃ w, (matrixFamilyAtPoint y fun n => C.d n j) *ᵥ w = x
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun a => w (Fin.castLE (y_ind y (hR · j)).2 a), extendByZero_injective (y_ind y (hR · (j + 1))).2 ?_⟩
      rw [← pad_mv y (hR · j) (hR · (j + 1)), ← pad_one y (hR · j) w, mulVec_mulVec, ← Matrix.map_mul,
        ← pad_mul (hR · j), ← hw]
      simp
    · rintro ⟨w, rfl⟩
      exact ⟨ev0 _ w, pad_mv y (hR · j) (hR · (j + 1)) _ w⟩

theorem op_mv (hR : ∀ n i, C.rk n i ≤ R i) {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) (t : bT D c) (k : ℕ)
    (x : Fin (rankAtPoint y fun n => C.rk n i) → L) :
    ((paddedMatrixFamily (R i) (R i) fun n => C.opT n (t.at n) i).map y - y t • (1 : Matrix (Fin (R i)) (Fin (R i)) L)) ^ k *ᵥ ev0 (R i) x =
      ev0 (R i) (((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - y t • (1 : Matrix _ _ L)) ^ k *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ih, sub_mulVec, sub_mulVec,
      pad_mv y (hR · i) (hR · i), smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
    funext a
    simp only [ev0, Pi.sub_apply, Pi.smul_apply]
    split_ifs <;> simp

theorem factor_iff (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (i : ℕ)
    (p : PrimeSpectrum (bT D c)) :
    (toM C R hR hb).Factor (RingHom.id _) i p ↔ C.OccursInDegree i (algebraMap (bT D c) p.asIdeal.ResidueField) := by
  set y := algebraMap (bT D c) p.asIdeal.ResidueField
  constructor
  · rintro ⟨v, hP, hd, hk, hv⟩
    obtain ⟨x, rfl⟩ : ∃ x : Fin (rankAtPoint y fun n => C.rk n i) → p.asIdeal.ResidueField, v = ev0 (R i) x :=
      ⟨_, hP.symm.trans (pad_one y (hR · i) v)⟩
    refine ⟨x, ⟨?_, fun t => ?_⟩, fun h => hv ((bd_iff C R hR hb y i x).2 h)⟩
    · refine extendByZero_injective (y_ind y (hR · (i + 1))).2 ?_
      refine ((pad_mv y (hR · i) (hR · (i + 1)) _ x).symm.trans hd).trans ?_
      funext a; simp [ev0]
    · obtain ⟨k, hk⟩ := hk t
      exact ⟨k, (bd_iff C R hR hb y i _).1 (op_mv C R hR y i t k x ▸ hk)⟩
  · rintro ⟨x, ⟨hd, hk⟩, hx⟩
    refine ⟨ev0 (R i) x, ?_, ?_, fun t => ?_, fun h => hx ((bd_iff C R hR hb y i x).1 h)⟩
    · refine (pad_one y (hR · i) _).trans (congrArg _ (funext fun a => ?_))
      exact extendByZero_castLE (y_ind y (hR · i)).2 x a
    · refine (pad_mv y (hR · i) (hR · (i + 1)) _ x).trans ?_
      rw [show (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 from hd]
      funext a; simp [ev0]; rfl
    · obtain ⟨k, hk⟩ := hk t
      exact ⟨k, (op_mv C R hR y i t k x).symm ▸ (bd_iff C R hR hb y i _).2 hk⟩

end pts
end ArtinGaloisProofs.f6_61

namespace ArtinGalois.Fam

theorem occurrenceClosedStatement_holds : OccurrenceClosedStatement := ArtinGaloisProofs.f6_61.f61

theorem occurringPointsClosedOfGeneral_holds : OccurringPointsClosedOfGeneral := by
  intro h61 B D c H C hC i
  obtain ⟨R, hR⟩ := hC.rankBounded
  obtain ⟨m, hm⟩ := C.bnd
  have hR'' : ∀ n j, C.rk n j ≤ if j ≤ m then R j else 0 := by
    intro n j
    split_ifs with hj
    · exact hR n j
    · exact (hm n j (by omega)).le
  have hb : ∃ m', ∀ j, m' < j → (if j ≤ m then R j else 0) = 0 := ⟨m, fun j hj => if_neg (by omega)⟩
  have := h61 _ _ (ArtinGaloisProofs.f6_61.toM C _ hR'' hb) (RingHom.id _) i
  simp only [ArtinGaloisProofs.f6_61.factor_iff] at this
  exact this

end ArtinGalois.Fam
