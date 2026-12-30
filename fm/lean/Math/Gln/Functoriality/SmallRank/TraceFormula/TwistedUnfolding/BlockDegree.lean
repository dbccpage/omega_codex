import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {N : ℕ} {R : Type} [CommRing R]
def leadingBlockCut (j : ℕ) (x : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  of fun a b => if (a : ℕ) < j ∧ (b : ℕ) < j then x a b else if a = b then 1 else 0
def singleBlockCut (I : Finset ℕ) (p : ℕ) (x : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  of fun a b => if bk I a = p ∧ bk I b = p then x a b else if a = b then 1 else 0
def nB (N : ℕ) (I : Finset ℕ) (p : ℕ) : ℕ := (Finset.univ.filter fun a : Fin N => bk I a = p).card
def nestedBlockPairs (N : ℕ) (I I' : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun p : Fin N × Fin N => bk I p.1 = bk I p.2 ∧ bk I' p.1 < bk I' p.2).image fun p => (bk I' p.1, bk I' p.2)
def TM (I I' : Finset ℕ) (h g : Matrix (Fin N) (Fin N) R) : Matrix (RelativeUnipotentIndex N I I') (RelativeUnipotentIndex N I I') R :=
  of fun p q => h q.1.1 p.1.1 * g p.1.2 q.1.2
def UnipotentConjDet : Prop := ∀ (R : Type) [CommRing R] (N : ℕ) (I I' : Finset ℕ), I ⊆ I' → ∀ g : GL (Fin N) R, isBlockDiagonalFor I' g.val →
  (TM I I' (g⁻¹).val g.val).det * ∏ r ∈ nestedBlockPairs N I I', (singleBlockCut I' r.1 g.val).det ^ nB N I' r.2 =
    ∏ r ∈ nestedBlockPairs N I I', (singleBlockCut I' r.2 g.val).det ^ nB N I' r.1
def UpperLeftBlockDetProduct : Prop := ∀ (R : Type) [CommRing R] (N : ℕ) (I : Finset ℕ) (g : Matrix (Fin N) (Fin N) R), isBlockDiagonalFor I g → ∀ j ∈ I,
  (leadingBlockCut j g).det = ∏ p ∈ Finset.range (I.filter (· ≤ j)).card, (singleBlockCut I p g).det
def StandardSubspaceDegree : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (I : Finset ℕ), (∀ j ∈ I, j ≤ N) → ∀ x ∈ AdelicLevi₂ E (N := N) I, ∀ j ∈ I,
  ∃ t : AutomorphicRepresentationsGL.IdeleGroup₃ E, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele t = (leadingBlockCut j (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ x)).det ∧ deg x (standardFlagSubspace E N j) = Real.log (AutomorphicRepresentationsGL.abI t)
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def sJ (N : ℕ) (I' : Finset ℕ) (c : ℕ) : ℕ := (Finset.univ.filter fun a : Fin N => bk I' a < c).card
def StandardBlockDegree (I' : Finset ℕ) (c : ℕ) (x : AdelicGeneralLinear E N) : ℝ := deg x (standardFlagSubspace E N (sJ N I' c))
def BlockLogNormDet (I' : Finset ℕ) (p : ℕ) (x : AdelicGeneralLinear E N) : ℝ := StandardBlockDegree I' (p + 1) x - StandardBlockDegree I' p x
def dF (I I' : Finset ℕ) (x : AdelicGeneralLinear E N) : ℝ :=
  Real.exp (∑ r ∈ nestedBlockPairs N I I', ((nB N I' r.2 : ℝ) * BlockLogNormDet I' r.1 x - (nB N I' r.1 : ℝ) * BlockLogNormDet I' r.2 x))
def ModulusEqInvIdeleNormDet : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ), IsThetaStableBreakSet N I' → I ⊆ I' → 1 ≤ N →
  ∀ m ∈ AdelicLevi₂ E (N := N) I', ∀ t : AutomorphicRepresentationsGL.IdeleGroup₃ E, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele t = (TM I I' (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m⁻¹) (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det → dF I I' m = (AutomorphicRepresentationsGL.abI t)⁻¹
def ModulusBoundedByPolygon : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ), IsThetaStableBreakSet N I' → 1 ≤ N →
  ∃ C : ℝ, ∀ (h2 : DegreeSupermodularNorthcott) (m : AdelicGeneralLinear E N), m ∈ AdelicLevi₂ E (N := N) I' → standardFlagPolygonIndicator h2 I' m = 1 → ∀ S : ℝ, 0 ≤ S → (∀ j, j ≤ N → pol h2 m j ≤ S) →
    dF I I' m ≤ Real.exp (C * (S + 1)) ∧ (dF I I' m)⁻¹ ≤ Real.exp (C * (S + 1))
end Ct
end C
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem blockIndex_eq_of_subset₂ (h : I ⊆ I') {a b : Fin N} (e : bk I' a = bk I' b) : bk I a = bk I b := by
  rcases le_total a b with l | l
  · exact (FundamentalDomainFolding.bk_eq_iff_of_le l).2 fun i hi h1 => (FundamentalDomainFolding.bk_eq_iff_of_le l).1 e i (h hi) h1
  · exact ((FundamentalDomainFolding.bk_eq_iff_of_le l).2 fun i hi h1 => (FundamentalDomainFolding.bk_eq_iff_of_le l).1 e.symm i (h hi) h1).symm
theorem blockIndex_le_card (a : Fin N) : bk I' a ≤ I'.card := Finset.card_filter_le _ _
variable {R : Type} [CommRing R]
theorem blockDiagonal_mono₂ (h : I ⊆ I') {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I' x) : isBlockDiagonalFor I x :=
  fun a b e => hx a b fun e' => e (blockIndex_eq_of_subset₂ h e')
def sA (I I' : Finset ℕ) (A : Matrix (Fin N) (Fin N) R) : Prop := ∀ a b, A a b ≠ 0 → bk I a = bk I b ∧ bk I' a < bk I' b
theorem sA_zero : sA I I' (0 : Matrix (Fin N) (Fin N) R) := fun a b h => absurd rfl h
theorem sA_add {A B : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) (hB : sA I I' B) : sA I I' (A + B) := fun a b h => by
  by_cases h1 : A a b = 0
  · exact hB a b fun h2 => h (by simp [h1, h2])
  · exact hA a b h1
theorem sA_neg {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) : sA I I' (-A) := fun a b h =>
  hA a b fun h1 => h (by simp [h1])
theorem sA_sum {ι : Type} (s : Finset ι) {A : ι → Matrix (Fin N) (Fin N) R} (hA : ∀ i ∈ s, sA I I' (A i)) :
    sA I I' (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sA_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sA_add (hA i (Finset.mem_insert_self _ _)) (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))
theorem ex_mul {A B : Matrix (Fin N) (Fin N) R} {a b : Fin N} (h : (A * B) a b ≠ 0) : ∃ c, A a c ≠ 0 ∧ B c b ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : A a c = 0
  · simp [h1]
  · simp [hc c h1]
theorem sA_mul {A B : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) (hB : sA I I' B) : sA I I' (A * B) := fun a b h => by
  obtain ⟨c, h1, h2⟩ := ex_mul h
  exact ⟨(hA _ _ h1).1.trans (hB _ _ h2).1, (hA _ _ h1).2.trans (hB _ _ h2).2⟩
theorem sA_conj (hI : I ⊆ I') {g h A : Matrix (Fin N) (Fin N) R} (hg : isBlockDiagonalFor I' g) (hh : isBlockDiagonalFor I' h) (hA : sA I I' A) :
    sA I I' (g * A * h) := fun a b e => by
  obtain ⟨d, h1, h2⟩ := ex_mul e
  obtain ⟨c, h3, h4⟩ := ex_mul h1
  have e1 : bk I' a = bk I' c := by_contra fun q => h3 (hg _ _ q)
  have e2 : bk I' d = bk I' b := by_contra fun q => h2 (hh _ _ q)
  exact ⟨(blockIndex_eq_of_subset₂ hI e1).trans ((hA _ _ h4).1.trans (blockIndex_eq_of_subset₂ hI e2)), by rw [e1, ← e2]; exact (hA _ _ h4).2⟩
theorem sA_pow_ne {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) (k : ℕ) : ∀ a b, (A ^ k) a b ≠ 0 → bk I' a + k ≤ bk I' b := by
  induction k with
  | zero =>
    intro a b h
    have : a = b := by
      by_contra q
      exact h (by simp [one_apply_ne q])
    simp [this]
  | succ k ih =>
    intro a b h
    rw [pow_succ] at h
    obtain ⟨c, h1, h2⟩ := ex_mul h
    have := ih _ _ h1
    have := (hA _ _ h2).2
    omega
theorem sA_pow_zero {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) : A ^ (I'.card + 1) = 0 := by
  ext a b
  by_contra h
  have := sA_pow_ne hA _ a b h
  have := blockIndex_le_card (I' := I') b
  simp only [Matrix.zero_apply] at *
  omega
theorem sA_pow {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) (k : ℕ) : sA I I' (A ^ (k + 1)) := by
  induction k with
  | zero => simpa using hA
  | succ k ih => rw [pow_succ]; exact sA_mul ih hA
def iV (I' : Finset ℕ) (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := ∑ k ∈ Finset.range (I'.card + 1), (-A) ^ k
theorem one_add_mul_iV {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) : (1 + A) * iV I' A = 1 := by
  have := mul_neg_geom_sum (-A) (I'.card + 1)
  rw [sub_neg_eq_add, show (-A) ^ (I'.card + 1) = 0 from sA_pow_zero (sA_neg hA), sub_zero] at this
  exact this
theorem unipotentInverse_mul_one_add {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) : iV I' A * (1 + A) = 1 := by
  have := geom_sum_mul_neg (-A) (I'.card + 1)
  rw [sub_neg_eq_add, show (-A) ^ (I'.card + 1) = 0 from sA_pow_zero (sA_neg hA), sub_zero] at this
  exact this
theorem relativeNilpotent_unipotentInverse_sub_one {A : Matrix (Fin N) (Fin N) R} (hA : sA I I' A) : sA I I' (iV I' A - 1) := by
  rw [iV, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  exact sA_sum _ fun k _ => sA_pow (sA_neg hA) k
variable (R) in
def RelativeUnipotentSubgroup (I I' : Finset ℕ) : Subgroup (GL (Fin N) R) where
  carrier := {x | sA I I' (x.val - 1)}
  mul_mem' {x y} hx hy := by
    have e : (x * y).val - 1 = (x.val - 1) * (y.val - 1) + (x.val - 1) + (y.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    show sA I I' _
    rw [e]; exact sA_add (sA_add (sA_mul hx hy) hx) hy
  one_mem' := by simpa using sA_zero
  inv_mem' {x} hx := by
    have e : (x⁻¹).val = iV I' (x.val - 1) := by
      have h1 := one_add_mul_iV (A := x.val - 1) hx
      rw [add_sub_cancel] at h1
      calc (x⁻¹).val = (x⁻¹).val * (x.val * iV I' (x.val - 1)) := by rw [h1, mul_one]
        _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    show sA I I' _
    rw [e]; exact relativeNilpotent_unipotentInverse_sub_one hx
theorem mem_relativeUnipotentSubgroup_iff {x : GL (Fin N) R} : x ∈ RelativeUnipotentSubgroup R I I' ↔ sA I I' (x.val - 1) := Iff.rfl
theorem sA_iff {x : Matrix (Fin N) (Fin N) R} : sA I I' (x - 1) ↔ isBlockUnipotentFor I' x ∧ isBlockDiagonalFor I x := by
  constructor
  · intro h
    have key : ∀ a b, a ≠ b → ¬ (bk I a = bk I b ∧ bk I' a < bk I' b) → x a b = 0 := fun a b e q => by
      by_contra h1
      exact q (h a b (by simpa [Matrix.sub_apply, one_apply_ne e] using h1))
    refine ⟨⟨fun a b e => key a b (fun q => by simp [q] at e) (fun q => by omega), fun a b e => ?_⟩, fun a b e => key a b (fun q => by simp [q] at e) fun q => e q.1⟩
    split_ifs with q
    · subst q
      by_contra h1
      have := (h a a (by rw [Matrix.sub_apply, one_apply_eq]; exact sub_ne_zero.2 h1)).2
      omega
    · exact key a b q fun q' => by omega
  · rintro ⟨⟨h1, h2⟩, h3⟩ a b h
    have ab : a ≠ b := fun q => h (by
      subst q
      rw [Matrix.sub_apply, h2 a a rfl]; simp)
    have hx : x a b ≠ 0 := by simpa [Matrix.sub_apply, one_apply_ne ab] using h
    refine ⟨by_contra fun q => hx (h3 a b q), ?_⟩
    rcases lt_trichotomy (bk I' a) (bk I' b) with q | q | q
    · exact q
    · exact absurd (by rw [h2 a b q, if_neg ab]) hx
    · exact absurd (h1 a b q) hx
def sV (I I' : Finset ℕ) (u : RelativeUnipotentIndex N I I' → R) : Matrix (Fin N) (Fin N) R :=
  of fun a b => if h : bk I a = bk I b ∧ bk I' a < bk I' b then u ⟨(a, b), h⟩ else 0
theorem relativeNilpotent_coordinateMatrix (u : RelativeUnipotentIndex N I I' → R) : sA I I' (sV I I' u) := fun a b h => by
  by_contra q
  exact h (by simp [sV, q])
theorem unipotentMatrix_eq_one_add_coordinateMatrix (u : RelativeUnipotentIndex N I I' → ℂ) : nV I I' u = 1 + sV I I' u := rfl
def cV (I I' : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) (p : RelativeUnipotentIndex N I I') : R := x p.1.1 p.1.2
theorem unipotentCoords_coordMatrix (u : RelativeUnipotentIndex N I I' → R) : cV I I' (sV I I' u) = u := by
  funext ⟨⟨a, b⟩, h⟩
  simp [cV, sV, h.1, h.2]
theorem coordMatrix_unipotentCoords {A : Matrix (Fin N) (Fin N) R} (h : sA I I' A) : sV I I' (cV I I' A) = A := by
  ext a b
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simp [sV, cV, q.1, q.2]
  · simp only [sV, of_apply, dif_neg q]
    by_contra h1
    exact q (h a b (Ne.symm h1))
def unipotentOfCoordinates (I I' : Finset ℕ) (u : RelativeUnipotentIndex N I I' → R) : GL (Fin N) R :=
  ⟨1 + sV I I' u, iV I' (sV I I' u), one_add_mul_iV (relativeNilpotent_coordinateMatrix u), unipotentInverse_mul_one_add (relativeNilpotent_coordinateMatrix u)⟩
theorem unipotentOfCoordinates_val (u : RelativeUnipotentIndex N I I' → R) : (unipotentOfCoordinates I I' u).val = 1 + sV I I' u := rfl
theorem unipotentOfCoordinates_mem (u : RelativeUnipotentIndex N I I' → R) : unipotentOfCoordinates I I' u ∈ RelativeUnipotentSubgroup R I I' := by
  show sA I I' _
  rw [unipotentOfCoordinates_val, add_sub_cancel_left]; exact relativeNilpotent_coordinateMatrix u
theorem cV_unipotentOfCoordinates_sub_one (u : RelativeUnipotentIndex N I I' → R) : cV I I' ((unipotentOfCoordinates I I' u).val - 1) = u := by
  rw [unipotentOfCoordinates_val, add_sub_cancel_left, unipotentCoords_coordMatrix]
theorem unipotentOfCoordinates_coordinates_sub_one {x : GL (Fin N) R} (hx : x ∈ RelativeUnipotentSubgroup R I I') : unipotentOfCoordinates I I' (cV I I' (x.val - 1)) = x := by
  apply Units.ext
  rw [unipotentOfCoordinates_val, coordMatrix_unipotentCoords hx, add_sub_cancel]
section top
variable [TopologicalSpace R] [IsTopologicalRing R]
theorem continuous_coordinateMatrix : Continuous fun u : RelativeUnipotentIndex N I I' → R => sV I I' u := by
  refine continuous_matrix fun a b => ?_
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simpa [sV, q.1, q.2] using continuous_apply (⟨(a, b), q⟩ : RelativeUnipotentIndex N I I')
  · simpa [sV, q] using continuous_const
theorem continuous_unipotentOfCoordinates : Continuous fun u : RelativeUnipotentIndex N I I' → R => unipotentOfCoordinates I I' u := by
  refine Units.continuous_iff.2 ⟨continuous_const.add continuous_coordinateMatrix, ?_⟩
  show Continuous fun u : RelativeUnipotentIndex N I I' → R => iV I' (sV I I' u)
  exact continuous_finsetSum _ fun k _ => (continuous_coordinateMatrix.neg).pow k
def hV (I I' : Finset ℕ) : (RelativeUnipotentIndex N I I' → R) ≃ₜ RelativeUnipotentSubgroup (N := N) R I I' where
  toFun u := ⟨unipotentOfCoordinates I I' u, unipotentOfCoordinates_mem u⟩
  invFun x := cV I I' (x.1.val - 1)
  left_inv u := cV_unipotentOfCoordinates_sub_one u
  right_inv x := Subtype.ext (unipotentOfCoordinates_coordinates_sub_one x.2)
  continuous_toFun := continuous_unipotentOfCoordinates.subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : RelativeUnipotentSubgroup (N := N) R I I' => (x.1.val - 1 : Matrix (Fin N) (Fin N) R) :=
      (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
    exact continuous_pi fun p => h.matrix_elem p.1.1 p.1.2
end top
theorem mul_blk {y n : Matrix (Fin N) (Fin N) R} (hy : isBlockDiagonalFor I' y) (hn : sA I I' (n - 1)) {a b : Fin N}
    (e : bk I' a = bk I' b) : (y * n) a b = y a b := by
  have h : (y * (n - 1)) a b = 0 := by
    by_contra q
    obtain ⟨c, h1, h2⟩ := ex_mul q
    have e1 : bk I' a = bk I' c := by_contra fun q => h1 (hy _ _ q)
    have := (hn _ _ h2).2
    omega
  have e2 : y * n = y + y * (n - 1) := by noncomm_ring
  rw [e2, Matrix.add_apply, h, add_zero]
theorem blk_mul {y n : Matrix (Fin N) (Fin N) R} (hy : isBlockDiagonalFor I' y) (hn : sA I I' (n - 1)) {a b : Fin N}
    (e : bk I' a = bk I' b) : (n * y) a b = y a b := by
  have h : ((n - 1) * y) a b = 0 := by
    by_contra q
    obtain ⟨c, h1, h2⟩ := ex_mul q
    have e1 : bk I' c = bk I' b := by_contra fun q => h2 (hy _ _ q)
    have := (hn _ _ h1).2
    omega
  have e2 : n * y = y + (n - 1) * y := by noncomm_ring
  rw [e2, Matrix.add_apply, h, add_zero]
theorem conj_mem (hI : I ⊆ I') {g : GL (Fin N) R} (hg : isBlockDiagonalFor I' g.val) {n : GL (Fin N) R} (hn : n ∈ RelativeUnipotentSubgroup R I I') :
    g * n * g⁻¹ ∈ RelativeUnipotentSubgroup R I I' := by
  have e : (g * n * g⁻¹).val - 1 = g.val * (n.val - 1) * (g⁻¹).val := by
    have : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, this]
  show sA I I' _
  rw [e]; exact sA_conj hI hg (FundamentalDomainFolding.blockDiagonal_inv₂ hg) hn
theorem blkM_of_mem_NS {n : GL (Fin N) R} (hn : n ∈ RelativeUnipotentSubgroup R I I') : isBlockDiagonalFor I n.val := (sA_iff.1 hn).2
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open Matrix MeasureTheory Measure
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem det_one_add {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V}
    (hT : IsNilpotent T) : LinearMap.det (1 + T) = 1 := by
  have h : IsNilpotent (-T) := hT.neg
  have c := (LinearMap.isNilpotent_iff_charpoly _).1 h
  have e := LinearMap.eval_charpoly (-T) (1 : ℝ)
  rw [c] at e
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one, sub_neg_eq_add] at e
  exact e.symm
def Lin (I I' : Finset ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ) : (RelativeUnipotentIndex N I I' → ℂ) →ₗ[ℝ] (RelativeUnipotentIndex N I I' → ℂ) where
  toFun u := cV I I' (X * sV I I' u * Y)
  map_add' u v := by
    have : sV I I' (u + v) = sV I I' u + sV I I' v := by
      ext a b
      by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b <;> simp [sV, q]
    funext p
    simp [cV, this, mul_add, add_mul]
  map_smul' c u := by
    have : sV I I' (c • u) = (c : ℂ) • sV I I' u := by
      ext a b
      by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b <;> simp [sV, q]
    funext p
    simp [cV, this]
theorem Lin_apply (X Y : Matrix (Fin N) (Fin N) ℂ) (u : RelativeUnipotentIndex N I I' → ℂ) : Lin I I' X Y u = cV I I' (X * sV I I' u * Y) := rfl
theorem sV_Lin_eq_mul_mul {X Y : Matrix (Fin N) (Fin N) ℂ} {u : RelativeUnipotentIndex N I I' → ℂ} (h : sA I I' (X * sV I I' u * Y)) :
    sV I I' (Lin I I' X Y u) = X * sV I I' u * Y := coordMatrix_unipotentCoords h
theorem mp_lin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure] {L : V →ₗ[ℝ] V} (h : LinearMap.det L = 1) (c : V) :
    MeasurePreserving (fun u => c + L u) μ μ := by
  have hL : MeasurePreserving L μ μ := ⟨L.continuous_of_finiteDimensional.measurable, by
    rw [map_linearMap_addHaar_eq_smul_addHaar μ (by rw [h]; exact one_ne_zero), h]; simp⟩
  exact (measurePreserving_add_left μ c).comp hL
theorem mp_left {a : GL (Fin N) ℂ} (ha : a ∈ RelativeUnipotentSubgroup ℂ I I') :
    MeasurePreserving (fun u : RelativeUnipotentIndex N I I' → ℂ => cV I I' ((a * unipotentOfCoordinates I I' u).val - 1)) volume volume := by
  set B : Matrix (Fin N) (Fin N) ℂ := a.val - 1 with hB
  have hBs : sA I I' B := ha
  set T := Lin I I' B 1 with hT
  have sAT : ∀ u, sA I I' (B * sV I I' u * 1) := fun u => by
    rw [mul_one]; exact sA_mul hBs (relativeNilpotent_coordinateMatrix u)
  have hp : ∀ k u, sV I I' ((T ^ k) u) = B ^ k * sV I I' u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', Module.End.mul_apply]
      show sV I I' (Lin I I' B 1 ((T ^ k) u)) = _
      rw [sV_Lin_eq_mul_mul (sAT _), mul_one, ih, ← mul_assoc, ← pow_succ']
  have hn : IsNilpotent T := ⟨I'.card + 1, by
    refine LinearMap.ext fun u => ?_
    have := hp (I'.card + 1) u
    rw [sA_pow_zero hBs, zero_mul] at this
    have e := congrArg (cV I I') this
    rw [unipotentCoords_coordMatrix] at e
    exact e⟩
  have e : (fun u : RelativeUnipotentIndex N I I' → ℂ => cV I I' ((a * unipotentOfCoordinates I I' u).val - 1)) = fun u => cV I I' B + (1 + T) u := by
    funext u
    have : (a * unipotentOfCoordinates I I' u).val - 1 = B + sV I I' u + B * sV I I' u := by
      rw [Units.val_mul, unipotentOfCoordinates_val, hB]; noncomm_ring
    rw [this]
    funext p
    have c1 : cV I I' (sV I I' u) p = u p := congrFun (unipotentCoords_coordMatrix u) p
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, hT, Lin_apply, mul_one]
    rw [← c1]
    simp only [cV, Matrix.add_apply, add_assoc]
  rw [e]
  exact mp_lin _ (det_one_add hn) _
theorem haar_of {W G : Type} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (h : W ≃ₜ G) (μ : Measure W) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (hl : ∀ a : G, MeasurePreserving (fun u => h.symm (a * h u)) μ μ) :
    (μ.map h).IsHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map μ h
    toIsMulLeftInvariant := ⟨fun a => by
      rw [Measure.map_map (measurable_const_mul a) h.measurable]
      have e : (fun x => a * x) ∘ h = h ∘ fun u => h.symm (a * h u) := by
        funext u; simp
      rw [e, ← Measure.map_map h.measurable (hl a).measurable, (hl a).map_eq]⟩
    toIsOpenPosMeasure := h.continuous.isOpenPosMeasure_map h.surjective }
section ms
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
instance (priority := high) measurableSpace_relativeUnipotent : MeasurableSpace (RelativeUnipotentSubgroup (N := N) R I I') := borel _
instance borelSpace_relativeUnipotent : BorelSpace (RelativeUnipotentSubgroup (N := N) R I I') := ⟨rfl⟩
end ms
def nuC (I I' : Finset ℕ) : Measure (RelativeUnipotentSubgroup (N := N) ℂ I I') := volume.map (hV I I')
instance nuC_haar : (nuC (N := N) I I').IsHaarMeasure := by
  refine haar_of (hV I I') volume fun a => ?_
  exact mp_left a.2
theorem int_nuC (f : RelativeUnipotentSubgroup (N := N) ℂ I I' → ℂ) : ∫ n, f n ∂(nuC I I') = ∫ u, f (hV I I' u) :=
  (hV I I').measurableEmbedding.integral_map f
theorem matrixExtension_val (φ : GL (Fin N) ℂ → ℂ) (y : GL (Fin N) ℂ) : fM φ y.val = φ y := by
  have h : y.val.det ≠ 0 := (Matrix.isUnits_det_units y).ne_zero
  rw [fM, dif_pos h]
  congr 1
  exact Units.ext rfl
theorem ctl_eq_integral₂ (φ : GL (Fin N) ℂ → ℂ) (m : GL (Fin N) ℂ) : complexRelativeConstantTerm I I' φ m = ∫ n, φ (m * n.1) ∂(nuC (N := N) I I') := by
  rw [int_nuC, complexRelativeConstantTerm]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show fM φ (m.val * nV I I' u) = φ (m * unipotentOfCoordinates I I' u)
  rw [← matrixExtension_val φ (m * unipotentOfCoordinates I I' u)]
  rfl
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
section fin
variable (E)
abbrev FiniteAdelicRelativeUnipotent (N : ℕ) (I I' : Finset ℕ) := RelativeUnipotentSubgroup (N := N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) I I'
instance : LocallyCompactSpace (FiniteAdelicRelativeUnipotent E N I I') := (hV I I').symm.isClosedEmbedding.locallyCompactSpace
instance : SecondCountableTopology (FiniteAdelicRelativeUnipotent E N I I') := (hV I I').symm.secondCountableTopology
instance : LocallyCompactSpace (RelativeUnipotentSubgroup (N := N) ℂ I I') := (hV I I').symm.isClosedEmbedding.locallyCompactSpace
instance : SecondCountableTopology (RelativeUnipotentSubgroup (N := N) ℂ I I') := (hV I I').symm.secondCountableTopology
def nuF (N : ℕ) (I I' : Finset ℕ) : Measure (FiniteAdelicRelativeUnipotent E N I I') := Measure.haar
instance : (nuF E N I I').IsHaarMeasure := by unfold nuF; infer_instance
end fin
example : T2Space (FiniteAdelicRelativeUnipotent E N I I') := inferInstance
abbrev XX (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ) := (AutomorphicRepresentationsGL.CP E → RelativeUnipotentSubgroup (N := N) ℂ I I') × FiniteAdelicRelativeUnipotent E N I I'
variable (E) in
def NAs (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) where
  carrier := {x | HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x}
  mul_mem' {x y} hx hy := by
    have q {R : Type} [CommRing R] {a b : GL (Fin N) R} (ha : isBlockUnipotentFor I a.val) (hb : isBlockUnipotentFor I b.val) : isBlockUnipotentFor I (a * b).val := by
      have m : ∀ {c : GL (Fin N) R}, isBlockUnipotentFor I c.val → c ∈ RelativeUnipotentSubgroup R ∅ I := fun hc => sA_iff.2 ⟨hc, fun a b e => absurd (by simp [bk]) e⟩
      exact (sA_iff.1 (mul_mem (m ha) (m hb))).1
    exact ⟨fun w => q (hx.1 w) (hy.1 w), fun w => q (hx.2.1 w) (hy.2.1 w), q hx.2.2 hy.2.2⟩
  one_mem' := by
    have q {R : Type} [CommRing R] : isBlockUnipotentFor I (1 : GL (Fin N) R).val := (sA_iff.1 (one_mem (RelativeUnipotentSubgroup R ∅ I))).1
    exact ⟨fun w => q, fun w => q, q⟩
  inv_mem' {x} hx := by
    have q {R : Type} [CommRing R] {a : GL (Fin N) R} (ha : isBlockUnipotentFor I a.val) : isBlockUnipotentFor I (a⁻¹).val := by
      have m : ∀ {c : GL (Fin N) R}, isBlockUnipotentFor I c.val → c ∈ RelativeUnipotentSubgroup R ∅ I := fun hc => sA_iff.2 ⟨hc, fun a b e => absurd (by simp [bk]) e⟩
      exact (sA_iff.1 (inv_mem (m ha))).1
    exact ⟨fun w => q (hx.1 w), fun w => q (hx.2.1 w), q hx.2.2⟩
theorem mem_adelicUnipotentRadical_iff₂ {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E I ↔ HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x := by
  have : AdelicUnipotentRadical₂ E (N := N) I = NAs E I := Subgroup.closure_eq (NAs E I)
  rw [this]; rfl
theorem mem_adelicRelativeUnipotent {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I ↔
    (∀ w, x.1.1 w ∈ RelativeUnipotentSubgroup ℝ I I') ∧ (∀ w, x.1.2 w ∈ RelativeUnipotentSubgroup ℂ I I') ∧ x.2 ∈ RelativeUnipotentSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E) I I' := by
  rw [Subgroup.mem_inf, mem_adelicUnipotentRadical_iff₂, FundamentalDomainFolding.mem_adelicLevi]
  constructor
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩
    exact ⟨fun w => sA_iff.2 ⟨a w, d w⟩, fun w => sA_iff.2 ⟨b w, e w⟩, sA_iff.2 ⟨c, f⟩⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨fun w => (sA_iff.1 (a w)).1, fun w => (sA_iff.1 (b w)).1, (sA_iff.1 c).1⟩,
      fun w => (sA_iff.1 (a w)).2, fun w => (sA_iff.1 (b w)).2, (sA_iff.1 c).2⟩
section cm
variable [IsCMField E]
instance rpE : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w.1) w.2⟩
def LocalUnipotentMulEquiv : XX E N I I' ≃* AdelicRelativeUnipotent E N I I' where
  toFun a := ⟨((fun _ => 1, fun w => (a.1 w).1), a.2.1), mem_adelicRelativeUnipotent.2 ⟨fun w => one_mem _, fun w => (a.1 w).2, a.2.2⟩⟩
  invFun x := (fun w => ⟨x.1.1.2 w, (mem_adelicRelativeUnipotent.1 x.2).2.1 w⟩, ⟨x.1.2, (mem_adelicRelativeUnipotent.1 x.2).2.2⟩)
  left_inv a := rfl
  right_inv x := Subtype.ext (Prod.ext (Prod.ext (funext fun w => isEmptyElim w) rfl) rfl)
  map_mul' a b := Subtype.ext (Prod.ext (Prod.ext (funext fun w => isEmptyElim w) rfl) rfl)
def LocalUnipotentContinuousMulEquiv : XX E N I I' ≃ₜ* AdelicRelativeUnipotent E N I I' where
  toMulEquiv := LocalUnipotentMulEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk (((continuous_const).prodMk (continuous_pi fun w => ?_)).prodMk ?_) _
    · exact continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  continuous_invFun := by
    refine (continuous_pi fun w => Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
    · exact (continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    · exact continuous_snd.comp continuous_subtype_val
instance : (Measure.pi fun _ : AutomorphicRepresentationsGL.CP E => nuC (N := N) I I').IsHaarMeasure := {}
def PP (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (I I' : Finset ℕ) : Measure (XX E N I I') :=
  (Measure.pi fun _ : AutomorphicRepresentationsGL.CP E => nuC (N := N) I I').prod (nuF E N I I')
instance : (PP E N I I').IsHaarMeasure := by
  unfold PP
  exact Measure.prod.instIsHaarMeasure _ _
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem nu_eq (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ∃ c : NNReal, ν.map (LocalUnipotentContinuousMulEquiv.symm) = c • PP E N I I' := by
  have : (ν.map (LocalUnipotentContinuousMulEquiv (E := E) (N := N) (I := I) (I' := I')).symm).IsHaarMeasure := inferInstance
  exact ⟨_, isMulLeftInvariant_eq_smul _ _⟩
theorem cTh_prod (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ∃ c : ℂ, ∀ (t : ProductTestFunction₄ E N) (m : AdelicGeneralLinear E N),
    cTh I I' ν t.fn m = c * ((∏ w, complexRelativeConstantTerm I I' (t.fi w) (m.1.2 w)) * ∫ n, t.ff (m.2 * n.1) ∂(nuF E N I I')) := by
  obtain ⟨c, hc⟩ := nu_eq ν
  refine ⟨(c : ℝ), fun t m => ?_⟩
  have h1 : cTh I I' ν t.fn m = ∫ x, t.fn (m * (LocalUnipotentContinuousMulEquiv x).1) ∂(ν.map (LocalUnipotentContinuousMulEquiv (E := E) (N := N) (I := I) (I' := I')).symm) := by
    have := (LocalUnipotentContinuousMulEquiv (E := E) (N := N) (I := I) (I' := I')).symm.toHomeomorph.measurableEmbedding.integral_map (μ := ν)
      (fun x => t.fn (m * (LocalUnipotentContinuousMulEquiv x).1))
    refine Eq.trans ?_ this.symm
    refine integral_congr_ae (.of_forall fun x => ?_)
    show t.fn (m * x.1) = t.fn (m * (LocalUnipotentMulEquiv (LocalUnipotentMulEquiv.symm x)).1)
    rw [LocalUnipotentMulEquiv.apply_symm_apply]
  rw [h1, hc, integral_smul_nnreal_measure]
  have h2 : (fun x : XX E N I I' => t.fn (m * (LocalUnipotentContinuousMulEquiv x).1)) = fun x => (∏ w, t.fi w (m.1.2 w * (x.1 w).1)) * t.ff (m.2 * x.2.1) := rfl
  rw [h2, PP, integral_prod_mul (fun a : AutomorphicRepresentationsGL.CP E → RelativeUnipotentSubgroup (N := N) ℂ I I' => ∏ w, t.fi w (m.1.2 w * (a w).1)) (fun n : FiniteAdelicRelativeUnipotent E N I I' => t.ff (m.2 * n.1)),
    integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun w (n : RelativeUnipotentSubgroup (N := N) ℂ I I') => t.fi w (m.1.2 w * n.1))]
  simp only [ctl_eq_integral₂]
  simp [NNReal.smul_def, Complex.real_smul]
end cm
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
theorem map_eq_of_bdd {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (c : H ≃ₜ* H) (A S : Set H) (hA : A ∈ 𝓝 1) (hAc : IsCompact A) (hS : IsCompact S)
    (h1 : ∀ k : ℕ, ∀ a ∈ A, (⇑c)^[k] a ∈ S) (h2 : ∀ k : ℕ, ∀ a ∈ A, (⇑c.symm)^[k] a ∈ S) : μ.map c = μ := by
  have hmeas : Measurable c := c.continuous.measurable
  have : (μ.map c).IsHaarMeasure := inferInstance
  obtain ⟨m, hm⟩ : ∃ m : NNReal, μ.map c = m • μ := ⟨_, isMulLeftInvariant_eq_smul _ _⟩
  have e1 : ∀ B, MeasurableSet B → μ (c ⁻¹' B) = m * μ B := fun B hB => by
    rw [← Measure.map_apply hmeas hB, hm, Measure.smul_apply]; rfl
  have e2 : ∀ (k : ℕ) B, MeasurableSet B → μ ((⇑c)^[k] ⁻¹' B) = (m : ENNReal) ^ k * μ B := by
    intro k
    induction k with
    | zero => intro B _; simp
    | succ k ih =>
      intro B hB
      rw [Function.iterate_succ, Set.preimage_comp, e1 _ ((hmeas.iterate k) hB), ih B hB, pow_succ', mul_assoc]
  have hAm : MeasurableSet A := hAc.measurableSet
  have ha0 : 0 < μ A := measure_pos_of_mem_nhds μ hA
  have haT : μ A < ⊤ := hAc.measure_lt_top
  have hVT : μ S < ⊤ := hS.measure_lt_top
  have li : Function.LeftInverse c.symm c := fun x => by simp
  have ri : Function.RightInverse c.symm c := fun x => by simp
  have f1 : ∀ k : ℕ, (m : ENNReal) ^ k * μ A ≤ μ S := fun k => by
    rw [← e2 k A hAm]
    refine measure_mono fun x hx => ?_
    have := h2 k _ hx
    rwa [(li.iterate k) x] at this
  have f2 : ∀ k : ℕ, μ A ≤ (m : ENNReal) ^ k * μ S := fun k => by
    have hB : MeasurableSet ((⇑c.symm)^[k] ⁻¹' A) := (c.symm.continuous.measurable.iterate k) hAm
    have e : (⇑c)^[k] ⁻¹' ((⇑c.symm)^[k] ⁻¹' A) = A := by
      ext x
      simp only [Set.mem_preimage, (li.iterate k) x]
    calc μ A = μ ((⇑c)^[k] ⁻¹' ((⇑c.symm)^[k] ⁻¹' A)) := by rw [e]
      _ = (m : ENNReal) ^ k * μ ((⇑c.symm)^[k] ⁻¹' A) := e2 k _ hB
      _ ≤ _ := by
        gcongr
        refine fun x hx => ?_
        have := h1 k _ hx
        rwa [(ri.iterate k) x] at this
  have ha' : 0 < (μ A).toReal := ENNReal.toReal_pos ha0.ne' haT.ne
  have hV' : 0 < (μ S).toReal := by
    have := f1 0
    simp only [pow_zero, one_mul] at this
    exact ENNReal.toReal_pos (ha0.trans_le this).ne' hVT.ne
  have f1' : ∀ k : ℕ, (m : ℝ) ^ k * (μ A).toReal ≤ (μ S).toReal := fun k => by
    have := ENNReal.toReal_mono hVT.ne (f1 k)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using this
  have f2' : ∀ k : ℕ, (μ A).toReal ≤ (m : ℝ) ^ k * (μ S).toReal := fun k => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hVT.ne) (f2 k)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using this
  have m1 : (m : ℝ) = 1 := by
    rcases lt_trichotomy (m : ℝ) 1 with q | q | q
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos ha' hV') q
      have := f2' k
      rw [lt_div_iff₀ hV'] at hk
      linarith
    · exact q
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((μ S).toReal / (μ A).toReal) q
      have := f1' k
      rw [div_lt_iff₀ ha'] at hk
      linarith
  have : m = 1 := by exact_mod_cast m1
  rw [hm, this, one_smul]
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
section grp
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
theorem isClosed_relativeUnipotentSubgroup : IsClosed (RelativeUnipotentSubgroup (N := N) R I I' : Set (GL (Fin N) R)) := by
  have e : (RelativeUnipotentSubgroup (N := N) R I I' : Set (GL (Fin N) R)) =
      ⋂ (a : Fin N) (b : Fin N) (_ : ¬ (bk I a = bk I b ∧ bk I' a < bk I' b)), {x : GL (Fin N) R | (x.val - 1) a b = 0} := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun h a b q => by_contra fun h1 => q (h a b h1), fun h a b h1 => by_contra fun q => h1 (h a b q)⟩
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact ((Units.continuous_val.sub continuous_const)).matrix_elem a b
def cjE (hI : I ⊆ I') (g : GL (Fin N) R) (hg : isBlockDiagonalFor I' g.val) : RelativeUnipotentSubgroup (N := N) R I I' ≃* RelativeUnipotentSubgroup (N := N) R I I' where
  toFun n := ⟨g * n.1 * g⁻¹, conj_mem hI hg n.2⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by
    have := conj_mem hI (FundamentalDomainFolding.blockDiagonal_inv₂ hg) n.2
    rwa [inv_inv] at this⟩
  left_inv n := Subtype.ext (by simp [mul_assoc])
  right_inv n := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
def cjN (hI : I ⊆ I') (g : GL (Fin N) R) (hg : isBlockDiagonalFor I' g.val) : RelativeUnipotentSubgroup (N := N) R I I' ≃ₜ* RelativeUnipotentSubgroup (N := N) R I I' where
  toMulEquiv := cjE hI g hg
  continuous_toFun := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
theorem unipotentConj_iterate (hI : I ⊆ I') (g : GL (Fin N) R) (hg : isBlockDiagonalFor I' g.val) (k : ℕ) (n : RelativeUnipotentSubgroup (N := N) R I I') :
    ((⇑(cjN hI g hg))^[k] n).1 = g ^ k * n.1 * (g ^ k)⁻¹ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    show g * ((⇑(cjN hI g hg))^[k] n).1 * g⁻¹ = _
    rw [ih]; simp [mul_assoc]
theorem unipotentConj_iterate_alt (hI : I ⊆ I') (g : GL (Fin N) R) (hg : isBlockDiagonalFor I' g.val) (k : ℕ) (n : RelativeUnipotentSubgroup (N := N) R I I') :
    ((⇑(cjN hI g hg).symm)^[k] n).1 = g⁻¹ ^ k * n.1 * (g⁻¹ ^ k)⁻¹ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    show g⁻¹ * ((⇑(cjN hI g hg).symm)^[k] n).1 * g = _
    rw [ih]; simp [mul_assoc]
end grp
theorem integral_comp_unipotentConj (hI : I ⊆ I') {g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hg : isBlockDiagonalFor I' g.val) {Q : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))}
    (hQ : IsCompact Q) (h1 : ∀ k : ℕ, g ^ k ∈ Q) (h2 : ∀ k : ℕ, g⁻¹ ^ k ∈ Q) (f : FiniteAdelicRelativeUnipotent E N I I' → ℂ) :
    ∫ n, f (cjN hI g hg n) ∂(nuF E N I I') = ∫ n, f n ∂(nuF E N I I') := by
  obtain ⟨A, hAc, hA⟩ := exists_compact_mem_nhds (1 : FiniteAdelicRelativeUnipotent E N I I')
  set W : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (fun p : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) × GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.1 * p.2 * p.1⁻¹) ''
    (Q ×ˢ (Subtype.val '' A)) with hW
  have hWc : IsCompact W := (hQ.prod (hAc.image continuous_subtype_val)).image (by fun_prop)
  have emb : Topology.IsClosedEmbedding (Subtype.val : FiniteAdelicRelativeUnipotent E N I I' → GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    isClosed_relativeUnipotentSubgroup.isClosedEmbedding_subtypeVal
  have hS : IsCompact (Subtype.val ⁻¹' W : Set (FiniteAdelicRelativeUnipotent E N I I')) := emb.isCompact_preimage hWc
  have e := map_eq_of_bdd (nuF E N I I') (cjN hI g hg) A _ hA hAc hS
    (fun k a ha => ⟨(g ^ k, a.1), ⟨h1 k, a, ha, rfl⟩, (unipotentConj_iterate hI g hg k a).symm⟩)
    (fun k a ha => ⟨(g⁻¹ ^ k, a.1), ⟨h2 k, a, ha, rfl⟩, (unipotentConj_iterate_alt hI g hg k a).symm⟩)
  have := (cjN hI g hg).toHomeomorph.measurableEmbedding.integral_map (μ := nuF E N I I') f
  have e' : Measure.map (⇑(cjN hI g hg).toHomeomorph) (nuF E N I I') = nuF E N I I' := e
  rw [e'] at this
  exact this.symm
def finiteConstantTerm (I I' : Finset ℕ) (ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℂ :=
  ∫ n, ff (y * n.1) ∂(nuF E N I I')
theorem finiteConstantTerm_mul_mul_eq (hI : I ⊆ I') {ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {a g y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hg : isBlockDiagonalFor I' g.val)
    (hy : isBlockDiagonalFor I' y.val) {Q : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hQ : IsCompact Q) (h1 : ∀ k : ℕ, g ^ k ∈ Q) (h2 : ∀ k : ℕ, g⁻¹ ^ k ∈ Q)
    (h : ∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I z.val → ff (a * z * g) = ff z) : finiteConstantTerm I I' ff (a * y * g) = finiteConstantTerm I I' ff y := by
  rw [finiteConstantTerm, finiteConstantTerm, ← integral_comp_unipotentConj hI hg hQ h1 h2 (fun n => ff (y * n.1))]
  refine integral_congr_ae (.of_forall fun n => ?_)
  have hz : isBlockDiagonalFor I (y * (cjN hI g hg n).1).val := FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (cjN hI g hg n).2)
  show ff (a * y * g * n.1) = ff (y * (cjN hI g hg n).1)
  rw [← h _ hz]
  congr 1
  show a * y * g * n.1 = a * (y * (g * n.1 * g⁻¹)) * g
  simp [mul_assoc]
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {N : ℕ} {R : Type} [CommRing R] {I I' : Finset ℕ}

theorem cut_iff {j : ℕ} (hj : j ∈ I) (a : Fin N) : (a : ℕ) < j ↔ bk I a < (I.filter (· ≤ j)).card := by
  constructor
  · intro h
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    · have := hs (Finset.mem_filter.2 ⟨hj, le_rfl⟩)
      simp only [Finset.mem_filter] at this
      omega
  · intro h
    by_contra hc
    have h2 : I.filter (· ≤ j) ⊆ I.filter (· ≤ (a : ℕ)) := fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    exact absurd (Finset.card_le_card h2) (not_le.2 h)

theorem det_singleBlockCut (I : Finset ℕ) (p : ℕ) (x : Matrix (Fin N) (Fin N) R) :
    (singleBlockCut I p x).det = (x.toSquareBlock (bk I) p).det := by
  have h : ∀ i, ¬ (bk I i = p) → ∀ j, bk I j = p → singleBlockCut I p x i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    simp [singleBlockCut, hi, hij]
  rw [twoBlockTriangular_det _ (fun a => bk I a = p) h]
  have h1 : toSquareBlockProp (singleBlockCut I p x) (fun a => bk I a = p) = x.toSquareBlock (bk I) p := by
    ext a b
    simp [toSquareBlockProp, toSquareBlock, toBlock, singleBlockCut, a.2, b.2]
  have h2 : toSquareBlockProp (singleBlockCut I p x) (fun a => ¬ bk I a = p) = 1 := by
    ext a b
    simp [toSquareBlockProp, toBlock, singleBlockCut, a.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h1, h2, det_one, mul_one]

theorem upperLeftBlockProduct_holds : UpperLeftBlockDetProduct := by
  intro R _ N I g hg j hj
  have hT : (leadingBlockCut j g).BlockTriangular (bk I) := by
    intro a b hab
    have hne : bk I a ≠ bk I b := hab.ne'
    have hab' : a ≠ b := fun e => hne (e ▸ rfl)
    simp [leadingBlockCut, hg a b hne, hab']
  have hb : ∀ p, ((leadingBlockCut j g).toSquareBlock (bk I) p).det =
      if p < (I.filter (· ≤ j)).card then (g.toSquareBlock (bk I) p).det else 1 := by
    intro p
    split_ifs with hp
    · congr 1
      ext a b
      have ha := (cut_iff hj a.1).2 (by rw [a.2]; exact hp)
      have hb := (cut_iff hj b.1).2 (by rw [b.2]; exact hp)
      simp [toSquareBlock, toSquareBlockProp, toBlock, leadingBlockCut, ha, hb]
    · have : (leadingBlockCut j g).toSquareBlock (bk I) p = 1 := by
        ext a b
        have ha : ¬ (a.1 : ℕ) < j := fun h => hp (by have := (cut_iff hj a.1).1 h; rwa [a.2] at this)
        simp [toSquareBlock, toSquareBlockProp, toBlock, leadingBlockCut, ha, Matrix.one_apply, Subtype.ext_iff]
      rw [this, det_one]
  rw [hT.det, Finset.prod_congr rfl fun p _ => hb p, ← Finset.prod_filter,
    Finset.prod_congr rfl fun p _ => det_singleBlockCut I p g]
  refine Finset.prod_subset (fun p hp => ?_) fun p hpc hp => ?_
  · simp only [Finset.mem_filter] at hp
    exact Finset.mem_range.2 hp.2
  · have : IsEmpty {a // bk I a = p} := ⟨fun a => hp (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a.1, Finset.mem_univ _, a.2⟩, Finset.mem_range.1 hpc⟩)⟩
    exact det_isEmpty

theorem sq_mul {h g : Matrix (Fin N) (Fin N) R} (p : ℕ) (hh : isBlockDiagonalFor I' h) :
    h.toSquareBlock (bk I') p * g.toSquareBlock (bk I') p = (h * g).toSquareBlock (bk I') p := by
  ext a b
  have hs : ∑ c ∈ Finset.univ.filter (fun c : Fin N => bk I' c = p), h a.1 c * g c b.1 =
      ∑ c : {c // bk I' c = p}, h a.1 c.1 * g c.1 b.1 := Finset.sum_subtype _ (by simp) _
  change ∑ c : {c // bk I' c = p}, h a.1 c.1 * g c.1 b.1 = ∑ c, h a.1 c * g c b.1
  rw [← hs]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
  rw [hh a.1 c (fun e => hc (by simp [← e, a.2])), zero_mul]

def blockRectangleLabel (I I' : Finset ℕ) (p : RelativeUnipotentIndex N I I') : ℕ := Nat.pair (bk I' p.1.1) (bk I' p.1.2)

def eR (r1 r2 : ℕ) (h1 : r1 < r2) (h2 : ∀ a b : Fin N, bk I' a = r1 → bk I' b = r2 → bk I a = bk I b) :
    {p : RelativeUnipotentIndex N I I' // blockRectangleLabel I I' p = Nat.pair r1 r2} ≃ {a : Fin N // bk I' a = r1} × {a : Fin N // bk I' a = r2} where
  toFun x := (⟨x.1.1.1, (Nat.pair_eq_pair.1 x.2).1⟩, ⟨x.1.1.2, (Nat.pair_eq_pair.1 x.2).2⟩)
  invFun y := ⟨⟨(y.1.1, y.2.1), h2 _ _ y.1.2 y.2.2, by simp [y.1.2, y.2.2, h1]⟩, by simp [blockRectangleLabel, y.1.2, y.2.2]⟩
  left_inv x := rfl
  right_inv y := rfl

theorem blk_det (h g : Matrix (Fin N) (Fin N) R) (r1 r2 : ℕ) (h1 : r1 < r2)
    (h2 : ∀ a b : Fin N, bk I' a = r1 → bk I' b = r2 → bk I a = bk I b) :
    ((TM I I' h g).toSquareBlock (blockRectangleLabel I I') (Nat.pair r1 r2)).det =
      (h.toSquareBlock (bk I') r1).det ^ nB N I' r2 * (g.toSquareBlock (bk I') r2).det ^ nB N I' r1 := by
  have hk : ((TM I I' h g).toSquareBlock (blockRectangleLabel I I') (Nat.pair r1 r2)).submatrix (eR r1 r2 h1 h2).symm (eR r1 r2 h1 h2).symm =
      (h.toSquareBlock (bk I') r1)ᵀ ⊗ₖ g.toSquareBlock (bk I') r2 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rfl
  rw [← det_submatrix_equiv_self (eR r1 r2 h1 h2).symm, hk, det_kronecker, det_transpose]
  congr 2 <;> exact Fintype.card_subtype _

theorem det_eq_prod_nestedBlockPairs (hI : I ⊆ I') (h g : Matrix (Fin N) (Fin N) R) (hh : isBlockDiagonalFor I' h) (hg : isBlockDiagonalFor I' g) :
    (TM I I' h g).det = ∏ r ∈ nestedBlockPairs N I I',
      ((h.toSquareBlock (bk I') r.1).det ^ nB N I' r.2 * (g.toSquareBlock (bk I') r.2).det ^ nB N I' r.1) := by
  have hT : (TM I I' h g).BlockTriangular (blockRectangleLabel I I') := by
    intro p q hpq
    have hne : blockRectangleLabel I I' p ≠ blockRectangleLabel I I' q := hpq.ne'
    by_cases e1 : bk I' q.1.1 = bk I' p.1.1
    · have e2 : bk I' p.1.2 ≠ bk I' q.1.2 := fun e2 => hne (by simp only [blockRectangleLabel]; rw [e1, e2])
      simp [TM, hg _ _ e2]
    · simp [TM, hh _ _ e1]
  have himg : (Finset.univ : Finset (RelativeUnipotentIndex N I I')).image (blockRectangleLabel I I') = (nestedBlockPairs N I I').image (fun r => Nat.pair r.1 r.2) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, nestedBlockPairs, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, p.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [hT.det, himg, Finset.prod_image fun a _ b _ e =>
    Prod.ext (Nat.pair_eq_pair.1 e).1 (Nat.pair_eq_pair.1 e).2]
  refine Finset.prod_congr rfl fun r hr => ?_
  simp only [nestedBlockPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨p, ⟨e0, e1⟩, rfl⟩ := hr
  exact blk_det h g _ _ e1 fun a b ea eb =>
    (RelativeConstantTerm.blockIndex_eq_of_subset₂ hI ea).trans (e0.trans (RelativeConstantTerm.blockIndex_eq_of_subset₂ hI eb).symm)

theorem unipotentConjDet_holds : UnipotentConjDet := by
  intro R _ N I I' hI g hg
  have hi := FundamentalDomainFolding.blockDiagonal_inv₂ hg
  have hu : ∀ p, (((g⁻¹ : GL (Fin N) R)).val.toSquareBlock (bk I') p).det * (g.val.toSquareBlock (bk I') p).det = 1 := by
    intro p
    rw [← det_mul, sq_mul p hi]
    have : (g⁻¹ : GL (Fin N) R).val * g.val = 1 := by simp
    rw [this]
    have : (1 : Matrix (Fin N) (Fin N) R).toSquareBlock (bk I') p = 1 := by
      ext a b
      simp [toSquareBlock, toSquareBlockProp, toBlock, Matrix.one_apply, Subtype.ext_iff]
    rw [this, det_one]
  rw [det_eq_prod_nestedBlockPairs hI _ _ hi hg]
  simp only [det_singleBlockCut]
  rw [Finset.prod_mul_distrib, mul_right_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro r _
  rw [← mul_pow, hu, one_pow]
end Ct
end C
end TwistedTraceFormula
end
end
