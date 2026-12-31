import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.CompactConjugation
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.ExteriorCommutator
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.Twist
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy
def ExistsLeviHermitianProjection : Prop := ∀ (N : ℕ) (I : Finset ℕ), IsThetaStableBreakSet N I → ∃ (Pr aP : Mx N →ₗ[ℝ] Mx N),
  (∀ V, Pr V = mM I V - aP V) ∧
  (∀ V, Vᴴ = V → IsHermitianBlockOrthogonal I (Pr V)) ∧
  (∀ V, Vᴴ = V → (aP V)ᴴ = aP V) ∧
  (∀ V (x : Mx N), inM I x → aP V * x = x * aP V) ∧
  (∀ V, inM I (aP V)) ∧
  (∀ V, GroupConjMatrix (AntidiagonalPermGL N) (aP V) = -aP V) ∧
  (∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → ∀ V, Vᴴ = V → GroupConjMatrix g (Pr V) = Pr (GroupConjMatrix g V))
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy
def dI {N : ℕ} (I : Finset ℕ) (a : Fin N) : ℝ := (if bk I a = 0 then 1 else 0) - (if bk I a = I.card then 1 else 0)
def TFun : Prop := ∀ (N : ℕ) (I : Finset ℕ), IsThetaStableBreakSet N I → I.Nonempty →
  0 < ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) ∧
  ∃ tt : GC N → ℝ, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt ∧
    (∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m') ∧
    (∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s))
      (ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ))) 0) ∧
    (∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → tt g = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ m : GC N, inM I m.val → memExpEntryBall R m → |tt m| ≤ C * R
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace BlockIndexLeviMembership
open UnitaryBaseChange Sy GelfandInvariantAction₂
variable {N : ℕ} (I : Finset ℕ)
def nb (N : ℕ) (I : Finset ℕ) (c : ℕ) : ℕ := (Finset.univ.filter (fun a : Fin N => bk I a = c)).card
theorem bk_le_card₃ (a : Fin N) : bk I a ≤ I.card := Finset.card_filter_le _ _
theorem nb_card_sub (hI : IsThetaStableBreakSet N I) {c : ℕ} (hc : c ≤ I.card) : nb N I (I.card - c) = nb N I c := by
  refine Finset.card_bij (fun a _ => Fin.rev a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [blockIndex_rev hI, ha]; omega
  · intro a _ b _ h; exact Fin.rev_injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨Fin.rev b, ?_, Fin.rev_rev b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [blockIndex_rev hI, hb]
def rb (V : Mx N) (c : ℕ) : ℝ := (bTr I V c).re
theorem bTr_add (A B : Mx N) (c : ℕ) : bTr I (A + B) c = bTr I A c + bTr I B c := by
  simp [bTr, Finset.sum_add_distrib]
theorem bTr_sub (A B : Mx N) (c : ℕ) : bTr I (A - B) c = bTr I A c - bTr I B c := by
  simp [bTr, Finset.sum_sub_distrib]
theorem bTr_smul (r : ℝ) (A : Mx N) (c : ℕ) : bTr I (r • A) c = r • bTr I A c := by
  simp [bTr, Finset.smul_sum]
theorem realBlockTrace_add (A B : Mx N) (c : ℕ) : rb I (A + B) c = rb I A c + rb I B c := by
  simp [rb, bTr_add]
theorem realBlockTrace_smul (r : ℝ) (A : Mx N) (c : ℕ) : rb I (r • A) c = r * rb I A c := by
  simp [rb, bTr_smul]
def al (V : Mx N) (c : ℕ) : ℝ := (rb I V c - rb I V (I.card - c)) / (2 * nb N I c)
theorem blockCoeff_add (A B : Mx N) (c : ℕ) : al I (A + B) c = al I A c + al I B c := by
  simp only [al, realBlockTrace_add]; ring
theorem blockCoeff_smul (r : ℝ) (A : Mx N) (c : ℕ) : al I (r • A) c = r * al I A c := by
  simp only [al, realBlockTrace_smul]; ring
def blockScalarPart (V : Mx N) : Mx N := diagonal fun a => ((al I V (bk I a) : ℝ) : ℂ)
def aL : Mx N →ₗ[ℝ] Mx N where
  toFun := blockScalarPart I
  map_add' A B := by
    ext a b
    simp only [blockScalarPart, diagonal_apply, Matrix.add_apply, blockCoeff_add]
    split_ifs <;> simp
  map_smul' r A := by
    ext a b
    simp only [blockScalarPart, diagonal_apply, Matrix.smul_apply, blockCoeff_smul, RingHom.id_apply]
    split_ifs <;> simp
def mL : Mx N →ₗ[ℝ] Mx N where
  toFun := mM I
  map_add' A B := by
    ext a b
    simp only [mM, of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r A := by
    ext a b
    simp only [mM, of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
theorem blockTrace_mM (V : Mx N) (c : ℕ) : bTr I (mM I V) c = bTr I V c := by
  simp [bTr, mM]
theorem blockTrace_aF (V : Mx N) (c : ℕ) : bTr I (blockScalarPart I V) c = (nb N I c : ℂ) * (al I V c : ℂ) := by
  have h : ∀ a ∈ Finset.univ.filter (fun a : Fin N => bk I a = c), blockScalarPart I V a a = (al I V c : ℂ) := fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [blockScalarPart, ha]
  rw [bTr, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]; rfl
theorem bTr_nb0 {c : ℕ} (h : nb N I c = 0) (V : Mx N) : bTr I V c = 0 := by
  rw [bTr, Finset.card_eq_zero.1 h]; simp
theorem nb_mul_al_eq_half_sub (hI : IsThetaStableBreakSet N I) (V : Mx N) {c : ℕ} (hc : c ≤ I.card) :
    (nb N I c : ℝ) * al I V c = (rb I V c - rb I V (I.card - c)) / 2 := by
  by_cases h : nb N I c = 0
  · have h' : nb N I (I.card - c) = 0 := by rw [nb_card_sub I hI hc, h]
    simp [rb, h, bTr_nb0 I h, bTr_nb0 I h']
  · have : (nb N I c : ℝ) ≠ 0 := by exact_mod_cast h
    rw [al]; field_simp
theorem ofReal_rb_eq_bTr_of_hermitian {V : Mx N} (h : Vᴴ = V) (c : ℕ) : ((rb I V c : ℝ) : ℂ) = bTr I V c := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [bTr, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun h a) a
  simpa [conjTranspose_apply] using this
theorem blockTrace_mM_sub_aF (hI : IsThetaStableBreakSet N I) {V : Mx N} (hV : Vᴴ = V) {c : ℕ} (hc : c ≤ I.card) :
    bTr I (mM I V - blockScalarPart I V) c = (((rb I V c + rb I V (I.card - c)) / 2 : ℝ) : ℂ) := by
  have e : (nb N I c : ℂ) * (al I V c : ℂ) = (((nb N I c : ℝ) * al I V c : ℝ) : ℂ) := by push_cast; rfl
  rw [bTr_sub, blockTrace_mM, blockTrace_aF, e, nb_mul_al_eq_half_sub I hI V hc, ← ofReal_rb_eq_bTr_of_hermitian I hV c]
  push_cast; ring
theorem al_card_sub_eq_neg (hI : IsThetaStableBreakSet N I) (V : Mx N) {c : ℕ} (hc : c ≤ I.card) : al I V (I.card - c) = -al I V c := by
  rw [al, al, nb_card_sub I hI hc, Nat.sub_sub_self hc]; ring
theorem conjTranspose_aF (V : Mx N) : (blockScalarPart I V)ᴴ = blockScalarPart I V := by
  ext a b
  by_cases h : a = b
  · subst h; simp [blockScalarPart]
  · have h' : b ≠ a := Ne.symm h
    simp [blockScalarPart, h, h']
theorem inM_aF (V : Mx N) : inM I (blockScalarPart I V) := fun a b h => by
  have : a ≠ b := fun e => h (e ▸ rfl)
  simp [blockScalarPart, this]
theorem inM_mM_apply (V : Mx N) : inM I (mM I V) := fun a b h => by simp [mM, h]
theorem groupConjMatrix_antidiagonalPermGL_aF (hI : IsThetaStableBreakSet N I) (V : Mx N) : GroupConjMatrix (AntidiagonalPermGL N) (blockScalarPart I V) = -blockScalarPart I V := by
  ext a b
  rw [Cg_J_ap]
  by_cases h : a = b
  · subst h; simp [blockScalarPart, blockIndex_rev hI, al_card_sub_eq_neg I hI V (bk_le_card₃ I a)]
  · have : Fin.rev a ≠ Fin.rev b := fun e => h (Fin.rev_injective e)
    simp [blockScalarPart, h, this]
theorem diagonal_block_mul_comm_of_inM (f : ℕ → ℂ) {x : Mx N} (hx : inM I x) :
    diagonal (fun a => f (bk I a)) * x = x * diagonal (fun a => f (bk I a)) := by
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases h : bk I a = bk I b
  · rw [h, mul_comm]
  · simp [hx a b h]
theorem aF_commute_of_inM (V : Mx N) {x : Mx N} (hx : inM I x) : blockScalarPart I V * x = x * blockScalarPart I V :=
  diagonal_block_mul_comm_of_inM I (fun c => ((al I V c : ℝ) : ℂ)) hx
theorem bTr_tr (Y : Mx N) (c : ℕ) :
    bTr I Y c = trace (diagonal (fun a => (fun k => if k = c then (1 : ℂ) else 0) (bk I a)) * Y) := by
  simp [bTr, trace, diagonal_mul, Finset.sum_filter]
theorem inv_mul_v (g : GC N) : (g⁻¹ : GC N).val * g.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel]; simp
theorem mul_inv_v (g : GC N) : g.val * (g⁻¹ : GC N).val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel]; simp
theorem bTr_Cg {g : GC N} (hm : inM I g.val) (V : Mx N) (c : ℕ) : bTr I (GroupConjMatrix g V) c = bTr I V c := by
  rw [bTr_tr, bTr_tr I V, GroupConjMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_block_mul_comm_of_inM I (fun k => if k = c then (1 : ℂ) else 0) hm, Matrix.trace_mul_comm]
  congr 1
  rw [Matrix.mul_assoc g.val, ← Matrix.mul_assoc, inv_mul_v, Matrix.one_mul]
theorem aF_Cg_eq_of_inM {g : GC N} (hm : inM I g.val) (V : Mx N) : blockScalarPart I (GroupConjMatrix g V) = blockScalarPart I V := by
  simp only [blockScalarPart, al, rb, bTr_Cg I hm]
theorem groupConjMatrix_aF_of_inM (g : GC N) (hm : inM I g.val) (V : Mx N) : GroupConjMatrix g (blockScalarPart I V) = blockScalarPart I V := by
  rw [GroupConjMatrix, ← aF_commute_of_inM I V hm, Matrix.mul_assoc, mul_inv_v, Matrix.mul_one]
theorem mM_mul_left_of_inM {A : Mx N} (hA : inM I A) (Y : Mx N) : mM I (A * Y) = A * mM I Y := by
  ext a b
  simp only [mM, of_apply, mul_apply]
  by_cases h : bk I a = bk I b
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h' : bk I c = bk I b
    · rw [if_pos h']
    · rw [if_neg h', hA a c (fun e => h' (e.symm.trans h))]; simp
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases h' : bk I c = bk I b
    · rw [if_pos h', hA a c (fun e => h (e.trans h')), zero_mul]
    · rw [if_neg h', mul_zero]
theorem mM_mul_right_of_inM {B : Mx N} (hB : inM I B) (Y : Mx N) : mM I (Y * B) = mM I Y * B := by
  ext a b
  simp only [mM, of_apply, mul_apply]
  by_cases h : bk I a = bk I b
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h' : bk I a = bk I c
    · rw [if_pos h']
    · rw [if_neg h', hB c b (fun e => h' (h.trans e.symm))]; simp
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases h' : bk I a = bk I c
    · rw [if_pos h', hB c b (fun e => h (h'.trans e)), mul_zero]
    · rw [if_neg h', zero_mul]
theorem inM_conjTranspose {x : Mx N} (hx : inM I x) : inM I xᴴ := fun a b h => by
  rw [conjTranspose_apply, hx b a (Ne.symm h)]; simp
theorem mM_Cg_comm {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) (V : Mx N) : mM I (GroupConjMatrix g V) = GroupConjMatrix g (mM I V) := by
  have hi : inM I (g⁻¹ : GC N).val := by rw [inv_val_eq_conjTranspose_of_unitary hg]; exact inM_conjTranspose I hm
  rw [GroupConjMatrix, GroupConjMatrix, mM_mul_right_of_inM I hi, mM_mul_left_of_inM I hm]
end BlockIndexLeviMembership
open BlockIndexLeviMembership
theorem existsLeviHermitianProjection_holds : ExistsLeviHermitianProjection := by
  intro N I hI
  refine ⟨mL I - aL I, aL I, fun V => rfl, ?_, fun V _ => conjTranspose_aF I V, fun V x hx => aF_commute_of_inM I V hx,
    fun V => inM_aF I V, fun V => groupConjMatrix_antidiagonalPermGL_aF I hI V, ?_⟩
  · intro V hV
    show IsHermitianBlockOrthogonal I (mM I V - blockScalarPart I V)
    refine ⟨?_, ?_, ?_⟩
    · rw [conjTranspose_sub, conjTranspose_mM, hV, conjTranspose_aF]
    · intro a b h
      rw [Matrix.sub_apply, inM_mM_apply I V a b h, inM_aF I V a b h, sub_zero]
    · intro c hc
      rw [blockTrace_mM_sub_aF I hI hV hc, blockTrace_mM_sub_aF I hI hV (Nat.sub_le _ _), Nat.sub_sub_self hc, add_comm]
  · intro g hg hm V hV
    show GroupConjMatrix g (mM I V - blockScalarPart I V) = mM I (GroupConjMatrix g V) - blockScalarPart I (GroupConjMatrix g V)
    rw [aF_Cg_eq_of_inM I hm, mM_Cg_comm I hg hm]
    have : GroupConjMatrix g (mM I V - blockScalarPart I V) = GroupConjMatrix g (mM I V) - GroupConjMatrix g (blockScalarPart I V) := by
      simp only [GroupConjMatrix, Matrix.mul_sub, Matrix.sub_mul]
    rw [this, groupConjMatrix_aF_of_inM I g hm]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ContDiff ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace LeviHermitianProjection
open UnitaryBaseChange Sy
variable {N : ℕ}
structure IsHermitianIdempotent (P : Mx N) : Prop where
  idem : P * P = P
  herm : Pᴴ = P
def S (P y : Mx N) : Mx N := P * y * yᴴ * P + (1 - P)
def T (P y : Mx N) : Mx N := P * y + (1 - P)
def lg (P : Mx N) (y : GC N) : ℝ := Real.log (det (S P y.val)).re
variable {P : Mx N}
theorem IsHermitianIdempotent.mul_one_sub_eq_zero (h : IsHermitianIdempotent P) : P * (1 - P) = 0 := by rw [mul_sub, h.idem, mul_one, sub_self]
theorem IsHermitianIdempotent.one_sub_mul_self_eq_zero (h : IsHermitianIdempotent P) : (1 - P) * P = 0 := by rw [sub_mul, h.idem, one_mul, sub_self]
theorem IsHermitianIdempotent.one_sub_mul_one_sub (h : IsHermitianIdempotent P) : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, h.mul_one_sub_eq_zero, one_mul, sub_zero]
theorem IsHermitianIdempotent.conjTranspose_one_sub (h : IsHermitianIdempotent P) : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, h.herm]
theorem IsHermitianIdempotent.S_eq (h : IsHermitianIdempotent P) (y : Mx N) : S P y = (P * y) * (P * y)ᴴ + (1 - P) * (1 - P)ᴴ := by
  rw [h.conjTranspose_one_sub, h.one_sub_mul_one_sub, conjTranspose_mul, h.herm, S]; simp only [mul_assoc]
theorem qf (A : Mx N) (x : Fin N → ℂ) : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
theorem posDef_S_of_isHermitianIdempotent (h : IsHermitianIdempotent P) (y : GC N) : (S P y.val).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, h.S_eq, conjTranspose_add, conjTranspose_mul, conjTranspose_mul (1 - P), conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  · rw [h.S_eq, add_mulVec, dotProduct_add, qf, qf]
    by_cases hw : (1 - P)ᴴ *ᵥ x = 0
    · have e : x = P *ᵥ x := by
        rw [h.conjTranspose_one_sub, sub_mulVec, one_mulVec, sub_eq_zero] at hw; exact hw
      have hu : (P * y.val)ᴴ *ᵥ x ≠ 0 := fun hu => hx (by
        rw [conjTranspose_mul, h.herm, ← mulVec_mulVec, ← e] at hu
        have := congrArg (fun v => (y⁻¹.val)ᴴ *ᵥ v) hu
        simp only [mulVec_mulVec, mulVec_zero, ← conjTranspose_mul] at this
        simpa using this)
      rw [hw]
      simpa using dotProduct_star_self_pos_iff.2 hu
    · exact add_pos_of_nonneg_of_pos (dotProduct_star_self_nonneg _) (dotProduct_star_self_pos_iff.2 hw)
theorem S_pos (h : IsHermitianIdempotent P) (y : GC N) : 0 < (det (S P y.val)).re := (Complex.lt_def.1 (posDef_S_of_isHermitianIdempotent h y).det_pos).1
theorem S_eq_one_of_unitary (h : IsHermitianIdempotent P) {y : Mx N} (hy : y * yᴴ = 1) : S P y = 1 := by
  rw [S, mul_assoc P, hy, mul_one, h.idem]; abel
theorem lg_eq_zero_of_unitary (h : IsHermitianIdempotent P) {y : GC N} (hy : y.val * y.valᴴ = 1) : lg P y = 0 := by
  rw [lg, S_eq_one_of_unitary h hy]; simp
section comm
variable {m m' : Mx N}
theorem T_mul (h : IsHermitianIdempotent P) (hm : P * m = m * P) : T P (m * m') = T P m * T P m' := by
  have a : P * m * (P * m') = P * (m * m') := by
    rw [hm]; calc m * P * (P * m') = m * (P * P) * m' := by simp only [mul_assoc]
      _ = P * (m * m') := by rw [h.idem, ← hm, mul_assoc]
  have b : P * m * (1 - P) = 0 := by rw [hm, mul_assoc, h.mul_one_sub_eq_zero, mul_zero]
  have c : (1 - P) * (P * m') = 0 := by rw [← mul_assoc, h.one_sub_mul_self_eq_zero, zero_mul]
  simp only [T, add_mul, mul_add, a, b, c, h.one_sub_mul_one_sub, add_zero, zero_add]
theorem S_T (h : IsHermitianIdempotent P) (hm : P * m = m * P) : S P m = T P m * (T P m)ᴴ := by
  have hH : mᴴ * P = P * mᴴ := by
    have := congrArg conjTranspose hm
    simpa [conjTranspose_mul, h.herm] using this
  have a : P * m * (mᴴ * P) = P * m * mᴴ * P := by simp only [mul_assoc]
  have b : P * m * (1 - P) = 0 := by rw [hm, mul_assoc, h.mul_one_sub_eq_zero, mul_zero]
  have c : (1 - P) * (mᴴ * P) = 0 := by rw [hH, ← mul_assoc, h.one_sub_mul_self_eq_zero, zero_mul]
  rw [T, conjTranspose_add, conjTranspose_mul, h.herm, h.conjTranspose_one_sub]
  simp only [S, add_mul, mul_add, a, b, c, h.one_sub_mul_one_sub, add_zero, zero_add]
def nq (P m : Mx N) : ℝ := Complex.normSq (det (T P m))
theorem det_S (h : IsHermitianIdempotent P) (hm : P * m = m * P) : det (S P m) = (nq P m : ℂ) := by
  rw [S_T h hm, det_mul, det_conjTranspose, nq, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
theorem nq_mul_of_commute (h : IsHermitianIdempotent P) (hm : P * m = m * P) : nq P (m * m') = nq P m * nq P m' := by
  rw [nq, T_mul h hm, det_mul, map_mul]; rfl
end comm
theorem lg_eq (h : IsHermitianIdempotent P) {m : GC N} (hm : P * m.val = m.val * P) : lg P m = Real.log (nq P m.val) := by
  rw [lg, det_S h hm, Complex.ofReal_re]
theorem nq_pos_of_commute (h : IsHermitianIdempotent P) {m : GC N} (hm : P * m.val = m.val * P) : 0 < nq P m.val := by
  have := S_pos h m; rwa [det_S h hm, Complex.ofReal_re] at this
theorem lg_mul_of_commute (h : IsHermitianIdempotent P) {m m' : GC N} (hm : P * m.val = m.val * P) (hm' : P * m'.val = m'.val * P) :
    lg P (m * m') = lg P m + lg P m' := by
  have e : P * (m * m').val = (m * m').val * P := by
    rw [Units.val_mul, ← mul_assoc, hm, mul_assoc, hm', mul_assoc]
  rw [lg_eq h e, lg_eq h hm, lg_eq h hm', Units.val_mul, nq_mul_of_commute h hm, Real.log_mul (nq_pos_of_commute h hm).ne' (nq_pos_of_commute h hm').ne']
theorem comm_inv {m : GC N} (hm : P * m.val = m.val * P) : P * (m⁻¹).val = (m⁻¹).val * P := by
  calc P * (m⁻¹).val = (m⁻¹).val * m.val * (P * (m⁻¹).val) := by simp
    _ = (m⁻¹).val * (P * m.val) * (m⁻¹).val := by rw [hm]; simp only [mul_assoc]
    _ = (m⁻¹).val * P := by simp [mul_assoc]
end LeviHermitianProjection
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ContDiff ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace LeviHermitianProjection
open UnitaryBaseChange Sy
variable {N : ℕ} {P : Mx N}
def conjTransposeRealLinear : Mx N →ₗ[ℝ] Mx N where
  toFun := conjTranspose
  map_add' := conjTranspose_add
  map_smul' c A := by ext a b; simp [conjTranspose_apply]
theorem contDiff_matrix_conjTranspose : ContDiff ℝ ∞ fun M : Mx N => Mᴴ := (conjTransposeRealLinear (N := N)).toContinuousLinearMap.contDiff
theorem contDiff_S (P : Mx N) : ContDiff ℝ ∞ fun M : Mx N => S P M :=
  (((contDiff_const.mul contDiff_id).mul contDiff_matrix_conjTranspose).mul contDiff_const).add contDiff_const
theorem contDiff_matrix_entry (a b : Fin N) : ContDiff ℝ ∞ fun M : Mx N => M a b :=
  (entryLinearMap ℝ ℂ a b : Mx N →ₗ[ℝ] ℂ).toContinuousLinearMap.contDiff
theorem contDiff_re_det_S (P : Mx N) : ContDiff ℝ ∞ fun M : Mx N => (det (S P M)).re :=
  Complex.reCLM.contDiff.comp (AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun a b => (contDiff_matrix_entry a b).comp (contDiff_S P))
theorem smooth_lg_of_isHermitianIdempotent (h : IsHermitianIdempotent P) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (lg P) := by
  have a : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => (det (S P ((SymmetricComplexGL N).toLG.r y))).re := (smooth_r₂ (L := (SymmetricComplexGL N).toLG)).comp (contDiff_re_det_S P)
  exact a.comp_at (f := Real.log) fun x => by
    filter_upwards [isOpen_ne.mem_nhds (S_pos h x).ne'] with v hv using Real.contDiffAt_log.2 hv
theorem tr_re (h : IsHermitianIdempotent P) (Z : Mx N) : (trace (P * Z * P + P * Zᴴ * P)).re = 2 * (trace (P * Z)).re := by
  have a : trace (P * Z * P) = trace (P * Z) := by rw [trace_mul_comm, ← mul_assoc, h.idem]
  have b : trace (P * Zᴴ * P) = star (trace (P * Z)) := by
    rw [trace_mul_comm, ← mul_assoc, h.idem, ← trace_conjTranspose, conjTranspose_mul, h.herm, trace_mul_comm]
  rw [trace_add, a, b, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
theorem hasDerivAt_lg_exp (h : IsHermitianIdempotent P) (Z : Mx N) {γ : ℝ → GC N} (hγ : ∀ s, (γ s).val = NormedSpace.exp (s • Z)) :
    HasDerivAt (fun s => lg P (γ s)) (2 * (trace (P * Z)).re) 0 := by
  have e0 : (γ 0).val = 1 := by rw [hγ, zero_smul, NormedSpace.exp_zero]
  have m : UnitaryWhittaker.O.HasMatrixDerivAt (fun s => (γ s).val) Z 0 := by
    simp only [hγ]; exact UnitaryWhittaker.O.HasMatrixDerivAt.exp Z
  have mH : UnitaryWhittaker.O.HasMatrixDerivAt (fun s => (γ s).valᴴ) Zᴴ 0 := fun i k => by
    simpa [conjTranspose_apply] using (m k i).star
  have mS : UnitaryWhittaker.O.HasMatrixDerivAt (fun s => S P (γ s).val) (P * Z * P + P * Zᴴ * P) 0 := by
    have := ((((UnitaryWhittaker.O.HasMatrixDerivAt.const P 0).mul m).mul mH).mul (UnitaryWhittaker.O.HasMatrixDerivAt.const P 0)).add (UnitaryWhittaker.O.HasMatrixDerivAt.const (1 - P) 0)
    simpa [S, e0, mul_add, add_mul, mul_assoc] using this
  have s0 : S P (γ 0).val = 1 := S_eq_one_of_unitary h (by simp [e0])
  have d := mS.det
  rw [s0, adjugate_one, one_mul] at d
  have d2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  have d3 := HasDerivAt.log d2 (by simp [s0])
  simp only [Function.comp_def, s0, det_one, Complex.reCLM_apply, Complex.one_re, div_one, tr_re h] at d3
  exact d3
theorem nq_le_factorial_mul_exp_sq (hent : ∀ (X : Mx N) (r : ℝ), 1 ≤ r → (∀ a b, ‖X a b‖ ≤ r) → ∀ a b, ‖T P X a b‖ ≤ r) {X : Mx N} {R : ℝ}
    (hR : 0 ≤ R) (hX : ∀ a b, ‖X a b‖ ≤ Real.exp R) : nq P X ≤ (N.factorial * Real.exp (N * R)) ^ 2 := by
  have a : ‖det (T P X)‖ ≤ (Fintype.card (Fin N)).factorial • Real.exp R ^ Fintype.card (Fin N) :=
    det_le (abv := NormedField.toAbsoluteValue ℂ) (hent X _ (Real.one_le_exp hR) hX)
  simp only [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at a
  rw [nq, Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) a 2
theorem abs_lg_le_of_entries_le_exp (h : IsHermitianIdempotent P) (hent : ∀ (X : Mx N) (r : ℝ), 1 ≤ r → (∀ a b, ‖X a b‖ ≤ r) → ∀ a b, ‖T P X a b‖ ≤ r)
    {m : GC N} (hm : P * m.val = m.val * P) {R : ℝ} (hR : 1 ≤ R) (h1 : ∀ a b, ‖m.val a b‖ ≤ Real.exp R)
    (h2 : ∀ a b, ‖(m⁻¹).val a b‖ ≤ Real.exp R) : |lg P m| ≤ (2 * Real.log N.factorial + 2 * N) * R := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have lf : 0 ≤ Real.log N.factorial := Real.log_natCast_nonneg _
  have up : ∀ {u : GC N}, P * u.val = u.val * P → (∀ a b, ‖u.val a b‖ ≤ Real.exp R) →
      lg P u ≤ (2 * Real.log N.factorial + 2 * N) * R := fun {u} hu hb => by
    have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have := Real.log_le_log (nq_pos_of_commute h hu) (nq_le_factorial_mul_exp_sq hent hR0 hb)
    rw [lg_eq h hu]
    refine this.trans ?_
    rw [Real.log_pow, Real.log_mul f0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log N.factorial ≤ Real.log N.factorial * R := le_mul_of_one_le_right lf hR
    push_cast; nlinarith
  have z : lg P m + lg P m⁻¹ = 0 := by
    rw [← lg_mul_of_commute h hm (comm_inv hm), mul_inv_cancel]; exact lg_eq_zero_of_unitary h (by simp)
  rw [abs_le]
  have := up (comm_inv hm) h2
  exact ⟨by linarith, up hm h1⟩
end LeviHermitianProjection
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ContDiff ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy
namespace LeviHermitianProjection
variable {N : ℕ}
def BlockProjection₄ (N : ℕ) (I : Finset ℕ) (c : ℕ) : Mx N := diagonal fun a => if bk I a = c then 1 else 0
theorem Pr_Ec (I : Finset ℕ) (c : ℕ) : IsHermitianIdempotent (BlockProjection₄ N I c) := by
  constructor
  · ext a b; by_cases h : a = b <;> by_cases h' : bk I a = c <;> simp [BlockProjection₄, h]
  · ext a b; by_cases h : a = b
    · subst h; by_cases h' : bk I a = c <;> simp [BlockProjection₄, conjTranspose_apply, h']
    · simp [BlockProjection₄, conjTranspose_apply, h, Ne.symm h]
theorem Ec_commute_of_inM {I : Finset ℕ} (c : ℕ) {m : Mx N} (hm : inM I m) : BlockProjection₄ N I c * m = m * BlockProjection₄ N I c := by
  ext a b
  rw [BlockProjection₄, diagonal_mul, mul_diagonal]
  by_cases h : bk I a = bk I b
  · simp [h, mul_comm]
  · simp [hm a b h]
theorem norm_T_Ec_apply_le (I : Finset ℕ) (c : ℕ) (X : Mx N) (r : ℝ) (hr : 1 ≤ r) (hX : ∀ a b, ‖X a b‖ ≤ r) (a b : Fin N) :
    ‖T (BlockProjection₄ N I c) X a b‖ ≤ r := by
  rw [T, Matrix.add_apply, Matrix.sub_apply, BlockProjection₄, diagonal_mul]
  by_cases e : a = b
  · subst e
    by_cases h : bk I a = c
    · simpa [h] using hX a a
    · simpa [h] using hr
  · by_cases h : bk I a = c
    · simpa [h, one_apply_ne e, diagonal_apply_ne _ e] using hX a b
    · simpa [h, one_apply_ne e, diagonal_apply_ne _ e] using zero_le_one.trans hr
theorem xi_eq (I : Finset ℕ) : xiM (dI I : Fin N → ℝ) = BlockProjection₄ N I 0 - BlockProjection₄ N I I.card := by
  ext a b
  by_cases e : a = b
  · subst e; by_cases h : bk I a = 0 <;> by_cases h' : bk I a = I.card <;> simp [xiM, BlockProjection₄, dI, h, h'] <;> split_ifs <;> simp
  · simp [xiM, BlockProjection₄, e]
theorem ip_xiM_eq_re_trace_sub (I : Finset ℕ) (Z : Mx N) : ip (xiM (dI I : Fin N → ℝ)) Z = (trace (BlockProjection₄ N I 0 * Z)).re - (trace (BlockProjection₄ N I I.card * Z)).re := by
  rw [ip, xiM_conjTranspose, xi_eq, sub_mul, trace_sub, Complex.sub_re]
theorem nu_pos {I : Finset ℕ} (hI : IsThetaStableBreakSet N I) (hn : I.Nonempty) : 0 < ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) := by
  obtain ⟨i, hi⟩ := hn
  have hN : 0 < N := (hI.1 i hi).1.trans (hI.1 i hi).2
  have b0 : bk I (⟨0, hN⟩ : Fin N) = 0 := by
    simp only [bk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; have := (hI.1 x hx).1; simp; omega
  have c0 : I.card ≠ 0 := Finset.card_ne_zero.2 ⟨i, hi⟩
  have e : ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) = ∑ a : Fin N, (dI I a) ^ 2 := by
    rw [ip, xiM_conjTranspose, xiM, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [e]
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
  have : dI I (⟨0, hN⟩ : Fin N) = 1 := by simp [dI, b0, c0.symm]
  rw [this]; norm_num
theorem mul_conjTranspose_eq_one_of_mem_K {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : g.val * g.valᴴ = 1 := by
  have : g.valᴴ * g.val = 1 := by
    refine Subgroup.closure_induction (p := fun x _ => x.valᴴ * x.val = 1) (fun x hx => hx) (by simp) ?_ ?_ hg
    · intro x y _ _ hx hy
      rw [Units.val_mul, conjTranspose_mul, mul_assoc, ← mul_assoc _ x.val, hx, one_mul, hy]
    · intro x _ hx
      have e : x.val * x.valᴴ = 1 := mul_eq_one_comm.1 hx
      have f : x.valᴴ = (x⁻¹).val := by
        calc x.valᴴ = (x⁻¹).val * x.val * x.valᴴ := by simp
          _ = (x⁻¹).val := by rw [mul_assoc, e, mul_one]
      rw [← f, conjTranspose_conjTranspose, e]
  exact mul_eq_one_comm.1 this
end LeviHermitianProjection
open LeviHermitianProjection
theorem tFun : TFun := fun N I hI hn => by
  have hν := nu_pos hI hn
  set ν := ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) with hνd
  have p0 := Pr_Ec (N := N) I 0
  have pl := Pr_Ec (N := N) I I.card
  refine ⟨hν, fun y => (lg (BlockProjection₄ N I 0) y - lg (BlockProjection₄ N I I.card) y) / (2 * ν), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((smooth_lg_of_isHermitianIdempotent p0).sub (smooth_lg_of_isHermitianIdempotent pl)).comp (f := fun x : ℝ => x / (2 * ν)) (contDiff_id.div_const _)
  · intro m m' hm hm'
    show (_ - _) / _ = (_ - _) / _ + (_ - _) / _
    rw [lg_mul_of_commute p0 (Ec_commute_of_inM _ hm) (Ec_commute_of_inM _ hm'), lg_mul_of_commute pl (Ec_commute_of_inM _ hm) (Ec_commute_of_inM _ hm')]
    ring
  · intro Z hZ
    have d := ((hasDerivAt_lg_exp p0 Z.1 (γ := (SymmetricComplexGL N).ex Z) (fun s => (SymmetricComplexGL N).r_ex Z s)).sub (hasDerivAt_lg_exp pl Z.1 (γ := (SymmetricComplexGL N).ex Z) (fun s => (SymmetricComplexGL N).r_ex Z s))).div_const (2 * ν)
    rw [ip_xiM_eq_re_trace_sub]
    have e : ((trace (BlockProjection₄ N I 0 * Z.1)).re - (trace (BlockProjection₄ N I I.card * Z.1)).re) / ν =
        (2 * (trace (BlockProjection₄ N I 0 * Z.1)).re - 2 * (trace (BlockProjection₄ N I I.card * Z.1)).re) / (2 * ν) := by
      rw [← mul_sub, mul_div_mul_left _ _ two_ne_zero]
    rw [e]; exact d
  · intro g hg hm
    show (_ - _) / _ = _
    rw [lg_eq_zero_of_unitary p0 (mul_conjTranspose_eq_one_of_mem_K hg), lg_eq_zero_of_unitary pl (mul_conjTranspose_eq_one_of_mem_K hg)]; simp
  · refine ⟨(2 * Real.log N.factorial + 2 * N) / ν, div_nonneg (by have := Real.log_natCast_nonneg N.factorial; positivity) hν.le, fun R hR m hm hb => ?_⟩
    have h1 : ∀ a b, ‖m.val a b‖ ≤ Real.exp R := fun a b => (hb a b).1
    have h2 : ∀ a b, ‖(m⁻¹).val a b‖ ≤ Real.exp R := fun a b => (hb a b).2
    have a0 := abs_lg_le_of_entries_le_exp p0 (fun X r => norm_T_Ec_apply_le I 0 X r) (Ec_commute_of_inM _ hm) hR h1 h2
    have al := abs_lg_le_of_entries_le_exp pl (fun X r => norm_T_Ec_apply_le I I.card X r) (Ec_commute_of_inM _ hm) hR h1 h2
    show |(_ - _) / _| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ν), div_le_iff₀ (by positivity)]
    have := abs_sub (lg (BlockProjection₄ N I 0) m) (lg (BlockProjection₄ N I I.card) m)
    calc _ ≤ _ := this
      _ ≤ _ := add_le_add a0 al
      _ = _ := by field_simp; ring
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
