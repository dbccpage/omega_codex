import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.UnipotentConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false

section Shift
variable {R : Type} [CommRing R] (k : ℕ)

def shiftE : Mat (k + k + 1) R := .of fun i l => if l.1 = i.1 + k + 1 then 1 else 0

theorem shiftE_apply (i l : Fin (k + k + 1 + 1)) : shiftE (R := R) k i l = if l.1 = i.1 + k + 1 then 1 else 0 := rfl

theorem shiftE_tri : shiftE (R := R) k ∈ tri (k + k + 1) R true := by
  intro i l h
  simp only [Out, if_true] at h
  rw [shiftE_apply, if_neg (by have := Fin.lt_def.1 h; omega)]

theorem shiftE_diag (i : Fin (k + k + 1 + 1)) : shiftE (R := R) k i i = 0 := by
  rw [shiftE_apply, if_neg (by omega)]

theorem shiftE_sq : shiftE (R := R) k * shiftE k = 0 := by
  ext i l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [shiftE_apply, shiftE_apply]
  split_ifs with a b
  · exfalso; have := l.2; omega
  all_goals simp

theorem shiftEt_tri : (shiftE (R := R) k).transpose ∈ tri (k + k + 1) R false := by
  intro i l h
  simp only [Out, Bool.false_eq_true, if_false] at h
  rw [Matrix.transpose_apply, shiftE_apply, if_neg (by have := Fin.lt_def.1 h; omega)]

end Shift

section FrameN
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R : Type} [CommRing R] (k : ℕ)

open scoped Classical in
def frameN (v : WildPrime D.K) : Mat (k + k + 1) R :=
  if v ∈ DistinguishedWildPrimes D then (if up v.1 then shiftE k else (shiftE k).transpose) else 0

theorem frameMat_eq (μ : R) (v : WildPrime D.K) : frameMat k μ v = 1 + μ • frameN k v := by
  unfold frameMat frameN
  split_ifs <;> simp [shiftE]

theorem frameN_tri (μ : R) (v : WildPrime D.K) : μ • frameN (R := R) k v ∈ tri (k + k + 1) R (up v.1) := by
  refine Submodule.smul_mem _ μ ?_
  unfold frameN
  split_ifs with h1 h2
  · rw [show up v.1 = true by simpa using h2]; exact shiftE_tri k
  · rw [show up v.1 = false by simpa using h2]; exact shiftEt_tri k
  · exact zero_mem _

theorem frameN_diag (μ : R) (v : WildPrime D.K) (i : Fin (k + k + 1 + 1)) : (μ • frameN (R := R) k v) i i = 0 := by
  unfold frameN
  split_ifs <;> simp [shiftE_diag, Matrix.transpose_apply]

theorem frameN_sq (μ : R) (v : WildPrime D.K) : (μ • frameN (R := R) k v) * (μ • frameN k v) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul]
  unfold frameN
  split_ifs
  · simp [shiftE_sq]
  · simp [← Matrix.transpose_mul, shiftE_sq]
  · simp

end FrameN

section Conj
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (K K' : El n R) (h : groupLaw₂ t K K' = 1)
include h

theorem groupMul_cancel_left (z : El n R) : groupLaw₂ t K (groupLaw₂ t K' z) = z := by
  rw [← groupMul_assoc, h, one_groupMul]

theorem conj_groupMul (x y : El n R) :
    groupLaw₂ t (groupLaw₂ t K' (groupLaw₂ t x y)) K = groupLaw₂ t (groupLaw₂ t (groupLaw₂ t K' x) K) (groupLaw₂ t (groupLaw₂ t K' y) K) := by
  simp only [groupMul_assoc, groupMul_cancel_left t K K' h]

end Conj

section Pt
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {R : Type} [CommRing R]

theorem frame_uconj (μ : R) (v : WildPrime D.K) (t : Fin (k + k + 1) → R) (g : El (k + k + 1) R)
    (hg : g.y ∈ tri (k + k + 1) R (up v.1)) :
    unipotentConj t (frameMat k μ v) g = ⟨(1 - μ • frameN k v) * g.y * (1 + μ • frameN k v), g.e⟩ := by
  rw [frameMat_eq]
  exact uconj_tri t (frameN_tri k μ v) (frameN_diag k μ v) (frameN_sq k μ v) (by omega) g hg

theorem frame_inv_left (μ : R) (v : WildPrime D.K) (t : Fin (k + k + 1) → R) :
    groupLaw₂ t (⟨uinv t (frameMat k μ v), 0⟩ : El (k + k + 1) R) ⟨frameMat k μ v, 0⟩ = 1 := by
  rw [frameMat_eq, uinv_one_add_eq_one_sub t (frameN_tri k μ v) (frameN_diag k μ v) (frameN_sq k μ v) (by omega)]
  exact gmul_one_sub_one_add_eq_one t (frameN_tri k μ v) (frameN_diag k μ v) (frameN_sq k μ v)

theorem frame_inv_right (μ : R) (v : WildPrime D.K) (t : Fin (k + k + 1) → R) :
    groupLaw₂ t (⟨frameMat k μ v, 0⟩ : El (k + k + 1) R) ⟨uinv t (frameMat k μ v), 0⟩ = 1 := by
  rw [frameMat_eq, uinv_one_add_eq_one_sub t (frameN_tri k μ v) (frameN_diag k μ v) (frameN_sq k μ v) (by omega)]
  exact gmul_one_add_one_sub_eq_one t (frameN_tri k μ v) (frameN_diag k μ v) (frameN_sq k μ v)

end Pt

section Sol
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {R : Type} [CommRing R]

theorem isCont_entry {T : Type} [TopologicalSpace T] {n : ℕ} {y : T → Mat n R}
    (h : ∀ i l, IsCont R fun g => (y g - 1) i l) (i l : Fin (n + 1)) : IsCont R fun g => y g i l := by
  have := (h i l).add (IsCont.const ((1 : Mat n R) i l))
  simpa only [Matrix.sub_apply, sub_add_cancel] using this

theorem isCont_conj {T : Type} [TopologicalSpace T] {n : ℕ} {y : T → Mat n R} (A B : Mat n R)
    (h : ∀ i l, IsCont R fun g => (y g - 1) i l) (i l : Fin (n + 1)) : IsCont R fun g => (A * y g * B - 1) i l := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  refine IsCont.sub (IsCont.sum _ fun m _ => IsCont.mul (IsCont.sum _ fun m' _ => IsCont.mul (IsCont.const _)
    (isCont_entry h m' m)) (IsCont.const _)) (IsCont.const _)

theorem isSol_frame {S : D.K.Lev} {P : Sol D.K (k + k + 1) R} (h : IsSol S P)
    (htri : ∀ v g, (P.c v g).y ∈ tri (k + k + 1) R (up v.1)) (μ : R) : IsSol S (frameSol (frameMat k μ) P) := by
  have inv := fun v => frame_inv_left (D := D) μ v P.t
  have inv' := fun v => frame_inv_right (D := D) μ v P.t
  refine ⟨⟨h.chr, fun v => ⟨?_, fun g g' => ?_, fun a => ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩,
    h.rep, h.unr, h.chart, h.η_zero, fun v g => ?_⟩
  · show unipotentConj P.t (frameMat k μ v) (P.c v 1) = 1
    rw [(h.comp v).one, unipotentConj, groupMul_one, inv v]
  · show unipotentConj P.t (frameMat k μ v) (P.c v (g * g')) =
      groupLaw₂ P.t (unipotentConj P.t (frameMat k μ v) (P.c v g)) (unipotentConj P.t (frameMat k μ v) (P.c v g'))
    rw [(h.comp v).mul]
    exact conj_groupMul P.t _ _ (inv' v) _ _
  · show IsCont R fun g => ElementCoordinate.val (unipotentConj P.t (frameMat k μ v) (P.c v g)) a
    simp only [frame_uconj μ v P.t _ (htri v _)]
    rcases a with ⟨i, l⟩ | j
    · exact isCont_conj _ _ (fun i l => (h.comp v).cont (.y i l)) i l
    · exact (h.comp v).cont (.e j)
  · show (toMat P.t (unipotentConj P.t (frameMat k μ v) (P.c v g)).y).det = 1
    have e1 := congrArg El.y (inv v)
    simp only [groupMul_y_eq_algebraMul, El.one_y] at e1
    simp only [unipotentConj, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul]
    have : (toMat P.t (uinv P.t (frameMat k μ v))).det * (toMat P.t (frameMat k μ v)).det = 1 := by
      rw [← Matrix.det_mul, ← toMat_orderMul, e1, toMat_one, Matrix.det_one]
    rw [(h.tors v g hg).1]
    linear_combination this
  · show (unipotentConj P.t (frameMat k μ v) (P.c v g)).a P.t j = 1
    have e1 := congrArg (fun x => El.a P.t x j) (inv v)
    simp only [a_groupMul, a_one] at e1
    simp only [unipotentConj, a_groupMul, (h.tors v g hg).2 j]
    linear_combination e1
  · show groupLaw₂ P.t (P.x g) (groupLaw₂ P.t (P.j v) ⟨frameMat k μ v, 0⟩) =
      groupLaw₂ P.t (groupLaw₂ P.t (P.j v) ⟨frameMat k μ v, 0⟩) (unipotentConj P.t (frameMat k μ v) (P.c v g))
    rw [← groupMul_assoc, h.frame v g, unipotentConj]
    simp only [groupMul_assoc, groupMul_cancel_left P.t _ _ (inv' v)]

end Sol
end ArtinAllFieldsProofs.TwoFlagLocus.B
