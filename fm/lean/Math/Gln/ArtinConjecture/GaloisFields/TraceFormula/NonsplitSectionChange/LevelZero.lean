import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.MatchingEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section
variable (hrj : r < j) (hjn : j + r ≤ n)

theorem eps_inr_inr_inr_inl_zero (t : Fin r) :
    eps hrj hjn (.inr (.inr (.inr (.inl (t, ⟨0, by have := t.isLt; omega⟩))))) = .inr (.inl t) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  rw [show (eZ hrj hjn) (t, ⟨0, by have := t.isLt; omega⟩) = .inl t from by
    simp [eZ]]
  rfl

theorem eps_inr_inr_inr_inr_zero (t : Fin r) :
    eps hrj hjn (.inr (.inr (.inr (.inr (t, ⟨0, by have := t.isLt; omega⟩))))) = .inr (.inr t) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  rw [show (eZ hrj hjn) (t, ⟨0, by have := t.isLt; omega⟩) = .inl t from by
    simp [eZ]]
  rfl

theorem eps_inr_inr_inr_inl_succ (z : Fin r × Fin (n - j - 1)) :
    eps hrj hjn (.inr (.inr (.inr (.inl (z.1, ⟨z.2.val + 1, by omega⟩))))) = .inl (.inr (.inr (.inr (.inl z)))) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  rw [show (eZ hrj hjn) (z.1, ⟨z.2.val + 1, by omega⟩) = .inr z from by
    simp only [eZ, Equiv.coe_fn_mk]; rw [dif_neg (by simp)]; simp]
  rfl

theorem eps_inr_inr_inr_inr_succ (z : Fin r × Fin (n - j - 1)) :
    eps hrj hjn (.inr (.inr (.inr (.inr (z.1, ⟨z.2.val + 1, by omega⟩))))) = .inl (.inr (.inr (.inr (.inr z)))) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  rw [show (eZ hrj hjn) (z.1, ⟨z.2.val + 1, by omega⟩) = .inr z from by
    simp only [eZ, Equiv.coe_fn_mk]; rw [dif_neg (by simp)]; simp]
  rfl
end

def AgreeOnLevelZero (hrj : r < j) (hjn : j + r ≤ n) (b b' : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K) : Prop :=
  ∀ t, lev n r j t = 0 → b (eps hrj hjn t) = b' (eps hrj hjn t)

variable (hrj : r < j) (hjn : j + r ≤ n) {b b' : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K}

theorem snd_eq_of_agreeOnLevelZero (h : AgreeOnLevelZero Q hrj hjn b b') : (baseFieldCoordProdEquiv Q n r j b).2 = (baseFieldCoordProdEquiv Q n r j b').2 := by
  funext t
  rw [baseFieldCoordProdEquiv_snd, baseFieldCoordProdEquiv_snd, ← eps_inr_inr_inr_inl_zero hrj hjn t, ← eps_inr_inr_inr_inr_zero hrj hjn t, h _ rfl, h _ rfl]

theorem fst_snd_snd_snd_eq_of_agreeOnLevelZero (h : AgreeOnLevelZero Q hrj hjn b b') : (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 = (baseFieldCoordProdEquiv Q n r j b').1.2.2.2 := by
  funext z
  rw [baseFieldCoordProdEquiv_fst_snd_snd_snd, baseFieldCoordProdEquiv_fst_snd_snd_snd, ← eps_inr_inr_inr_inl_succ hrj hjn z, ← eps_inr_inr_inr_inr_succ hrj hjn z, h _ rfl, h _ rfl]

theorem vv_eq_of_Ag0 (h : AgreeOnLevelZero Q hrj hjn b b') (x : Fin r → Q.x.K) (c : Fin n) :
    vv Q x (baseFieldCoordProdEquiv Q n r j b) c = vv Q x (baseFieldCoordProdEquiv Q n r j b') c := by
  simp only [vv, concatenatedUnipotentEntry]
  rw [snd_eq_of_agreeOnLevelZero Q hrj hjn h, fst_snd_snd_snd_eq_of_agreeOnLevelZero Q hrj hjn h]

theorem L1_row_eq_of_agreeOnLevelZero (h : AgreeOnLevelZero Q hrj hjn b b') (s c : Fin n) (hs : j ≤ s.val) :
    L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s c = L1 Q (baseFieldCoordProdEquiv Q n r j b').1 s c := by
  by_cases hsc : s.val < c.val
  · rw [L1_lr Q _ s c (by omega) hsc, L1_lr Q _ s c (by omega) hsc]
    split_ifs with hk
    · rw [baseFieldCoordProdEquiv_fst_snd_snd_fst, baseFieldCoordProdEquiv_fst_snd_snd_fst]
      set p : QL.TYk n r (j - 1) := ⟨(⟨s.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega,
        by dsimp only; omega, by dsimp only; omega⟩
      have hp : ¬ p.1.1.val = j - 1 - r := by simp [p]; omega
      have e1 := eps_inr_inr_inl_inl_of_ne hrj hjn p hp
      have e2 := eps_inr_inr_inl_inr_of_ne hrj hjn p hp
      have l1 : lev n r j (.inr (.inr (.inl (.inl p)))) = 0 := by simp [lev, p]; omega
      have l2 : lev n r j (.inr (.inr (.inl (.inr p)))) = 0 := by simp [lev, p]; omega
      have a1 := h _ l1
      have a2 := h _ l2
      rw [e1] at a1; rw [e2] at a2
      rw [a1, a2]
    · rw [baseFieldCoordProdEquiv_fst_snd_fst, baseFieldCoordProdEquiv_fst_snd_fst]
      set p : QL.TYd n r (j - 1) := ⟨(⟨s.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega,
        by dsimp only; omega⟩
      have e1 := eps_inr_inl hrj hjn p
      have l1 : lev n r j (.inr (.inl p)) = 0 := by simp [lev, p]; omega
      have a1 := h _ l1
      rw [e1] at a1
      rw [a1]
  · by_cases hcr : r ≤ c.val
    · by_cases hsc' : s = c
      · rw [hsc', L1_diag, L1_diag]
      · rw [L1_below Q _ s c (lt_of_le_of_ne (by omega) (fun e => hsc' (Fin.ext e.symm))) hcr,
          L1_below Q _ s c (lt_of_le_of_ne (by omega) (fun e => hsc' (Fin.ext e.symm))) hcr]
    · rw [sectionPart_apply_lowerLeft Q _ s c (by omega) (by omega), sectionPart_apply_lowerLeft Q _ s c (by omega) (by omega), dif_neg (by omega), dif_neg (by omega)]

theorem L1_col_eq_of_agreeOnLevelZero (h : AgreeOnLevelZero Q hrj hjn b b') (i c : Fin n) (hc : r ≤ c.val) (hcj : c.val < j) :
    L1 Q (baseFieldCoordProdEquiv Q n r j b).1 i c = L1 Q (baseFieldCoordProdEquiv Q n r j b').1 i c := by
  by_cases hic : i.val < c.val
  · by_cases hir : r ≤ i.val
    · rw [L1_lr Q _ i c hir hic, L1_lr Q _ i c hir hic, dif_neg (by omega), dif_neg (by omega), baseFieldCoordProdEquiv_fst_snd_fst, baseFieldCoordProdEquiv_fst_snd_fst]
      set p : QL.TYd n r (j - 1) := ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega,
        by dsimp only; omega⟩
      have e1 := eps_inr_inl hrj hjn p
      have l1 : lev n r j (.inr (.inl p)) = 0 := by simp [lev, p]; omega
      have a1 := h _ l1
      rw [e1] at a1
      rw [a1]
    · rw [L1_up Q _ i c (by omega), L1_up Q _ i c (by omega)]
  · by_cases hsc' : i = c
    · rw [hsc', L1_diag, L1_diag]
    · rw [L1_below Q _ i c (lt_of_le_of_ne (by omega) (fun e => hsc' (Fin.ext e.symm))) hc,
        L1_below Q _ i c (lt_of_le_of_ne (by omega) (fun e => hsc' (Fin.ext e.symm))) hc]

theorem Dm_eq_of_Ag0 (h : AgreeOnLevelZero Q hrj hjn b b') : SectionRealPartRows Q (baseFieldCoordProdEquiv Q n r j b).1 = SectionRealPartRows Q (baseFieldCoordProdEquiv Q n r j b').1 := by
  ext s c
  simp only [SectionRealPartRows, of_apply]
  split_ifs with h1
  · rw [L1_row_eq_of_agreeOnLevelZero Q hrj hjn h s c h1.1]
  all_goals rfl

theorem w2_eq_of_agreeOnLevelZero (h : AgreeOnLevelZero Q hrj hjn b b') (x : Fin r → Q.x.K) : w2 Q x (baseFieldCoordProdEquiv Q n r j b) = w2 Q x (baseFieldCoordProdEquiv Q n r j b') := by
  simp only [w2]
  rw [Dm_eq_of_Ag0 Q hrj hjn h]
  congr 1
  funext s
  rw [vv_eq_of_Ag0 Q hrj hjn h]

theorem qq_decS_congr (h : AgreeOnLevelZero Q hrj hjn b b') (x : Fin r → Q.x.K) (i s : Fin n) (hi : i.val + 1 < j ∨ s.val < n - r) :
    qq Q x (baseFieldCoordProdEquiv Q n r j b) i s = qq Q x (baseFieldCoordProdEquiv Q n r j b') i s := by
  simp only [qq]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega) | skip
  · rw [vv_eq_of_Ag0 Q hrj hjn h]
  · rw [L1_col_eq_of_agreeOnLevelZero Q hrj hjn h i _ (by simp; omega) (by simp; omega), w2_eq_of_agreeOnLevelZero Q hrj hjn h]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
