import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.LevelZero
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

def SectionChangeInCoords (x : Fin r → Q.x.K) (b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K) : BaseFieldSectionIndex n r (j - 1) → Q.y.K :=
  (baseFieldCoordEquiv Q n r (j - 1)).symm (Psi Q x (baseFieldCoordProdEquiv Q n r j b))

variable (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K)
include h2r

theorem Gm_X (a : Fin (j - 1 - r) × Fin r) :
    SectionChangeInCoords Q x b (.inl a) = b (eps hrj hjn (.inl a)) -
      qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + a.1.val, by omega⟩ ⟨n - r + a.2.val, by omega⟩ -
      im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + a.1.val, by omega⟩ ⟨j - 1, by omega⟩ * x a.2) := by
  show (Psi Q x (baseFieldCoordProdEquiv Q n r j b)).1 a = _
  simp only [Psi]
  rw [dif_pos ⟨by omega, by omega⟩, changedPoint_apply_lowerLeft Q h2r hrj (by omega) x _ ⟨r + a.1.val, by omega⟩ ⟨a.2.val, by omega⟩
    (by simp) (by simp; omega) (by simp), im_delta_mul_embedding, eps_X, baseFieldCoordProdEquiv_fst_fst]
  simp [Nat.add_sub_cancel_left]

theorem sectionChangeInCoords_inr_inl_eq_eps (p : QL.TYd n r (j - 1)) (hp : r + p.1.2.val < j ∨ j ≤ r + p.1.1.val) :
    SectionChangeInCoords Q x b (.inr (.inl p)) = b (eps hrj hjn (.inr (.inl p))) := by
  have hpp := p.2
  show im Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
  have e : V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ =
      L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ := by
    rcases hp with hp | hp
    · exact changedPoint_apply_of_col_between Q h2r hrj (by omega) x _ _ _ (by simp) (by simpa using hp)
    · exact changedPoint_apply_of_le_row Q h2r hrj (by omega) x _ _ _ (by simpa using hp)
  rw [e, L1_lr Q _ _ _ (by simp) (show r + p.1.1.val < r + p.1.2.val by have := Fin.lt_def.1 hpp.1; omega), dif_neg (by simp; omega), im_delta_mul_embedding, baseFieldCoordProdEquiv_fst_snd_fst, eps_inr_inl]
  simp

theorem sectionChangeInCoords_inr_inl_eq_add_sum (p : QL.TYd n r (j - 1)) (hi : r + p.1.1.val < j) (hc : j ≤ r + p.1.2.val) :
    SectionChangeInCoords Q x b (.inr (.inl p)) = b (eps hrj hjn (.inr (.inl p))) +
      im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨j - 1, by omega⟩ *
        vv Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.2.val, by omega⟩) +
      ∑ s, qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ s * im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s ⟨r + p.1.2.val, by omega⟩) := by
  have hpp := p.2
  show im Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
  rw [changedPoint_apply_lowerRight Q h2r hrj (by omega) x _ _ _ (by simp), Lr_a0 Q hrj (by omega), dif_neg (by simp), im_add, im_add, im_sum]
  simp only [im_embedding_mul]
  congr 2
  rw [L1_lr Q _ _ _ (by simp) (show r + p.1.1.val < r + p.1.2.val by have := Fin.lt_def.1 hpp.1; omega), dif_neg (by simp; omega), im_delta_mul_embedding, baseFieldCoordProdEquiv_fst_snd_fst, eps_inr_inl]
  simp

theorem Gm_Khi (p : QL.TYk n r (j - 1)) (hi : ¬ p.1.1.val = j - 1 - r) :
    SectionChangeInCoords Q x b (.inr (.inr (.inl (.inl p)))) = b (eps hrj hjn (.inr (.inr (.inl (.inl p))))) ∧
    SectionChangeInCoords Q x b (.inr (.inr (.inl (.inr p)))) = b (eps hrj hjn (.inr (.inr (.inl (.inr p))))) := by
  have hpp := p.2
  have e : V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ =
      L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ :=
    changedPoint_apply_of_le_row Q h2r hrj (by omega) x _ _ _ (by simp; omega)
  have e2 : L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ =
      (baseFieldCoordProdEquiv Q n r j b).1.2.2.1 ⟨p.1, p.2.1, by omega, by omega⟩ := by
    rw [L1_lr Q _ _ _ (by simp) (show r + p.1.1.val < r + p.1.2.val by have := Fin.lt_def.1 hpp.1; omega), dif_pos (by simp; omega)]
    simp
  constructor
  · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ p).1]
    show re Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
    rw [e, e2, baseFieldCoordProdEquiv_fst_snd_snd_fst, re_ab, eps_inr_inr_inl_inl_of_ne hrj hjn p hi]
  · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ p).2]
    show im Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
    rw [e, e2, baseFieldCoordProdEquiv_fst_snd_snd_fst, im_ab, eps_inr_inr_inl_inr_of_ne hrj hjn p hi]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
