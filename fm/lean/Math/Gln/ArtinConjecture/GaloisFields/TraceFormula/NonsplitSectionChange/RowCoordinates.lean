import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.CoordinateShifts
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}
variable (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K)
include h2r hrj hjn

theorem qq_eq_coord_sub_im (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i s : Fin n) (hi : i.val = j - 1) (hs : n - r ≤ s.val) :
    qq Q x q i s = q.1.1 (⟨j - 1 - r, by omega⟩, ⟨s.val - (n - r), by omega⟩) - im Q (x ⟨s.val - (n - r), by omega⟩) := by
  simp only [qq]
  rw [if_neg (by omega), dif_pos ⟨by omega, by omega⟩, dif_neg (by omega)]
  simp [hi]

theorem Gm_Kre (p : QL.TYk n r (j - 1)) (hi : p.1.1.val = j - 1 - r) :
    SectionChangeInCoords Q x b (.inr (.inr (.inl (.inl p)))) = re Q (vv Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.2.val, by omega⟩) +
      ∑ s, qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ s * re Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s ⟨r + p.1.2.val, by omega⟩) := by
  have hpp := p.2
  rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ p).1]
  show re Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
  rw [changedPoint_apply_lowerRight Q h2r hrj (by omega) x _ _ _ (by simp), Lr_a0 Q hrj (by omega), dif_neg (by simp), re_add, re_add, re_sum]
  simp only [re_embedding_mul]
  have e1 : L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨j - 1, by omega⟩ = 1 := by
    rw [show (⟨r + p.1.1.val, by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ from Fin.ext (by simp; omega), L1_diag]
  have e2 : re Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = 0 := by
    rw [L1_lr Q _ _ _ (by simp) (show r + p.1.1.val < r + p.1.2.val by have := Fin.lt_def.1 hpp.1; omega),
      dif_neg (by simp; omega), re_delta_mul_embedding]
  rw [e1, one_mul, e2, zero_add]

theorem Gm_Kim (p : QL.TYk n r (j - 1)) (hi : p.1.1.val = j - 1 - r) :
    SectionChangeInCoords Q x b (.inr (.inr (.inl (.inr p)))) = b (eps hrj hjn (.inr (.inr (.inl (.inr p))))) +
      im Q (vv Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.2.val, by omega⟩) +
      ∑ s, qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ s * im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s ⟨r + p.1.2.val, by omega⟩) := by
  have hpp := p.2
  rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ p).2]
  show im Q (V0 Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩) = _
  rw [changedPoint_apply_lowerRight Q h2r hrj (by omega) x _ _ _ (by simp), Lr_a0 Q hrj (by omega), dif_neg (by simp), im_add, im_add, im_sum]
  simp only [im_embedding_mul]
  have e1 : L1 Q (baseFieldCoordProdEquiv Q n r j b).1 ⟨r + p.1.1.val, by omega⟩ ⟨j - 1, by omega⟩ = 1 := by
    rw [show (⟨r + p.1.1.val, by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ from Fin.ext (by simp; omega), L1_diag]
  rw [e1, one_mul, L1_lr Q _ _ _ (by simp) (show r + p.1.1.val < r + p.1.2.val by have := Fin.lt_def.1 hpp.1; omega),
    dif_neg (by simp; omega), im_delta_mul_embedding, baseFieldCoordProdEquiv_fst_snd_fst, eps_inr_inr_inl_inr_of_eq hrj hjn p hi]
  have e3 : n - 2 * r + (p.1.2.val - (n - 2 * r)) = p.1.2.val := by omega
  simp [e3, hi]

theorem Gm_Z (z : Fin r × Fin (n - (j - 1) - 1)) :
    SectionChangeInCoords Q x b (.inr (.inr (.inr (.inl z)))) = b (eps hrj hjn (.inr (.inr (.inr (.inl z))))) ∧
    SectionChangeInCoords Q x b (.inr (.inr (.inr (.inr z)))) = b (eps hrj hjn (.inr (.inr (.inr (.inr z))))) := by
  obtain ⟨t, ⟨s, hs⟩⟩ := z
  have ez : z0 Q (baseFieldCoordProdEquiv Q n r j b) (t, ⟨s, hs⟩) = concatenatedUnipotentEntry Q (n := n) (j := j) (baseFieldCoordProdEquiv Q n r j b).2 (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 t ⟨j + s, by omega⟩ := by
    simp only [z0]; rw [dif_pos (show j + s < n by omega)]
  cases s with
  | zero =>
    have e1 : concatenatedUnipotentEntry Q (n := n) (j := j) (baseFieldCoordProdEquiv Q n r j b).2 (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 t ⟨j + 0, by omega⟩ = (baseFieldCoordProdEquiv Q n r j b).2 t := by
      simp [concatenatedUnipotentEntry]
    constructor
    · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).1]
      show re Q (z0 Q (baseFieldCoordProdEquiv Q n r j b) _) = _
      rw [ez, e1, baseFieldCoordProdEquiv_snd, re_ab, eps_inr_inr_inr_inl_zero hrj hjn t]
    · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).2]
      show im Q (z0 Q (baseFieldCoordProdEquiv Q n r j b) _) = _
      rw [ez, e1, baseFieldCoordProdEquiv_snd, im_ab, eps_inr_inr_inr_inr_zero hrj hjn t]
  | succ s =>
    have e1 : concatenatedUnipotentEntry Q (n := n) (j := j) (baseFieldCoordProdEquiv Q n r j b).2 (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 t ⟨j + (s + 1), by omega⟩ =
        (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 (t, ⟨s, by omega⟩) := by
      simp only [concatenatedUnipotentEntry]
      rw [if_neg (by simp), dif_pos (by simp)]
      congr 2; ext; simp
    have e2 := eps_inr_inr_inr_inl_succ hrj hjn (t, ⟨s, by omega⟩)
    have e3 := eps_inr_inr_inr_inr_succ hrj hjn (t, ⟨s, by omega⟩)
    constructor
    · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).1]
      show re Q (z0 Q (baseFieldCoordProdEquiv Q n r j b) _) = _
      rw [ez, e1, baseFieldCoordProdEquiv_fst_snd_snd_snd, re_ab, ← e2]
    · rw [SectionChangeInCoords, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).2]
      show im Q (z0 Q (baseFieldCoordProdEquiv Q n r j b) _) = _
      rw [ez, e1, baseFieldCoordProdEquiv_fst_snd_snd_snd, im_ab, ← e3]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
