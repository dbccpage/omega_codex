import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.LowerLevelDependence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im BaseFieldSectionIndex baseFieldCoordEquiv baseFieldCoordProdEquiv baseFieldCoordEquiv_symm_inl baseFieldCoordEquiv_symm_inr_inl baseFieldCoordEquiv_symm_inr_inr_inl baseFieldCoordEquiv_symm_inr_inr_inr)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n) {j L : ℕ}
variable (o : AdmissibleParameters n r j L) (x : Fin r → Q.x.K) (P P' : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1))

theorem im_eq_matchedSourceCoordinate_add_im (p : Fin (j - r) × Fin r) (a : Fin (n - r)) (ha : a.val = p.1.val) (h1 : p.1.val < j - 1 - r) :
    im Q (SchurComplementLowerLeftBlock Q h j L x P a p.2) = MatchedSourceCoordinate Q o P (.inl (.inl p)) + im Q (ProductLowerRightBlock Q h j L P a (a0 o) * x p.2) := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rw [Wm_apply_eq_Pb_add_Qb_add o.1 o.2.1 x P a p.2, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_add, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_add, Pb_eq_zero_of_ne o.1 P a p.2 (by omega),
    ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, zero_add]
  simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, e21, fX]
  rw [dif_pos h1, negatedCoordinateEquiv_symm_inr, baseFieldCoordEquiv_symm_inl]
  simp only [Qb, uJ_lower_left_block_apply]
  rw [dif_pos (by omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.im_delta_mul_embedding]
  refine congrArg₂ (· + ·) (congrArg P.2.1 (Prod.ext (Fin.ext ha) rfl)) rfl

theorem im_pivotRow_eq_dite_add_im (c : Fin r) :
    im Q (SchurComplementLowerLeftBlock Q h j L x P (a0 o) c) = (if hc : c.val < L then -P.1 ⟨c.val, hc⟩ else 0) + im Q (x c) := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rw [Wm_apply_eq_Pb_add_Qb_add o.1 o.2.1 x P (a0 o) c, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_add, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_add, Qb_eq_zero_of_le o.1 P (a0 o) c le_rfl,
    ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, add_zero, show (⟨j - 1 - r, by omega⟩ : Fin (n - r)) = a0 o from rfl, productLowerRightBlock_diag o.1, one_mul]
  congr 1
  simp only [ProductLowerLeftBlock, lowerLeftBlock_rowUnipotent_apply]
  rw [if_pos (by simp only [a0]; omega)]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, QL.zc, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_neg]
  split_ifs with hc
  · rw [ArtinGaloisProofs.QuadraticExtensionCoordinates.im_delta_mul_embedding]
  · rw [mul_zero, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, neg_zero]

theorem agreeAtLevelZero_of_matchedSourceCoordinate_eq (hag : ∀ t, lv n r j t = 0 → MatchedSourceCoordinate Q o P t = MatchedSourceCoordinate Q o P' t) : AgreeAtLevelZero P P' := by
  obtain ⟨_, _, _, _, _⟩ := id o
  refine ⟨funext fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have key : ∀ t u : I2 n r j, lv n r j t = 0 → lv n r j u = 0 →
        indexMatchingEquiv o t = .inr (.inr (.inr (.inr (.inl p)))) → indexMatchingEquiv o u = .inr (.inr (.inr (.inr (.inr p)))) →
        P.2.2.2.2 p = P'.2.2.2.2 p := by
      intro t u ht hu et eu
      have e1 := hag t ht
      have e2 := hag u hu
      simp only [MatchedSourceCoordinate, et, eu, negatedCoordinateEquiv_symm_inr, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).1, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).2] at e1 e2
      rw [← ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im Q (P.2.2.2.2 p), e1, e2, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im]
    exact key (e12 o (.inr (.inr (.inr (.inr (.inl p)))))) (e12 o (.inr (.inr (.inr (.inr (.inr p))))))
      (by simp only [e12]; split_ifs <;> rfl) (by simp only [e12]; split_ifs <;> rfl) (indexMatching_right_inv o _) (indexMatching_right_inv o _)
  · have hp2 := p.2
    have hab : p.1.1.val < p.1.2.val := hp2.1
    have e1 := hag (e12 o (.inr (.inr (.inl p)))) (by
      simp only [e12, lv]; rw [if_pos (by omega), if_pos hp])
    simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, indexMatching_right_inv, negatedCoordinateEquiv_symm_inr, baseFieldCoordEquiv_symm_inr_inl] at e1
    exact e1
  · have hne : p.1.1.val ≠ j - 1 - r := by omega
    have e1 := hag (e12 o (.inr (.inr (.inr (.inl (.inl p)))))) (by simp only [e12]; rw [dif_neg hne]; rfl)
    have e2 := hag (e12 o (.inr (.inr (.inr (.inl (.inr p)))))) (by simp only [e12]; rw [dif_neg hne]; rfl)
    simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, indexMatching_right_inv, negatedCoordinateEquiv_symm_inr, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).1, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).2] at e1 e2
    rw [← ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im Q (P.2.2.2.1 p), e1, e2, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im]

theorem row_a0 (g : AgreeAtLevelZero P P') (m : ℕ)
    (hag : ∀ t, lv n r j t < m → MatchedSourceCoordinate Q o P t = MatchedSourceCoordinate Q o P' t) (s : Fin (n - r)) (hs : j ≤ s.val + r)
    (hm : 1 + (s.val - (n - 2 * r)) < m) :
    Tm Q h j L x P (a0 o) s = Tm Q h j L x P' (a0 o) s := by
  obtain ⟨_, _, _, _, _⟩ := id o
  let q : Fin (j - r) × Fin r := (⟨j - 1 - r, by omega⟩, ⟨s.val - (n - 2 * r), by omega⟩)
  have h1 : ¬ q.1.val < j - 1 - r := by simp [q]
  have h2 : ¬ q.2.val < L := by simp only [q]; omega
  have e := hag (.inl (.inl q)) (by simp only [lv]; rw [if_neg h1]; simpa [q] using hm)
  rw [Cm_Xhi Q h o P q h1 h2, Cm_Xhi Q h o P' q h1 h2] at e
  have es : (⟨n - 2 * r + q.2.val, by omega⟩ : Fin (n - r)) = s := Fin.ext (by simp only [q]; omega)
  rw [es] at e
  simp only [Tm, Matrix.map_apply, Yt_apply_eq_Yb_sub_mul_Sx o, productLowerRightBlock_diag o.1, one_mul, g.eS, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sub, e]

theorem newSectionLowerRight_apply (p : TYk n r j) (P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    NewSectionLowerRight Q h j L x P p.1.1 p.1.2 = P.2.2.2.1 (fK o p) := by
  obtain ⟨_, _, _, _, _⟩ := id o
  have hp := p.2
  have hab : p.1.1.val < p.1.2.val := hp.1
  rw [Yp_apply_eq_Yt_sub_sum o.1, Finset.sum_eq_zero (fun t _ => by rw [Hm_eq_zero_of_le_row o.1 x P _ t (by omega), zero_mul]), sub_zero,
    Yt_apply_eq_Yb_sub_mul_Sx o, Yb_eq_zero_below_diagonal o.1 P p.1.1 (a0 o) (by simp only [a0, Fin.lt_def]; omega), zero_mul, sub_zero,
    Yb_apply_in_box P _ _ hp.1 (by omega)]
  rfl

include h in
theorem matchedSourceCoordinate_sub_coordinateMap_eq (i : I2 n r j) (hag : ∀ t, lv n r j t < lv n r j i → MatchedSourceCoordinate Q o P t = MatchedSourceCoordinate Q o P' t) :
    MatchedSourceCoordinate Q o P i - CoordinateMapBaseField Q h o x P i = MatchedSourceCoordinate Q o P' i - CoordinateMapBaseField Q h o x P' i := by
  obtain ⟨_, _, _, _, _⟩ := id o
  have G0 : 1 ≤ lv n r j i → AgreeAtLevelZero P P' := fun hl => agreeAtLevelZero_of_matchedSourceCoordinate_eq Q o P P' fun t ht => hag t (by omega)
  rcases i with (p | p | ((p | p) | (p | p))) | (t | t)
  ·
    have hlt := p.1.isLt
    by_cases h1 : p.1.val < j - 1 - r
    · have g := G0 (by simp only [lv]; rw [if_pos h1])
      let a : Fin (n - r) := ⟨p.1.val, by omega⟩
      have hH : ∀ t, StabiliserNilpotentPart Q h j L x P a t = StabiliserNilpotentPart Q h j L x P' a t := fun t =>
        g.eH o a t fun s _ _ => g.eT o a s (by simp only [a]; omega)
      rw [Om_apply_eq_im_Wm_add Q h o x P p a rfl, Om_apply_eq_im_Wm_add Q h o x P' p a rfl, im_eq_matchedSourceCoordinate_add_im Q h o x P p a rfl h1, im_eq_matchedSourceCoordinate_add_im Q h o x P' p a rfl h1,
        g.eYb o a (a0 o) (Or.inl (by simp only [a0]; omega))]
      simp only [hH]
      ring
    · have ha : (a0 o).val = p.1.val := by simp only [a0]; omega
      rw [Om_apply_eq_im_Wm_add Q h o x P p _ ha, Om_apply_eq_im_Wm_add Q h o x P' p _ ha, im_pivotRow_eq_dite_add_im, im_pivotRow_eq_dite_add_im]
      by_cases h2 : p.2.val < L
      · rw [dif_pos h2, dif_pos h2, if_neg (by omega), if_neg (by omega)]
        simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, e21, fX]
        rw [dif_neg h1, dif_pos h2, negatedCoordinateEquiv_symm_inl, negatedCoordinateEquiv_symm_inl]
        ring
      · have g := G0 (by simp only [lv]; rw [if_neg h1]; omega)
        rw [dif_neg h2, dif_neg h2, if_pos (by omega), if_pos (by omega)]
        let t : Fin (n - r) := ⟨n - 2 * r + p.2.val, by omega⟩
        have key : ∀ P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1), MatchedSourceCoordinate Q o P (.inl (.inl p)) - ((0 + im Q (x p.2)) + StabiliserNilpotentPart Q h j L x P (a0 o) t) =
            re Q (RowMulUpperRightBlock Q h x P t) + ∑ s ∈ Finset.univ.erase t, StabiliserNilpotentPart Q h j L x P (a0 o) s * Tm Q h j L x P s t - im Q (x p.2) := by
          intro P
          rw [H_rec o (a0 o) t (by simp only [a0]; omega) (by simp only [t]; omega), Cm_Xhi Q h o P p h1 h2]
          simp only [Tm, Matrix.map_apply]
          rw [Yt_apply_eq_Yb_sub_mul_Sx (x := x) (P := P) (h := h) o (a0 o) t, productLowerRightBlock_diag o.1, one_mul, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sub]
          ring
        rw [key P, key P', g.eS]
        refine congrArg (re Q (RowMulUpperRightBlock Q h x P' t) + · - im Q (x p.2)) ?_
        refine Finset.sum_congr rfl fun s hse => ?_
        by_cases hsl : s.val + r < j
        · rw [Hf_col o.1 x P _ s hsl, Hf_col o.1 x P' _ s hsl, zero_mul, zero_mul]
        · by_cases hst : t.val < s.val
          · rw [Tm_blockTriangular o.1 x P (show t < s from hst), Tm_blockTriangular o.1 x P' (show t < s from hst), mul_zero, mul_zero]
          · have hne : s.val ≠ t.val := fun e => Finset.ne_of_mem_erase hse (Fin.ext e)
            rw [g.eT o s t (by omega), g.eH o (a0 o) s fun u hu hus => row_a0 Q h o x P P' g _ hag u hu (by
              simp only [lv]; rw [if_neg h1]; simp only [t] at hst hne; omega)]
  ·
    have hp := p.2
    have hab : p.1.1.val < p.1.2.val := hp.1
    rw [Om_apply_eq_im_sub_im_sub_sum, Om_apply_eq_im_sub_im_sub_sum, Cm_D Q h o P p, Cm_D Q h o P' p]
    by_cases hb : p.1.2.val + r < j
    · have z : ∀ P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1), im Q (ProductLowerRightBlock Q h j L P p.1.1 (a0 o) * RowMulUpperRightBlock Q h x P p.1.2) = 0 ∧
          ∑ t, StabiliserNilpotentPart Q h j L x P p.1.1 t * im Q (SchurComplementBlock Q h j L x P t p.1.2) = 0 := fun P =>
        ⟨by rw [Sx_eq_zero_of_lt o x P _ hb, mul_zero, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero], Finset.sum_eq_zero fun t _ => by
          by_cases ht : t.val + r < j
          · rw [Hf_col o.1 x P _ t ht, zero_mul]
          · rw [Yt_eq_zero_below_diagonal o.1 x P t p.1.2 (by rw [Fin.lt_def]; omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, mul_zero]⟩
      rw [(z P).1, (z P').1, (z P).2, (z P').2]; ring
    · have g := G0 (by
        simp only [lv]; split_ifs <;> omega)
      have hH : ∀ t, StabiliserNilpotentPart Q h j L x P p.1.1 t = StabiliserNilpotentPart Q h j L x P' p.1.1 t := fun t =>
        g.eH o _ t fun s hs _ => by
          by_cases h1 : p.1.1.val < j - 1 - r
          · exact g.eT o _ s (by omega)
          · have e : p.1.1 = a0 o := Fin.ext (by simp only [a0]; omega)
            rw [e]
            exact row_a0 Q h o x P P' g _ hag s hs (by simp only [lv]; rw [if_neg h1]; omega)
      have h2 : im Q (ProductLowerRightBlock Q h j L P p.1.1 (a0 o) * RowMulUpperRightBlock Q h x P p.1.2) = im Q (ProductLowerRightBlock Q h j L P' p.1.1 (a0 o) * RowMulUpperRightBlock Q h x P' p.1.2) := by
        rw [g.eS, g.eYb o _ (a0 o) (Or.inl (by simp only [a0]; omega))]
      have h3 : ∑ t, StabiliserNilpotentPart Q h j L x P p.1.1 t * im Q (SchurComplementBlock Q h j L x P t p.1.2) =
          ∑ t, StabiliserNilpotentPart Q h j L x P' p.1.1 t * im Q (SchurComplementBlock Q h j L x P' t p.1.2) := Finset.sum_congr rfl fun t _ => by
        by_cases ht : t.val + r < j
        · rw [Hf_col o.1 x P _ t ht, Hf_col o.1 x P' _ t ht, zero_mul, zero_mul]
        · rw [hH t, g.eYt o t _ (by omega)]
      rw [h2, h3]; ring
  iterate 2
    simp only [MatchedSourceCoordinate, CoordinateMapBaseField, indexMatchingEquiv, Equiv.coe_fn_mk, e21, negatedCoordinateEquiv_symm_inr, coordinateEquiv_symm_inl, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).1, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).2,
      pJ, newSectionLowerRight_apply Q h o x p]
    ring
  iterate 2
    have hz : ∀ P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1),
        ProductUpperRightBlock Q h j L P p.1 ⟨p.2.val + j + 1 - r, by omega⟩ = P.2.2.2.2 (fZ o p) := fun P =>
      productUpperRightBlock_apply o.1 P p.1 _ _ (by simp only [fZ]; omega)
    simp only [MatchedSourceCoordinate, CoordinateMapBaseField, indexMatchingEquiv, Equiv.coe_fn_mk, e21, negatedCoordinateEquiv_symm_inr, coordinateEquiv_symm_inl, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).1, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).2,
      pJ, hz]
    ring
  iterate 2
    have hz : ∀ P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1),
        ProductUpperRightBlock Q h j L P t ⟨j - r, by omega⟩ = P.2.2.2.2 (fW o t) := fun P =>
      productUpperRightBlock_apply o.1 P t _ _ (by simp only [fW]; omega)
    simp only [MatchedSourceCoordinate, CoordinateMapBaseField, indexMatchingEquiv, Equiv.coe_fn_mk, e21, negatedCoordinateEquiv_symm_inr, (coordinateEquiv_symm_inr_eq_re_im Q _ t).1, (coordinateEquiv_symm_inr_eq_re_im Q _ t).2,
      (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).1, (baseFieldCoordEquiv_symm_inr_inr_inr Q _ _ _).2, pz, hz]
    ring

end ArtinGaloisProofs.ThetaBlockAlgebra
