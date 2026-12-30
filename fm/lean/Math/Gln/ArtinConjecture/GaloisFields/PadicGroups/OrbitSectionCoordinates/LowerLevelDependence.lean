import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.BlockEntries
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.CoordinateMatching
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im BaseFieldSectionIndex baseFieldCoordEquiv baseFieldCoordProdEquiv baseFieldCoordEquiv_symm_inl baseFieldCoordEquiv_symm_inr_inl baseFieldCoordEquiv_symm_inr_inr_inl baseFieldCoordEquiv_symm_inr_inr_inr)

def a0 {n r j L : ℕ} (o : AdmissibleParameters n r j L) : Fin (n - r) := ⟨j - 1 - r, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}
variable {n r : ℕ} {h : r ≤ n} {j L : ℕ}
variable (o : AdmissibleParameters n r j L) (x : Fin r → Q.x.K) (P P' : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1))

def RowMulUpperRightBlock (Q : QL G) (h : r ≤ n) (x : Fin r → Q.x.K) (P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (b : Fin (n - r)) : Q.x.K :=
  ∑ i, x i * ProductUpperRightBlock Q h j L P i b

structure AgreeAtLevelZero : Prop where
  z : P.2.2.2.2 = P'.2.2.2.2
  d : ∀ p : TYd n r (j - 1), p.1.2.val + r < j → P.2.2.1 p = P'.2.2.1 p
  k : ∀ p : TYk n r (j - 1), j ≤ p.1.1.val + r → P.2.2.2.1 p = P'.2.2.2.1 p

include o

theorem Yt_apply_eq_Yb_sub_mul_Sx (a b : Fin (n - r)) :
    SchurComplementBlock Q h j L x P a b = ProductLowerRightBlock Q h j L P a b - ProductLowerRightBlock Q h j L P a (a0 o) * RowMulUpperRightBlock Q h x P b := by
  rw [Yt_eq_Yb_sub_Yb_mul, Matrix.sub_apply, productLowerRight_mul_mul_productUpperRight_apply o.1 o.2.1 x P a b]; rfl

theorem Sx_eq_zero_of_lt (b : Fin (n - r)) (hb : b.val + r < j) : RowMulUpperRightBlock Q h x P b = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Zb_eq_zero_of_lt o.1 P i b hb, mul_zero]

variable {x P P'}

omit o in
theorem AgreeAtLevelZero.eZ (g : AgreeAtLevelZero P P') : ProductUpperRightBlock Q h j L P = ProductUpperRightBlock Q h j L P' := by simp only [ArtinGaloisProofs.ThetaBlockAlgebra.ProductUpperRightBlock, g.z]

omit o in
theorem AgreeAtLevelZero.eS (g : AgreeAtLevelZero P P') (b : Fin (n - r)) : RowMulUpperRightBlock Q h x P b = RowMulUpperRightBlock Q h x P' b := by
  simp only [ArtinGaloisProofs.ThetaBlockAlgebra.RowMulUpperRightBlock, g.eZ]

theorem AgreeAtLevelZero.eYb (g : AgreeAtLevelZero P P') (a b : Fin (n - r)) (hb : (b.val + r < j) ∨ j ≤ a.val + r) :
    ProductLowerRightBlock Q h j L P a b = ProductLowerRightBlock Q h j L P' a b := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rcases lt_trichotomy a b with hab | hab | hab
  · have hab' : a.val < b.val := hab
    by_cases hbox : j - 1 - r ≤ a.val ∧ n - 2 * r + (j - 1 + r - n) ≤ b.val
    · rw [Yb_apply_in_box P a b hab hbox, Yb_apply_in_box P' a b hab hbox, g.k _ (by show j ≤ a.val + r; omega)]
    · rw [Yb_apply_outside_box P a b hab hbox, Yb_apply_outside_box P' a b hab hbox, g.d _ (by show b.val + r < j; omega)]
  · subst hab; rw [productLowerRightBlock_diag o.1, productLowerRightBlock_diag o.1]
  · rw [Yb_eq_zero_below_diagonal o.1 P a b hab, Yb_eq_zero_below_diagonal o.1 P' a b hab]

theorem AgreeAtLevelZero.eT (g : AgreeAtLevelZero P P') (a b : Fin (n - r)) (ha : a.val + r + 1 ≠ j) :
    Tm Q h j L x P a b = Tm Q h j L x P' a b := by
  obtain ⟨_, _, _, _, _⟩ := id o
  simp only [Tm, Matrix.map_apply, Yt_apply_eq_Yb_sub_mul_Sx o, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sub]
  have e0 : ProductLowerRightBlock Q h j L P a (a0 o) = ProductLowerRightBlock Q h j L P' a (a0 o) := g.eYb o a _ (Or.inl (by simp only [a0]; omega))
  rw [e0, g.eS]
  congr 1
  by_cases hb : b.val + r < j ∨ j ≤ a.val + r
  · rw [g.eYb o a b hb]
  · have hab : a < b := by rw [Fin.lt_def]; omega
    rw [re_Yb_eq_zero o.1 P a b hab (by omega), re_Yb_eq_zero o.1 P' a b hab (by omega)]

theorem H_rec (a t : Fin (n - r)) (ha : a.val + r < j) (ht : j ≤ t.val + r) :
    StabiliserNilpotentPart Q h j L x P a t = Tm Q h j L x P a t - ∑ s ∈ Finset.univ.erase t, StabiliserNilpotentPart Q h j L x P a s * Tm Q h j L x P s t := by
  have e := congrFun (congrFun (Hf_T (h := h) o.1 x P) a) t
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), triangularBlock_diag_eq_one o.1 x P t, mul_one] at e
  simp only [Plo, Phi, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  rw [if_pos ha, one_mul, if_neg (by omega), mul_one] at e
  rw [← e]; ring

theorem AgreeAtLevelZero.eH (g : AgreeAtLevelZero P P') (a : Fin (n - r)) : ∀ t : Fin (n - r),
    (∀ s : Fin (n - r), j ≤ s.val + r → s.val ≤ t.val → Tm Q h j L x P a s = Tm Q h j L x P' a s) →
      StabiliserNilpotentPart Q h j L x P a t = StabiliserNilpotentPart Q h j L x P' a t := by
  suffices key : ∀ v, ∀ t : Fin (n - r), t.val = v →
      (∀ s : Fin (n - r), j ≤ s.val + r → s.val ≤ t.val → Tm Q h j L x P a s = Tm Q h j L x P' a s) →
        StabiliserNilpotentPart Q h j L x P a t = StabiliserNilpotentPart Q h j L x P' a t from fun t => key t.val t rfl
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro t hv hs
    by_cases ha : a.val + r < j
    · by_cases ht : t.val + r < j
      · rw [Hf_col o.1 x P a t ht, Hf_col o.1 x P' a t ht]
      · rw [H_rec o a t ha (by omega), H_rec o a t ha (by omega), hs t (by omega) (by omega)]
        refine congrArg (Tm Q h j L x P' a t - ·) ?_
        refine Finset.sum_congr rfl fun s hse => ?_
        by_cases hsl : s.val + r < j
        · rw [Hf_col o.1 x P a s hsl, Hf_col o.1 x P' a s hsl, zero_mul, zero_mul]
        · by_cases hst : t.val < s.val
          · rw [Tm_blockTriangular o.1 x P (show t < s from hst), Tm_blockTriangular o.1 x P' (show t < s from hst), mul_zero, mul_zero]
          · have hne : s.val ≠ t.val := fun e => Finset.ne_of_mem_erase hse (Fin.ext e)
            rw [ih s.val (by omega) s rfl (fun u hu hus => hs u hu (by omega)), g.eT o s t (by omega)]
    · rw [Hf_row o.1 x P a t (by omega), Hf_row o.1 x P' a t (by omega)]

theorem AgreeAtLevelZero.eYt (g : AgreeAtLevelZero P P') (a b : Fin (n - r)) (ha : j ≤ a.val + r) : SchurComplementBlock Q h j L x P a b = SchurComplementBlock Q h j L x P' a b := by
  rw [Yt_apply_eq_Yb_sub_mul_Sx o, Yt_apply_eq_Yb_sub_mul_Sx o, g.eS, g.eYb o a b (Or.inr ha), g.eYb o a _ (Or.inr ha)]

variable (Q h x P)

def CoordinateMapBaseField : I2 n r j → Q.y.K := (baseFieldCoordProdEquiv Q n r j).symm (pJ Q h j L o.1 o.2.1 x P, pz Q h j L o.1 o.2.1 P)
def MatchedSourceCoordinate : I2 n r j → Q.y.K := fun i => (negatedCoordinateEquiv Q n r j L).symm P (indexMatchingEquiv o i)

theorem Om_apply_eq_im_Wm_add (p : Fin (j - r) × Fin r) (a : Fin (n - r)) (ha : a.val = p.1.val) :
    CoordinateMapBaseField Q h o x P (.inl (.inl p)) = im Q (SchurComplementLowerLeftBlock Q h j L x P a p.2) +
      if L ≤ p.2.val then StabiliserNilpotentPart Q h j L x P a ⟨n - 2 * r + p.2.val, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩ else 0 := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rw [CoordinateMapBaseField, coordinateEquiv_symm_inl, baseFieldCoordEquiv_symm_inl]
  simp only [pJ]
  rw [show (⟨p.1.val, by omega⟩ : Fin (n - r)) = a from Fin.ext ha.symm]
  simp only [NewSectionLowerLeft, ImW, StabiliserNilpotentPartMap, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_add,
    ArtinGaloisProofs.QuadraticExtensionCoordinates.re_e, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sum, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_embedding_mul]
  congr 1
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨n - 2 * r + p.2.val, by omega⟩]
    · simp only [BasePointLowerLeftBlock, of_apply]; rw [if_pos (by first | omega | (simp; omega)), ArtinGaloisProofs.QuadraticExtensionCoordinates.re_one, mul_one]
    · intro t _ ht
      simp only [BasePointLowerLeftBlock, of_apply]
      rw [if_neg (fun e => ht (Fin.ext e.1)), ArtinGaloisProofs.QuadraticExtensionCoordinates.re_zero, mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [BasePointLowerLeftBlock, of_apply]; rw [if_neg (by omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.re_zero, mul_zero]

theorem Om_apply_eq_im_sub_im_sub_sum (p : TYd n r j) :
    CoordinateMapBaseField Q h o x P (.inl (.inr (.inl p))) = im Q (ProductLowerRightBlock Q h j L P p.1.1 p.1.2) -
      im Q (ProductLowerRightBlock Q h j L P p.1.1 (a0 o) * RowMulUpperRightBlock Q h x P p.1.2) - ∑ t, StabiliserNilpotentPart Q h j L x P p.1.1 t * im Q (SchurComplementBlock Q h j L x P t p.1.2) := by
  rw [CoordinateMapBaseField, coordinateEquiv_symm_inl, baseFieldCoordEquiv_symm_inr_inl]
  simp only [pJ, Yp_apply_eq_Yt_sub_sum o.1, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_sub, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_sum, StabiliserNilpotentPartMap, Matrix.map_apply,
    ArtinGaloisProofs.QuadraticExtensionCoordinates.im_embedding_mul]
  rw [Yt_apply_eq_Yb_sub_mul_Sx o, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_sub]

theorem Cm_D (p : TYd n r j) : MatchedSourceCoordinate Q o P (.inl (.inr (.inl p))) = im Q (ProductLowerRightBlock Q h j L P p.1.1 p.1.2) := by
  obtain ⟨_, _, _, _, _⟩ := id o
  have hp := p.2
  have hab : p.1.1.val < p.1.2.val := hp.1
  simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, e21, fD]
  split_ifs with h1
  · rw [negatedCoordinateEquiv_symm_inr, baseFieldCoordEquiv_symm_inr_inl, Yb_apply_outside_box P _ _ hp.1 (by omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.im_delta_mul_embedding]
  · rw [negatedCoordinateEquiv_symm_inr, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).2, Yb_apply_in_box P _ _ hp.1 (by omega)]

theorem Cm_Xhi (p : Fin (j - r) × Fin r) (h1 : ¬ p.1.val < j - 1 - r) (h2 : ¬ p.2.val < L) :
    MatchedSourceCoordinate Q o P (.inl (.inl p)) =
      re Q (ProductLowerRightBlock Q h j L P (a0 o) ⟨n - 2 * r + p.2.val, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩) := by
  obtain ⟨_, _, _, _, _⟩ := id o
  have := p.1.isLt
  simp only [MatchedSourceCoordinate, indexMatchingEquiv, Equiv.coe_fn_mk, e21, fX]
  rw [dif_neg h1, dif_neg h2, negatedCoordinateEquiv_symm_inr, (baseFieldCoordEquiv_symm_inr_inr_inl Q _ _ _).1,
    Yb_apply_in_box P (a0 o) _ (by simp only [a0, Fin.lt_def]; omega) (by simp only [a0]; omega)]
  refine congrArg (re Q) (congrArg P.2.2.2.1 (Subtype.ext (Prod.ext (Fin.ext ?_) rfl)))
  show p.1.val = j - 1 - r
  omega

end ArtinGaloisProofs.ThetaBlockAlgebra
