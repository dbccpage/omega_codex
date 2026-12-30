import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Points
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Tower


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include H hT hV hMx

theorem form_eq_enlarged_form_mul_derivation₂_atEveryPrime (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A W) :
    formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W w = formOfWeightFunction₂AtEveryPrime (enlargedPreTower₂AtEveryPrime H T hT hV hMx) W w * Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) :=
  formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hW hw
    (om_mul_deriv_of_om_enlargement_atEveryPrime H T hT hV hMx Dx hDx (om_formOfWeightFunction_atEveryPrime H.gal H.om (enlargedTower₂AtEveryPrime H T hT hV hMx) hW hw))

theorem derivation_enlargedCoordinate_ne_zero₂_atEveryPrime (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) :
    Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) ≠ 0 := by
  intro hc
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  obtain ⟨W, hW, hxW⟩ := hT T.x
  rw [KY_eq_adjoin_atEveryPrime H.gal H.om T hW] at hxW
  have hle : IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime W) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    rw [formRatio₂AtEveryPrime, form_eq_enlarged_form_mul_derivation₂_atEveryPrime H T hT hV hMx Dx hDx hW hw, hc, mul_zero, zero_div]
    exact zero_mem _
  obtain ⟨s, hs⟩ := IntermediateField.mem_bot.1 (hle hxW)
  exact hx (hs ▸ isAlgebraic_algebraMap s)

theorem formRatio_eq_formRatio_enlargement_atEveryPrime (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A W) (hw' : w' ∈ WeightOneHomomorphismsAtEveryPrime A W) :
    formRatio₂AtEveryPrime T.toPre0AtEveryPrime W w w' = formRatio₂AtEveryPrime (enlargedPreTower₂AtEveryPrime H T hT hV hMx) W w w' := by
  rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, form_eq_enlarged_form_mul_derivation₂_atEveryPrime H T hT hV hMx Dx hDx hW hw, form_eq_enlarged_form_mul_derivation₂_atEveryPrime H T hT hV hMx Dx hDx hW hw',
    mul_div_mul_right _ _ (derivation_enlargedCoordinate_ne_zero₂_atEveryPrime H T hT hV hMx Dx hDx)]

theorem enlargement_mx_top_atEveryPrime : MxAtEveryPrime (enlargedPreTower₂AtEveryPrime H T hT hV hMx) ⊤ := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  intro s _ ψ hψ
  have h := (branchPoint_good_iff_good₂_atEveryPrime H (enlargedTower₂AtEveryPrime H T hT hV hMx) _ ψ).1 hψ
  refine ⟨ψ, h.1, fun W hW w hw w' hw' => ?_⟩
  obtain ⟨hW', ht⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl s) hW hw
  obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl s) hW hw'
  rw [formRatio_eq_formRatio_enlargement_atEveryPrime H T hT hV hMx Dx hDx hW hw hw', formRatio_eq_formRatio_enlargement_atEveryPrime H T hT hV hMx Dx hDx hW' ht ht']
  exact h.2 W hW w hw w' hw'

theorem isPt_enlargement_of_isPt_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
    (h : AbsoluteGrothendieck.TowerFormsPoints.IsPtAtEveryPrime T.toPre0AtEveryPrime V G io q) : AbsoluteGrothendieck.TowerFormsPoints.IsPtAtEveryPrime (enlargedPreTower₂AtEveryPrime H T hT hV hMx) V G io q := by
  obtain ⟨h1, h2, h3, S, hS, h4⟩ := h
  have hCF : ∀ c ∈ G.C', c ∈ G.FF := fun c hc => by
    have : c ∈ (G.FF : Set G.CC) := by
      rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl hc))
    exact this
  have hA : IsAlgClosed (algebraicClosure G.FF G.CC) := IsAlgClosure.isAlgClosed G.FF
  refine ⟨h1, fun k => h2 (map_mem_constants_of_map_x_mem_atEveryPrime H.gal (enlargedPreTower₂AtEveryPrime H T hT hV hMx) G io h1 k T.x), ?_,
    S, hS, fun σ hσ => ?_⟩
  · have key := embedding_mem_algClosed_subfield_atEveryPrime H.gal T.toPre0AtEveryPrime G io (algebraicClosure G.FF G.CC).toSubfield hA
      (fun s => by
        rw [h1 s]
        exact (algebraicClosure G.FF G.CC).algebraMap_mem ⟨_, hCF _ ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)⟩)
      (mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield _ _ h3)) (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X)
    exact AbsoluteGrothendieck.W71.GaussFamilies.gh_alg_of _ _ (mem_algebraicClosure_iff.1 key)
  · obtain ⟨a1, a2⟩ := h4 σ hσ
    refine ⟨⟨le_curveStabiliser_atEveryPrime H T hT a1.1, a1.2⟩, fun z => ?_⟩
    rw [enlargedPreTower_a_of_mem_D₂_atEveryPrime H T hT hV hMx a1.1]; exact a2 z

end

end

end AbsoluteGrothendieck.W82.En
