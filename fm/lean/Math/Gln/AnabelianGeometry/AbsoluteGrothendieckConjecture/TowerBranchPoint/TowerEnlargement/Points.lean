import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.ClosureAlgebraicallyClosed

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : Mx T.toPre0 V)
include H hT hV hMx

theorem form_eq_enlarged_form_mul_derivation₂ (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A W) :
    formOfWeightFunction₂ T.toPre0 W w = formOfWeightFunction₂ (enlargedPreTower₂ H T hT hV hMx) W w * Dx (enlargedCoordinate₂ H T hT hV hMx RatFunc.X) :=
  formOfWeightFunction_eq_of_om H.gal H.om T hW hw
    (om_mul_deriv_of_om_enlargement H T hT hV hMx Dx hDx (om_formOfWeightFunction H.gal H.om (enlargedTower₂ H T hT hV hMx) hW hw))

theorem derivation_enlargedCoordinate_ne_zero₂ (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) :
    Dx (enlargedCoordinate₂ H T hT hV hMx RatFunc.X) ≠ 0 := by
  intro hc
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  obtain ⟨W, hW, hxW⟩ := hT T.x
  rw [KY_eq_adjoin H.gal H.om T hW] at hxW
  have hle : IntermediateField.adjoin (Qb p) (e3_S T.toPre0 W) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    rw [formRatio₂, form_eq_enlarged_form_mul_derivation₂ H T hT hV hMx Dx hDx hW hw, hc, mul_zero, zero_div]
    exact zero_mem _
  obtain ⟨s, hs⟩ := IntermediateField.mem_bot.1 (hle hxW)
  exact hx (hs ▸ isAlgebraic_algebraMap s)

theorem formRatio_eq_formRatio_enlargement (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A W) (hw' : w' ∈ WeightOneHomomorphisms A W) :
    formRatio₂ T.toPre0 W w w' = formRatio₂ (enlargedPreTower₂ H T hT hV hMx) W w w' := by
  rw [formRatio₂, formRatio₂, form_eq_enlarged_form_mul_derivation₂ H T hT hV hMx Dx hDx hW hw, form_eq_enlarged_form_mul_derivation₂ H T hT hV hMx Dx hDx hW hw',
    mul_div_mul_right _ _ (derivation_enlargedCoordinate_ne_zero₂ H T hT hV hMx Dx hDx)]

theorem enlargement_mx_top : Mx (enlargedPreTower₂ H T hT hV hMx) ⊤ := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd H.gal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  intro s _ ψ hψ
  have h := (branchPoint_good_iff_good₂ H (enlargedTower₂ H T hT hV hMx) _ ψ).1 hψ
  refine ⟨ψ, h.1, fun W hW w hw w' hw' => ?_⟩
  obtain ⟨hW', ht⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl s) hW hw
  obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl s) hW hw'
  rw [formRatio_eq_formRatio_enlargement H T hT hV hMx Dx hDx hW hw hw', formRatio_eq_formRatio_enlargement H T hT hV hMx Dx hDx hW' ht ht']
  exact h.2 W hW w hw w' hw'

theorem isPt_enlargement_of_isPt {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
    (h : AbsoluteGrothendieck.TowerFormsPoints.IsPt T.toPre0 V G io q) : AbsoluteGrothendieck.TowerFormsPoints.IsPt (enlargedPreTower₂ H T hT hV hMx) V G io q := by
  obtain ⟨h1, h2, h3, S, hS, h4⟩ := h
  have hCF : ∀ c ∈ G.C', c ∈ G.FF := fun c hc => by
    have : c ∈ (G.FF : Set G.CC) := by
      rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl hc))
    exact this
  have hA : IsAlgClosed (algebraicClosure G.FF G.CC) := IsAlgClosure.isAlgClosed G.FF
  refine ⟨h1, fun k => h2 (map_mem_constants_of_map_x_mem H.gal (enlargedPreTower₂ H T hT hV hMx) G io h1 k T.x), ?_,
    S, hS, fun σ hσ => ?_⟩
  · have key := embedding_mem_algClosed_subfield H.gal T.toPre0 G io (algebraicClosure G.FF G.CC).toSubfield hA
      (fun s => by
        rw [h1 s]
        exact (algebraicClosure G.FF G.CC).algebraMap_mem ⟨_, hCF _ ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)⟩)
      (mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield _ _ h3)) (enlargedCoordinate₂ H T hT hV hMx RatFunc.X)
    exact AbsoluteGrothendieck.W71.GaussFamilies.gh_alg_of _ _ (mem_algebraicClosure_iff.1 key)
  · obtain ⟨a1, a2⟩ := h4 σ hσ
    refine ⟨⟨le_curveStabiliser H T hT a1.1, a1.2⟩, fun z => ?_⟩
    rw [enlargedPreTower_a_of_mem_D₂ H T hT hV hMx a1.1]; exact a2 z

end
end
end AbsoluteGrothendieck.W82.En
