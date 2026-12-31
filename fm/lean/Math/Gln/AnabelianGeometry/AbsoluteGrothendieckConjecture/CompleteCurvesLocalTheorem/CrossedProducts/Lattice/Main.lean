import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.HyperplanePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT in
theorem hyperplanePointGivesClass_holds₂ (h : In p) (hsp : AlgebraicFormsSpan p) (hge : GeneratorsOpenStabiliser p) : HyperplanePointGivesBlock p := by
  classical
  intro X A T M z g B U io hAlg hOm hg0 hThetaQuotientGenerators hGrp hOvK hθ
  have hV : IsOpen (M.V : Set X.F) := (exists_pair_foxDerivationMatrix₂ M).1
  have := (h.gal X A T.toPre0 M.V hV).1
  have hw := (hsp X A M z hAlg).1
  have hyp169 := pt_H0_le z.G U
  have hCFF : ∀ c ∈ z.G.C', c ∈ z.G.FF := fun c hc => by
    rw [← SetLike.mem_coe, z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io T.x) := by
    have h1 := pt_cntAlg h.gal h.om T z (FF.orbitCountBound_of_functionField _ _) hw hOm hg0 io hOvK hθ
      (Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪
        Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)))
      (fun c => Subfield.subset_closure (Set.mem_union_right _ ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))
      T.x ((T.M M.V).algebraMap_mem RatFunc.X)
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c) h1
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_of_mem_tower_field h.gal T.toPre0 hV' z.G io hOvK _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField z.G U)
  have hnotC := hyperplane_point_not_mem_constants₃ h.gal h.om T z hw hOm hg0 io hOvK hθ
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := RS.exists_primitive_element_gaussField z.G (fixedConstantsThetaField z.G U) hyp169 (B.image io) (by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
  let Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL) :=
    { io := z.G.io
      io_norm := z.G.io_norm
      memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding
      U := U
      U_open := hGrp.1
      H0 := fixedConstantsThetaField z.G U
      H0_eq := rfl
      x_alg := hx0a
      H := Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun a ha => hyp169 ha) }
  have hBH : ∀ b ∈ B, io b ∈ Ar.H := fun b hb => hSin _ (Finset.mem_image_of_mem io hb)
  have hHalg : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield Ar.H (io b) := by
    intro V' hV' b hb
    obtain ⟨q, hq0, hq, hqs⟩ := hMH0 V' hV' b hb
    exact ⟨q, hq0, fun k => Subfield.subset_closure (Set.mem_union_left _ (hq k)), hqs⟩
  have hxL : io T.x ∈ Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) := by
    let E' : IntermediateField (Qb p) T.KK :=
      ((Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0})).comap io).toIntermediateField fun s => by
        rw [Subfield.mem_comap, hOvK]
        exact Subfield.subset_closure (Set.mem_union_left _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
    have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E' :=
      IntermediateField.adjoin_le_iff.mpr fun b hb => Ar.H_le (hBH b hb)
    exact hle (hThetaQuotientGenerators.2.2.1 _ ((T.M M.V).algebraMap_mem RatFunc.X))
  obtain ⟨⟨res, hres⟩, -, -, -, hR⟩ := h.res p z.G.CC (z.G.ext hL) Ar
  obtain ⟨-, hR1, -, -, hR5, -⟩ := hR res hres
  choose E hE1 hE2 hE3 using fun σ : isometricAutFixing Ar.H => pt_lift h.gal T.toPre0 hV hThetaQuotientGenerators z.G io hOvK σ.1 (res σ) (res σ).2
    (fun a => hres σ a) fun b hb => σ.2.2 _ (hBH b hb)
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : CrossedProduct A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : CrossedProduct A).left := fun σ => dif_pos σ.2
  have hmul : ∀ σ τ, E (σ * τ) = E σ * E τ := fun σ τ => pt_lift_uniq T.toPre0 z.G io (σ * τ).1 _ _ (hE3 _) fun a => by
    rw [map_mul, RingAut.mul_apply, ← hE3, ← hE3]
    rfl
  obtain ⟨-, hP⟩ := h.pt X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.mul_left, A.co_in _ _
        (by rw [hE2 σ]; exact (res σ : padicInertiaSubgroup p).2) (by rw [hE2 τ]; exact (res τ : padicInertiaSubgroup p).2), mul_one,
        A.res u _ ((hE2 σ).trans (by rw [hu]))])
    fun W hW => by
      simp only [hcc]
      exact pt_fact h.gal hge T.toPre0 z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW
  have hmem : ∀ σ : RingAut z.G.CC, (∀ a, ‖σ a‖ = ‖a‖) → (∀ a ∈ fixedConstantsThetaField z.G U, σ a = a) → (∀ b ∈ B, σ (io b) = io b) →
      σ ∈ isometricAutFixing Ar.H := fun σ h1 h2 h3 => ⟨h1, pt_fix_closure σ _ (by
    rintro a (ha | ha)
    · exact h2 a ha
    · rw [Set.mem_singleton_iff.mp ha]
      refine pt_fix_closure σ _ ?_ x0 hyp515
      rintro s (hs | hs)
      · exact h2 s hs
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        exact h3 b hb)⟩
  have hup : ∀ s, isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) s → isAlgebraicOverSubfield z.G.FF s := fun s ⟨q, a1, a2, a3⟩ =>
    ⟨q, a1, fun k => hyp169 (a2 k), a3⟩
  have hpt : IsPt T.toPre0 M.V z.G io fun δ => cc δ.1 := by
    refine ⟨hOvK, hnotC, hup _ hx0, B.image io, fun s hs => ?_, fun σ hσ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hup _ (hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
    · have h1 := hmem σ.1 σ.2.1 (fun a ha => σ.2.2 a (hyp169 ha)) fun b hb => hσ _ (Finset.mem_image_of_mem io hb)
      have h2 := pt_res_eq Ar res hres ⟨σ.1, h1⟩ 1 fun a => by
        refine (σ.2.2 _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))).trans ?_
        exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
      have h3 : (E ⟨σ.1, h1⟩ : CrossedProduct A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl (E ⟨σ.1, h1⟩ : CrossedProduct A).left : CrossedProduct A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : CrossedProduct A).left ∈ T.D := by
        change AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl _ ∈ T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : CrossedProduct A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [tower_action_eq_act_inl₂ T.toPre0 h5, show (⟨_, h5⟩ : T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a
  obtain ⟨D, hD⟩ := ((h.hy _ M.h z.G).2.2 _ x0 F hL).1
  have hpull := form_pullback_mul_theta_eq₂ h hsp T z hAlg hOm z.G hpt hL hD hxL
  have hθ0 : ∀ k, z.G.θ k ≠ 0 := fun k h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k
  obtain ⟨x, a1, a2, a3⟩ := hP (fun h0 => by
      obtain ⟨k, hk⟩ := (((h.pnt X A T.toPre0).2 _ z.G io hOvK hnotC).2 _ x0 F hL D hxL hD).1
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
      have h1 := hpull j k
      rw [h0] at h1
      exact mul_ne_zero ((map_ne_zero io).mpr hj) hk (by simpa [GF.frm] using h1.symm))
    fun k => by
      refine mul_right_cancel₀ (hθ0 k) ?_
      rw [Finset.sum_mul, zero_mul]
      simp only [mul_assoc, hpull]
      simp only [← mul_assoc, ← Finset.sum_mul, hθ, zero_mul]
  refine ⟨x, _, a1, hpt, a2, fun σ u hu hov hB => ?_⟩
  have h1 := hmem σ hov.1 (pt_fix_H0 z.G U σ u hu hov) hB
  have h2 := pt_res_eq Ar res hres ⟨σ, h1⟩ u hov.2.1
  have h3 := a3 ⟨σ, h1⟩
  rw [h2, hcc] at h3
  exact ⟨E ⟨σ, h1⟩, hE1 _, (hE2 _).trans (by rw [h2]), hE3 ⟨σ, h1⟩, h3⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY
end
