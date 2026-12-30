import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Corollaries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.ImageDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.Theorems


section

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCorollaries.Corollaries₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.L1 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.PT in
theorem hyperplaneClassEigensectionValues_of_valuesAtZero_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (hY : W80.EigensectionValuesAtZeroAtEveryPrime p) : HyperplaneClassEigensectionValuesAtEveryPrime p := by
  classical
  intro X A T M z g B U io x q hAlg hOm hg0 hThetaQuotientGenerators hGrp hθ ⟨c1, c2, c3, c4⟩ k
  have hsp := algebraicFormsSpan_holds₈_atEveryPrime p h
  have hge := generatorsOpenStabiliser_holds₃_atEveryPrime p h
  have hOvK := c2.1
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hw := (hsp X A M z hAlg).1
  have hyp169 := pt_H0_le z.G U
  have hCFF : ∀ c ∈ z.G.C', c ∈ z.G.FF := fun c hc => by
    rw [← SetLike.mem_coe, z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io T.x) := by
    have h1 := pt_cntAlg_atEveryPrime h.gal h.om T z (FF.orbitCountBound_of_functionField _ _) hw hOm hg0 io hOvK hθ
      (Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪
        Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)))
      (fun c => Subfield.subset_closure (Set.mem_union_right _ ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))
      T.x ((T.M M.V).algebraMap_mem RatFunc.X)
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c) h1
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_of_mem_fixedField_atEveryPrime h.gal T.toPre0AtEveryPrime hV' z.G io hOvK _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField z.G U)
  have hnotC := hyperplane_point_coordinate_not_constant_atEveryPrime h.gal h.om T z hw hOm hg0 io hOvK hθ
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
  choose E hE1 hE2 hE3 using fun σ : isometricAutFixing Ar.H => pt_lift_atEveryPrime h.gal T.toPre0AtEveryPrime hV hThetaQuotientGenerators z.G io hOvK σ.1 (res σ) (res σ).2
    (fun a => hres σ a) fun b hb => σ.2.2 _ (hBH b hb)
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : CrossedProductGroupAtEveryPrime A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : CrossedProductGroupAtEveryPrime A).left := fun σ => dif_pos σ.2
  have hmul : ∀ σ τ, E (σ * τ) = E σ * E τ := fun σ τ => pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io (σ * τ).1 _ _ (hE3 _) fun a => by
    rw [map_mul, RingAut.mul_apply, ← hE3, ← hE3]
    rfl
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
  have hpt : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io fun δ => cc δ.1 := by
    refine ⟨hOvK, hnotC, hup _ hx0, B.image io, fun s hs => ?_, fun σ hσ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hup _ (hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
    · have h1 := hmem σ.1 σ.2.1 (fun a ha => σ.2.2 a (hyp169 ha)) fun b hb => hσ _ (Finset.mem_image_of_mem io hb)
      have h2 := pt_res_eq Ar res hres ⟨σ.1, h1⟩ 1 fun a => by
        refine (σ.2.2 _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))).trans ?_
        exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
      have h3 : (E ⟨σ.1, h1⟩ : CrossedProductGroupAtEveryPrime A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (E ⟨σ.1, h1⟩ : CrossedProductGroupAtEveryPrime A).left : CrossedProductGroupAtEveryPrime A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : CrossedProductGroupAtEveryPrime A).left ∈ T.D := by
        change CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : CrossedProductGroupAtEveryPrime A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T.toPre0AtEveryPrime h5, show (⟨_, h5⟩ : T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a
  have hov : ∀ σ : isometricAutFixing Ar.H, z.G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := fun σ =>
    ⟨σ.2.1, fun a => hres σ a, fun j => σ.2.2 _ (Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))⟩
  obtain ⟨w, hw1, hw2⟩ := hY X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, CrossedProductTowers.CrossedProductGroupAtEveryPrime.mul_left, A.co_in _ _
        (by rw [hE2 σ]; exact (res σ : padicInertiaSubgroup p).2) (by rw [hE2 τ]; exact (res τ : padicInertiaSubgroup p).2), mul_one,
        A.res u _ ((hE2 σ).trans (by rw [hu]))])
    (fun W hW => by
      simp only [hcc]
      exact pt_fact_atEveryPrime h.gal hge T.toPre0AtEveryPrime z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW) x (fun σ => by
      obtain ⟨e, -, -, e3, e4⟩ := c4 σ.1 (res σ) (res σ).2 (hov σ) fun b hb => σ.2.2 _ (hBH b hb)
      rw [hcc, ← pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io σ.1 e (E σ) e3 (hE3 σ)]
      exact e4) k
  refine ⟨w, hw1, fun i => (hw2 i).trans ?_⟩
  obtain ⟨hG, -⟩ := h.pt X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, CrossedProductTowers.CrossedProductGroupAtEveryPrime.mul_left, A.co_in _ _
        (by rw [hE2 σ]; exact (res σ : padicInertiaSubgroup p).2) (by rw [hE2 τ]; exact (res τ : padicInertiaSubgroup p).2), mul_one,
        A.res u _ ((hE2 σ).trans (by rw [hu]))])
    (fun W hW => by
      simp only [hcc]
      exact pt_fact_atEveryPrime h.gal hge T.toPre0AtEveryPrime z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW)
  obtain ⟨S1, s1, s2⟩ := c2.2.2.2
  obtain ⟨S2, s3, s4⟩ := hpt.2.2.2
  have hq := (((h.hy _ M.h z.G).2.1 _ hG).2.1 (fun δ => M.ab (q δ)) ⟨S1 ∪ S2, fun s hs =>
    (Finset.mem_union.mp hs).elim (s1 s) (s3 s), fun σ hσ => by
      obtain ⟨d1, d2⟩ := s2 σ fun s hs => hσ s (Finset.mem_union_left _ hs)
      obtain ⟨d3, d4⟩ := s4 σ fun s hs => hσ s (Finset.mem_union_right _ hs)
      simp only [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T.toPre0AtEveryPrime d1.1] at d2
      simp only [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T.toPre0AtEveryPrime d3.1] at d4
      have d5 := congrArg (fun e : T.E => (e : CrossedProductGroupAtEveryPrime A).left) (pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io σ.1 _ _ d2 d4)
      exact congrArg M.ab d5⟩).2
  rw [c3, hq]
  simp

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCorollaries.Corollaries₂

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCorollaries.Corollaries₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.L1 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Multiplicative in
theorem cuspClassesMultiplicityOne_of_in_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) : CuspClassesMultiplicityOneAtEveryPrime p := by
  classical
  have htw := twistedConjugationAction_holds₅_atEveryPrime p h
  have hper := perfectnessStatement_holds₂_atEveryPrime p h
  intro X A c0 c t hat hI
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨N0, hN0, hcap⟩ := h.cap X A c0 c t hat hI
  refine ⟨N0, hN0, fun U hU hUN => ?_⟩
  obtain ⟨⟨y, hy⟩, hcap'⟩ := hcap _ hU hUN
  obtain ⟨Y, A', π, hc, hn3, -⟩ := hcap' y hy
  obtain ⟨M', z', hf', hl', hz', hdist⟩ := exists_level_separating_by_modPowerKernel_atEveryPrime h hper Y A' (by omega)
  obtain ⟨act, cc, up, U', hP', hF', hB', hcz, hG⟩ := (((h.ex.2.2.2 Y).2.2 M').2.2.2.2 z').2
  obtain ⟨q, f, b, hV, hb, hb1, hb2, hf0, hfU, hfu⟩ := h.bas X Y A A' U c t y π hy hc M'.V (CU.cappingPreimageAtEveryPrime hc M'.V) M'.R M'.b
    M'.ex.1 (fun _ => Iff.rfl) M'.ex.2.1
  have hP := pair_cappingPreimage_atEveryPrime hc hP'
  obtain ⟨D, U1, hF, hGal⟩ := X.good _ _ hV _ 0 b Fin.elim0 ⟨le_rfl, hb, fun k => k.elim0, fun _ a a' => (a' a).elim⟩
    _ act _ hP hP.2.1
  obtain ⟨H1, T, n1, c', hS⟩ := h.o1 p hp _ _ act cc up hB'.1 _ _ U1 hGal
  have hB : Bare p M'.d M'.e (M'.R + (q + 1)) act cc up U1 T := ⟨hB'.1, act.G, H1, n1, c', hGal, hS⟩
  let M : ModAtEveryPrime X := ⟨CU.cappingPreimageAtEveryPrime hc M'.V, M'.d, M'.e, M'.R + (q + 1), b, fun v => M'.ab (π v), D, T,
    hV, hb, act, cc, up, U1, hP, hF, hB⟩
  obtain ⟨U0, hU0, halg⟩ := forms_cappingPreimage_cyclotomic_equivariant_atEveryPrime hc z' hz'
  have hwc : ∀ j, ContinuousOn (fun v => form (z'.c j) (M.ab v)) M.V := fun j =>
    (continuous_form₂ _).comp_continuousOn (continuousOn_pi.mpr (CU.isHom_ab_apply₅_atEveryPrime M · |>.1))
  have hwa : ∀ j, ∀ v ∈ M.V, ∀ w ∈ M.V, form (z'.c j) (M.ab (v * w)) = form (z'.c j) (M.ab v) + form (z'.c j) (M.ab w) :=
    fun j v hv w hw => by rw [CU.ab_mul₃_atEveryPrime M hv hw, form_apply_add]
  let z : PtAtEveryPrime M := ⟨z'.c, fun j => CU.mem_weight_one_homs_restrict_subtype_atEveryPrime A (w := fun v => form (z'.c j) (M.ab v))
    ⟨hwc j, hwa j, U0, hU0, fun u hu v hv => ⟨(halg u hu v hv).1, (halg u hu v hv).2 j⟩⟩, z'.c_ind, z'.G⟩
  have hconj : ∀ g ∈ U, g * y * g⁻¹ ∈ M.V ∧ M.ab (g * y * g⁻¹) = 0 := fun g hg => by
    obtain ⟨a1, a2⟩ := capping_map_eq_one_of_mem_conj_cusp_group_atEveryPrime hc hg (self_cyc _)
    exact ⟨⟨a1, a2 ▸ M'.V.one_mem⟩, by
      change M'.ab (π _) = 0
      rw [a2]; exact CU.ab_one_eq_zero hP'.2.2.1⟩
  have hyk : ∀ k, Cyc (f k * y * (f k)⁻¹) = Cyc (f k * t * X.x c * (f k * t)⁻¹) ⊓ U := fun k => by
    ext d
    have e1 : f k * t * X.x c * (f k * t)⁻¹ = f k * (t * X.x c * t⁻¹) * (f k)⁻¹ := by group
    rw [e1, Subgroup.mem_inf, cyc_conj_iff, cyc_conj_iff, hy, Subgroup.mem_inf,
      U.mul_mem_cancel_right (hfU k), U.mul_mem_cancel_left (U.inv_mem (hfU k))]
  choose e H hec he1 hH hHle hex huq hal using fun k => image_derivation_cocycle_atEveryPrime h X c (f k * t) _ U M.V act.G (hyk k) hU
    (fun v hv => hv.1) (hconj _ (hfU k)).1 hV act.G_open hP.1 hP.2.1
  choose a ha using fun k j => hal k _ (hwc j) (hwa j) (by rw [(hconj _ (hfU k)).2]; simp [form])
    fun σ hσ v hv => by
      change form _ (M'.ab (π _)) = _
      rw [(CU.capping_map_inertia_equivariant_atEveryPrime hc σ ⟨σ, hP'.1 hσ⟩ rfl hv.1).2]
      exact hG.2.2.2 ⟨σ, hP'.1 hσ⟩ hσ _ hv.2 j
  have hHo : IsOpen ((⨅ k, H k : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hH
  have hHk : ∀ k, ⨅ k, H k ≤ H k := fun k => iInf_le _ k
  have hHG : ⨅ k, H k ≤ act.G := (hHk 0).trans (hHle 0)
  have hch : ∀ k (σ : padicInertiaSubgroup p), ∃ g, ∀ hσ : σ ∈ ⨅ k, H k, g ∈ M.V ∧ X.ρ ⟨σ, hP.1 (hHG hσ)⟩ (f k * y * (f k)⁻¹) =
      g * e k (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ := fun k σ => by
    by_cases hσ : σ ∈ ⨅ k, H k
    · obtain ⟨g, a1⟩ := hex k ⟨σ, hP.1 (hHG hσ)⟩ (hHk k hσ)
      exact ⟨g, fun _ => a1⟩
    · exact ⟨1, fun a1 => (hσ a1).elim⟩
  choose g hg using hch
  have hD : ∀ r, D (b r) = Pi.single r 1 := hF.2.1
  let Φ : Matrix (Fin M'.R) (Fin (M'.R + (q + 1))) (padicIntMvPowerSeries p M'.h) :=
    Matrix.of fun i j => if j = Fin.castAdd _ i then 1 else 0
  have hΦ : ∀ v, Φ.mulVec v = fun i => v (Fin.castAdd _ i) := fun v => funext fun i => by
    simp [Φ, Matrix.mulVec, dotProduct]
  have hβ : z'.β = beta p z'.G.io (fun j => z'.G.θ (Function.Embedding.refl _ j)) cc := funext fun a => by
    simp only [GaussPoint₂AtEveryPrime.β, beta, hcz]
    rfl
  have hadd := h.add hp M'.d M'.e (M'.R + (q + 1)) M'.R (q + 1) act cc up U1 T U' M'.T hB hB' _ Φ
    (fun k => Pi.single (Fin.natAdd M'.R k) 1) (fun k σ => M.ab (g k σ)) a hHo
    (fun σ hσ v => by
      rw [hΦ, hΦ]
      exact funext fun i => foxDerivationMatrix_of_capping_atEveryPrime hc hP' hF' hb hb1 (fun k => by
        rw [hb2]; exact (capping_map_eq_one_of_mem_conj_cusp_group_atEveryPrime hc (hfU k) (self_cyc _)).2) hF σ (hHG hσ) v i)
    (fun v => ⟨Fin.append v 0, by rw [hΦ]; exact funext fun i => Fin.append_left _ _ i⟩)
    (by
      have := (Pi.basisFun (padicIntMvPowerSeries p M'.h) (Fin (M'.R + (q + 1)))).linearIndependent.comp _
        (Fin.natAdd_injective (q + 1) M'.R)
      have e : (Pi.basisFun (padicIntMvPowerSeries p M'.h) (Fin (M'.R + (q + 1)))) ∘ Fin.natAdd M'.R =
          fun k : Fin (q + 1) => Pi.single (Fin.natAdd M'.R k) 1 := funext fun k => by simp
      rw [e] at this
      exact this)
    (fun v => by
      rw [hΦ]
      constructor
      · intro h0
        rw [← Finset.univ_sum_single v, Fin.sum_univ_add]
        refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun k _ => ?_)
        · rw [congrFun h0 i]; simp
        · have : (Pi.single (Fin.natAdd M'.R k) (v (Fin.natAdd M'.R k)) : Fin (M'.R + (q + 1)) → padicIntMvPowerSeries p M'.h) =
              v (Fin.natAdd M'.R k) • Pi.single (Fin.natAdd M'.R k) 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · intro h0
        funext i
        refine Submodule.span_induction (p := fun w _ => w (Fin.castAdd _ i) = 0) ?_ rfl
          (fun _ _ _ _ a1 a2 => by rw [Pi.add_apply, a1, a2, add_zero])
          (fun _ _ _ a1 => by rw [Pi.smul_apply, a1, smul_zero]) h0
        rintro _ ⟨k, rfl⟩
        exact Pi.single_eq_of_ne (fun h => by
          have := congrArg Fin.val h
          simp at this
          omega) _)
    (fun k σ hσ => ⟨by
      have h1 := hF.2.2.2.2 ⟨σ, hP.1 (hHG hσ)⟩ (hHG hσ) _ (hconj _ (hfU k)).1
      have h2 := CU.foxDerivative_conj_padicPow hV hP.2.2.1 hF.1 hF.2.2.2.1 (e k) (hec k) (he1 k ▸ (hconj _ (hfU k)).1)
        (he1 k ▸ (hconj _ (hfU k)).2) (inertiaCyclotomicCharVal p σ) (hg k σ hσ).1
      rw [(hg k σ hσ).2, h2, he1, ← hb2, hD] at h1
      exact h1.symm, fun j => by
      rw [hcz]
      exact ha k j ⟨σ, _⟩ (hHk k hσ) _ (hg k σ hσ).1 (hg k σ hσ).2⟩)
    _ z'.G (Function.Embedding.refl _) z'.β hβ
  have hdis : ∀ k i, Eqv z'.β (∑ j, z'.G.θ j * z'.G.io (a k j)) (∑ j, z'.G.θ j * z'.G.io (a i j)) → k = i := by
    rintro k i ⟨b0, hb0⟩
    have h1 : ∀ j, a i j = a k j + form (z'.c j) b0 := fun j => by
      have h2 := Fintype.linearIndependent_iff.1 (algebraicIndependent_theta_over_constants (k := ℂ_[p]) z'.G fun s =>
        (z'.G.memIffMemRangeEmbedding _).mpr ⟨s, rfl⟩).linearIndependent (fun j => a i j - (a k j + form (z'.c j) b0)) (by
          rw [← sub_eq_zero, GaussPoint₂AtEveryPrime.β, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hb0
          refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hb0
          change z'.G.io _ * _ = _
          rw [map_sub, map_add]
          ring) j
      exact sub_eq_zero.mp h2
    have hfU' : f k * (f i)⁻¹ ∈ U := U.mul_mem (hfU k) (U.inv_mem (hfU i))
    have hki : f k * y * (f k)⁻¹ = f k * (f i)⁻¹ * (f i * y * (f i)⁻¹) * (f k * (f i)⁻¹)⁻¹ := by group
    have h3 : π (f k * (f i)⁻¹) ∈ M'.V := by
      by_contra h4
      obtain ⟨M0, k0, W, -, -, a3, a4, a5, a6⟩ := hdist _ h4
      refine a6 (mem_subgroup_of_forms_coboundary_atEveryPrime h htw z' hf' a3 a4 a5 (H := ⨅ k, H k)
        ⟨hHo, hHG.trans hG.2.1, fun σ hσ => hG.2.2.1 σ (hHG hσ), fun u hu => hG.2.2.2 u (hHG hu)⟩
        (a i) (a k) b0 h1 fun σ hσ => ?_)
      obtain ⟨b1, b2⟩ := hg i σ hσ
      obtain ⟨b3, b4⟩ := hg k σ hσ
      refine ⟨_, b1.2, _, b3.2, ?_, fun j => ⟨ha i j ⟨σ, _⟩ (hHk i hσ) _ b1 b2, ha k j ⟨σ, _⟩ (hHk k hσ) _ b3 b4⟩⟩
      obtain ⟨e', c1, c2, c3, c4, -⟩ := eventually_conjugator_mem_nhds_mul_cusp_group_atEveryPrime h X c (f k * t) _ U (hyk k) hU
      have c5 := CuspGroups₂.padicInt_hom_ext_one p (e k) e' (hec k) c1 ((he1 k).trans c2.symm)
      have c6 := CuspGroups₂.padicInt_hom_ext_one p (e k) ((MulAut.conj (f k * (f i)⁻¹)).toMonoidHom.comp (e i)) (hec k)
        ((continuous_const.mul (hec i)).mul continuous_const) (by
          change _ = f k * (f i)⁻¹ * e i (ofAdd 1) * (f k * (f i)⁻¹)⁻¹
          rw [he1, he1, hki]) (ofAdd (inertiaCyclotomicCharVal p σ))
      change _ = f k * (f i)⁻¹ * e i _ * (f k * (f i)⁻¹)⁻¹ at c6
      obtain ⟨d1, d2⟩ := CU.capping_map_inertia_equivariant_atEveryPrime hc ⟨σ, hP.1 (hHG hσ)⟩ σ rfl hfU'
      rw [hki, map_mul, map_mul _ _ (f i * y * (f i)⁻¹), map_inv, b2] at b4
      generalize X.ρ ⟨σ, hP.1 (hHG hσ)⟩ (f k * (f i)⁻¹) = s at b4 d1 d2
      clear hki h4 a5 a6
      generalize f k * (f i)⁻¹ = γ at *
      have hd : (g k σ)⁻¹ * s * g i σ * γ⁻¹ ∈ U :=
        U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem b3.1) d1) b1.1) (U.inv_mem hfU')
      have c7 := c3 σ ((g k σ)⁻¹ * s * g i σ * γ⁻¹) (by
        have c8 : (g k σ)⁻¹ * s * g i σ * γ⁻¹ * e' (ofAdd (inertiaCyclotomicCharVal p σ)) * ((g k σ)⁻¹ * s * g i σ * γ⁻¹)⁻¹ =
            (g k σ)⁻¹ * (s * (g i σ * e i (ofAdd (inertiaCyclotomicCharVal p σ)) * (g i σ)⁻¹) * s⁻¹) * g k σ := by
          rw [← c5, c6]
          group
        rw [c8, b4, c5]
        simpa [mul_assoc] using c4 _)
      have c9 := (capping_map_eq_one_of_mem_conj_cusp_group_atEveryPrime hc (hfU k) ((hyk k).symm ▸ Subgroup.mem_inf.mpr ⟨c7, hd⟩)).2
      have c10 : s * g i σ = g k σ * ((g k σ)⁻¹ * s * g i σ * γ⁻¹) * γ := by group
      rw [← d2, ← hc.2.2.2.1 _ d1 _ b1.1, c10, hc.2.2.2.1 _ (U.mul_mem b3.1 hd) _ hfU', hc.2.2.2.1 _ b3.1 _ hd, c9,
        mul_one]
    exact (hfu (f k) (hfU k)).unique (by rw [mul_inv_cancel]; exact one_mem _) ⟨hfU', h3⟩
  have hm : ∀ x : z'.G.CC, z.m x = z'.m x +
      (Finset.univ.filter fun i => Eqv z'.β (∑ j, z'.G.θ j * z'.G.io (a i j)) x).card := fun x => by
    have e1 := ((h.cl X M z).2.2.2.2.2.2.1 x).2.2.1
    have e2 := ((h.cl Y M' z').2.2.2.2.2.2.1 x).2.2.1
    have e3 : z.m x + _ = (z'.m x + _) + _ := e1.symm.trans ((hadd x).trans (congrArg (· + _) e2))
    have e4 : (if Eqv z.β 0 x then 1 else 0 : ℕ) = if Eqv z'.β 0 x then 1 else 0 := rfl
    rw [e4] at e3
    simp only [Function.Embedding.refl_apply] at e3
    omega
  have hy1 : f 0 * y * (f 0)⁻¹ = y := by rw [hf0]; group
  refine ⟨y, M, z, q, f, a, ⨅ k, H k, fun v hv => hv.1, hy1 ▸ (hconj _ (hfU 0)).1, hy, ⟨U0, hU0, halg⟩, hconj,
    fun w hw h0 v hv hab => ?_, hf0, hfU, hfu, hHo, fun i => ⟨?_, fun σ hσ v hv h1 j => ?_⟩, hdis, fun x hx h0 => ?_⟩
  · obtain ⟨w', a1, a2⟩ := weight_one_descends_to_capping_atEveryPrime hc w hw h0
    obtain ⟨U2, b1, b2⟩ := hz'
    obtain ⟨c1, c2, U3, c3, c4⟩ := a1
    rw [a2 v hv.1]
    exact (hf' ⟨π v, hv.2⟩).mp hab _ (CU.mem_weight_one_homs_restrict_subtype_atEveryPrime A' (w := w') ⟨c1.mono fun _ _ => trivial,
      fun a _ b _ => c2 a trivial b trivial, U2 ⊓ U3, b1.inter c3,
      fun u hu a ha => ⟨(b2 u hu.1 a ha).1, (c4 u hu.2 a trivial).2⟩⟩)
  · refine (hm (∑ j, z'.G.θ j * z'.G.io (a i j))).trans ?_
    rw [multiplicity_eq_zero_of_gaussField_atEveryPrime h z' hl', zero_add, Finset.card_eq_one]
    exact ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by
      simp [GaussPoint₂AtEveryPrime.β, form]⟩, fun k hk => hdis k i (Finset.mem_filter.mp hk).2⟩⟩
  · obtain ⟨s, b1, b2⟩ := hex i σ (hHk i hσ)
    have b3 := huq i σ s v (hHk i hσ) b1 hv b2 h1
    have b4 : M.ab (v * s) = 0 := by
      change M'.ab (π _) = 0
      rw [(capping_map_eq_one_of_mem_conj_cusp_group_atEveryPrime hc (hfU i) b3).2]
      exact CU.ab_one_eq_zero hP'.2.2.1
    have b5 := hwa j v hv s b1
    have b6 := ha i j σ (hHk i hσ) s b1 b2
    have b7 : form (z'.c j) (0 : M.B) = 0 := by simp [form]
    rw [b4, b7] at b5
    change form (z'.c j) (M.ab v) = _
    linear_combination -b5 - b6

  · have h1 : z'.m x = 0 := by
      by_contra h2
      exact hl' x (Nat.pos_of_ne_zero h2) h0
    have h2 : 0 < z.m x := hx
    rw [hm, h1, zero_add, Finset.card_pos] at h2
    obtain ⟨i, hi⟩ := h2
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCorollaries.Corollaries₂

end
