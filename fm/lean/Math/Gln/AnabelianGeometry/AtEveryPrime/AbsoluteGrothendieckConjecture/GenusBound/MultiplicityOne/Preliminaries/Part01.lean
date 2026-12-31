import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.TowerFormsPoints.PT in
theorem hyperplaneClassEigensectionValues_of_valuesAtZero₂_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (hY : W80.EigensectionValuesAtZeroAtEveryPrime p) : HyperplaneClassEigensectionValuesAtEveryPrime p := by
  classical
  intro X A T M z g B U io x q hAlg hOm hg0 hThetaQuotientGenerators hGrp hθ ⟨c1, c2, c3, c4⟩ k
  have hsp := algebraicFormsSpan_holds₉_atEveryPrime p h
  have hge := generatorsOpenStabiliser_holds₄_atEveryPrime p h
  have hOvK := c2.1
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hw := (hsp X A M z hAlg).1
  have hyp169 := pt_H0_le z.G U
  have hCFF : ∀ c ∈ z.G.C', c ∈ z.G.FF := fun c hc => by
    rw [← SetLike.mem_coe, z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io T.x) := by
    have h1 := pt_cntAlg_atEveryPrime h.gal h.om T z (FunctionFieldLemmas.orbitCountBound_of_functionField _ _) hw hOm hg0 io hOvK hθ
      (Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪
        Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)))
      (fun c => Subfield.subset_closure (Set.mem_union_right _ ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))
      T.x ((T.M M.V).algebraMap_mem RatFunc.X)
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c) h1
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_embedding_of_coordinate_atEveryPrime h.gal T.toPre0AtEveryPrime hV' z.G io hOvK _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField z.G U)
  have hnotC := embedding_coordinate_notMem_constants_atEveryPrime h.gal h.om T z hw hOm hg0 io hOvK hθ
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := DerivationsRegularForms.exists_primitive_element_gaussField z.G (fixedConstantsThetaField z.G U) hyp169 (B.image io) (by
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
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : ArithSemidirectProduct₂AtEveryPrime A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : ArithSemidirectProduct₂AtEveryPrime A).left := fun σ => dif_pos σ.2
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
      have h3 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (SemidirectProduct.inl (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left : ArithSemidirectProduct₂AtEveryPrime A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left ∈ T.D := by
        change SemidirectProduct.inl _ ∈ T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime h5, show (⟨_, h5⟩ : T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a
  have hov : ∀ σ : isometricAutFixing Ar.H, z.G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := fun σ =>
    ⟨σ.2.1, fun a => hres σ a, fun j => σ.2.2 _ (Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))⟩
  obtain ⟨w, hw1, hw2⟩ := hY X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, SemidirectProduct.mul_left, A.res u _ ((hE2 σ).trans (by rw [hu]))])
    (fun W hW => by
      simp only [hcc]
      exact pt_fact_atEveryPrime h.gal hge T.toPre0AtEveryPrime z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW) x (fun σ => by
      obtain ⟨e, -, -, e3, e4⟩ := c4 σ.1 (res σ) (res σ).2 (hov σ) fun b hb => σ.2.2 _ (hBH b hb)
      rw [hcc, ← pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io σ.1 e (E σ) e3 (hE3 σ)]
      exact e4) k
  refine ⟨w, hw1, fun i => (hw2 i).trans ?_⟩
  obtain ⟨hG, -⟩ := h.pt X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, SemidirectProduct.mul_left, A.res u _ ((hE2 σ).trans (by rw [hu]))])
    (fun W hW => by
      simp only [hcc]
      exact pt_fact_atEveryPrime h.gal hge T.toPre0AtEveryPrime z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW)
  obtain ⟨S1, s1, s2⟩ := c2.2.2.2
  obtain ⟨S2, s3, s4⟩ := hpt.2.2.2
  have hq := (((h.hy _ M.h z.G).2.1 _ hG).2.1 (fun δ => M.ab (q δ)) ⟨S1 ∪ S2, fun s hs =>
    (Finset.mem_union.mp hs).elim (s1 s) (s3 s), fun σ hσ => by
      obtain ⟨d1, d2⟩ := s2 σ fun s hs => hσ s (Finset.mem_union_left _ hs)
      obtain ⟨d3, d4⟩ := s4 σ fun s hs => hσ s (Finset.mem_union_right _ hs)
      simp only [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime d1.1] at d2
      simp only [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime d3.1] at d4
      have d5 := congrArg (fun e : T.E => (e : ArithSemidirectProduct₂AtEveryPrime A).left) (pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io σ.1 _ _ d2 d4)
      exact congrArg M.ab d5⟩).2
  rw [c3, hq]
  simp

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
