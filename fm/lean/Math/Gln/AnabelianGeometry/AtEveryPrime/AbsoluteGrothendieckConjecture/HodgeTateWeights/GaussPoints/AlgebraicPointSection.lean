import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.AlgebraicPointSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.LiftFiniteDependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TowerFormsPoints.PT

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem section_of_algebraic_point_atEveryPrime : Sct_Cut_atEveryPrime p := by
  classical
  intro X A C n G io U0 hU0 hio hAlg
  have hg := R.r_Gal_atEveryPrime p
  have hV : IsOpen (C.V : Set X.F) := C.V_open
  obtain ⟨B, U1, -, hThetaQuotientGenerators⟩ := dep_gens_atEveryPrime hg C.T.toPre0AtEveryPrime C.V ∅ hV (by simp)
  set U : Subgroup (padicInertiaSubgroup p) := U1 ⊓ U0 ⊓ X.H0 with hUdef
  have hUo : IsOpen (U : Set (padicInertiaSubgroup p)) := by
    rw [hUdef, Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hThetaQuotientGenerators.1.inter hU0).inter X.H0_open
  have hU1 : ∀ u ∈ U, u ∈ U1 := fun u hu => (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hu).1).1
  have hU0' : U ≤ U0 := fun u hu => (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hu).1).2
  have hUH : U ≤ X.H0 := fun u hu => (Subgroup.mem_inf.mp hu).2
  have hyp169 := pt_H0_le G U
  have hCFF : ∀ c ∈ G.C', c ∈ G.FF := fun c hc => by
    rw [← SetLike.mem_coe, G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField G U) (io C.T.x) := by
    obtain ⟨q, hq0, hq, hqs⟩ := hAlg
    have hle : Subfield.closure (Set.range (fun s : Qb p => G.io (algebraMap (Qb p) ℂ_[p] s)) ∪ Set.range G.θ) ≤
        Subfield.closure ((fixedConstantsThetaField G U : Set G.CC) ∪ Set.range fun c : Qb p => G.io (algebraMap (Qb p) ℂ_[p] c)) := by
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · exact fun s hs => Subfield.subset_closure (Set.mem_union_right _ hs)
      · rintro _ ⟨k, rfl⟩
        exact Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 G U k))
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField G U c) ⟨q, hq0, fun k => hle (hq k), hqs⟩
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ C.T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_of_mem_fixed_field_atEveryPrime hg C.T.toPre0AtEveryPrime hV' G io hio _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField G U)
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := TowerFormsPoints.DerivationsRegularForms.exists_primitive_element_gaussField G (fixedConstantsThetaField G U) hyp169 (B.image io) (by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact hMH0 C.V hV b (hThetaQuotientGenerators.2.1 b hb))
  let Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL) :=
    { io := G.io
      io_norm := G.io_norm
      memIffMemRangeEmbedding := G.memIffMemRangeEmbedding
      U := U
      U_open := hUo
      H0 := fixedConstantsThetaField G U
      H0_eq := rfl
      x_alg := hx0a
      H := Subfield.closure ((fixedConstantsThetaField G U : Set G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun a ha => hyp169 ha) }
  have hBH : ∀ b ∈ B, io b ∈ Ar.H := fun b hb => hSin _ (Finset.mem_image_of_mem io hb)
  have hHalg : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ C.T.M V', isAlgebraicOverSubfield Ar.H (io b) := by
    intro V' hV' b hb
    obtain ⟨q, hq0, hq, hqs⟩ := hMH0 V' hV' b hb
    exact ⟨q, hq0, fun k => Subfield.subset_closure (Set.mem_union_left _ (hq k)), hqs⟩
  obtain ⟨⟨res, hres⟩, -, -, -, hR⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) Ar
  obtain ⟨-, -, -, -, hR5, -⟩ := hR res hres
  choose E hE1 hE2 hE3 using fun σ : isometricAutFixing Ar.H => dep_lift_atEveryPrime hg C.T.toPre0AtEveryPrime hV hThetaQuotientGenerators G io hio σ.1 (res σ)
    (hU1 _ (res σ).2) (fun a => hres σ a) fun b hb => σ.2.2 _ (hBH b hb)
  let cc : RingAut G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : R.ArithmeticSemidirectProductAtEveryPrime A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : R.ArithmeticSemidirectProductAtEveryPrime A).left := fun σ => dif_pos σ.2
  have hmul : ∀ σ τ, E (σ * τ) = E σ * E τ := fun σ τ =>
    dep_lift_uniq_atEveryPrime C.T.toPre0AtEveryPrime G io (σ * τ).1 _ _ (hE3 _) fun a => by
      rw [map_mul, RingAut.mul_apply, ← hE3, ← hE3]
      rfl
  have hmem : ∀ σ : RingAut G.CC, (∀ a, ‖σ a‖ = ‖a‖) → (∀ a ∈ fixedConstantsThetaField G U, σ a = a) →
      (∀ b ∈ B, σ (io b) = io b) → σ ∈ isometricAutFixing Ar.H := fun σ h1 h2 h3 => ⟨h1, pt_fix_closure σ _ (by
    rintro a (ha | ha)
    · exact h2 a ha
    · rw [Set.mem_singleton_iff.mp ha]
      refine pt_fix_closure σ _ ?_ x0 hyp515
      rintro s (hs | hs)
      · exact h2 s hs
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        exact h3 b hb)⟩
  have hup : ∀ s, isAlgebraicOverSubfield (fixedConstantsThetaField G U) s → isAlgebraicOverSubfield G.FF s := fun s ⟨q, a1, a2, a3⟩ =>
    ⟨q, a1, fun k => hyp169 (a2 k), a3⟩
  refine ⟨_, x0, F, hL, Ar, res, cc, rfl, hres, hU0', fun σ => hcc σ ▸ hE1 σ, ?_, ?_, ?_⟩
  · intro σ τ u hu
    rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, SemidirectProduct.mul_left,
      A.res u _ ((hE2 σ).trans (by rw [hu]))]
  · intro W hW
    simp only [hcc]
    exact dep_fact_atEveryPrime hg C.T.toPre0AtEveryPrime G io hio _ Ar rfl res hres hR5 hUH hHalg E hE2 hE3 W hW
  · refine ⟨B.image io, fun s hs => ?_, fun σ hσ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hup _ (hMH0 C.V hV b (hThetaQuotientGenerators.2.1 b hb))
    · have h1 := hmem σ.1 σ.2.1 (fun a ha => σ.2.2 a (hyp169 ha)) fun b hb =>
        hσ _ (Finset.mem_image_of_mem io hb)
      have h2 := pt_res_eq Ar res hres ⟨σ.1, h1⟩ 1 fun a => by
        refine (σ.2.2 _ (hCFF _ ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))).trans ?_
        exact congrArg G.io (one_smul (padicAbsGaloisGroup p) a).symm
      have h3 : (E ⟨σ.1, h1⟩ : R.ArithmeticSemidirectProductAtEveryPrime A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (SemidirectProduct.inl (E ⟨σ.1, h1⟩ : R.ArithmeticSemidirectProductAtEveryPrime A).left : R.ArithmeticSemidirectProductAtEveryPrime A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : R.ArithmeticSemidirectProductAtEveryPrime A).left ∈ C.T.D := by
        change SemidirectProduct.inl _ ∈ C.T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : R.ArithmeticSemidirectProductAtEveryPrime A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [dep_a_atEveryPrime C.T.toPre0AtEveryPrime h5, show (⟨_, h5⟩ : C.T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
