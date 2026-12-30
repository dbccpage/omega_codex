import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.CocycleTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Main

namespace AbsoluteGrothendieck.UniformWeights.TwistedJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly

theorem j2_all_main : AllMarkedFromHodgeTateJets p := by
  intro hJ2 hD hR hCap hW H0 F _ _ _ _ _ _ ρ g n α β x hM hJ
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hG, -, hz, hv⟩ := ProPTreeDecomposition.Top.graphOfGroupsVertexTheorem_holds p H0 F ρ g n α β x hM
  refine SenWeightsSurfaceGroups.mayerVietorisWeights_holds p H0 F ρ g n α β x hM k r z D o t a a' gv nv α' β' y hG hz fun v => ?_
  obtain ⟨H1, h, f, ρ1, hTw, hM1, hZ1, -⟩ := hv v
  refine ⟨H1, h, f, ρ1, hTw, hM1, Or.inr ?_⟩
  have hDc := (hG.1 v).1
  have : CompactSpace (D v) := isCompact_iff_compactSpace.1 hDc.isCompact
  have hH1 := hM1.1.2.1
  have hG1 := as_res_gal p ρ h hH1 hM.1
  have hMr : MarkedGaloisHypotheses p H1 F (ρ.comp (Subgroup.inclusion h)) α β x := ⟨hG1, hM.2.1, fun c => by
    obtain ⟨e, h1, h2, h3⟩ := hM.2.2 c
    exact ⟨e, h1, h2, fun σ => h3 ⟨σ, h σ.2⟩⟩⟩
  let c : Fin (nv v) := ⟨0, hM1.2.1.1⟩
  obtain ⟨f2, ρ1', c2, m2, e2, ⟨e, ec, e1, eσ⟩, -⟩ := TruncatedMagnusSeries.CuspSections₃.sectionAtConjugateCusp_holds p H1 (D v) ρ1 _ (y v) hH1 hM1.1.2.2.1
    hM1.1.2.2.2.2.1 hM1.2.2 c 1
  simp only [one_mul, inv_one, mul_one] at e1 eσ
  obtain ⟨hM2, hZ2, -⟩ := TruncatedMagnusSeries.CuspSections₃.hypothesesPassToTwist_holds p H1 (D v) ρ1 _ _ _ _ _ hM1 f2 ρ1' c2 m2 e2
  let κ : H1 → F := fun σ => (f2 σ : F) * f σ
  have cκ : Continuous κ := (continuous_subtype_val.comp c2).mul hTw.1
  have mκ : ∀ σ τ, κ (σ * τ) = κ σ * (ρ.comp (Subgroup.inclusion h)) σ (κ τ) := fun σ τ => by
    show (f2 (σ * τ) : F) * f (σ * τ) = (f2 σ : F) * f σ * ρ ⟨σ, h σ.2⟩ ((f2 τ : F) * f τ)
    rw [m2, hTw.2.1, Subgroup.coe_mul, hTw.2.2, map_mul]
    group
  let ρ3 := as_tw p (ρ.comp (Subgroup.inclusion h)) κ mκ
  have e3 : ∀ σ z, ρ3 σ z = κ σ * (ρ.comp (Subgroup.inclusion h)) σ z * (κ σ)⁻¹ := fun _ _ => rfl
  have e4 : ∀ (σ : H1) (d : D v), ((ρ1' σ d : D v) : F) = ρ3 σ d := fun σ d => by
    show _ = (f2 σ : F) * f σ * ρ ⟨σ, h σ.2⟩ d * ((f2 σ : F) * f σ)⁻¹
    rw [e2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hTw.2.2]
    group
  have hy : (y v c : F) ≠ 1 := fun h0 =>
    (CuspGroups₂.grp_cusp_max p hM1.1.1 hM1.1.2.2.1 hM1.2.1 c).1 (Subtype.ext h0)
  have hJ3 : AugmentationJetsHodgeTate p ρ3 := hJ2 H1 F _ ρ3 g n α β x κ (y v c) hMr cκ mκ e3 hy
    ⟨(D v).subtype.comp e, continuous_subtype_val.comp ec, congrArg Subtype.val e1, fun σ => by
      rw [← e4, eσ]; rfl⟩
    (as_res_j p ρ h (cJ p) (Jet.hodgeTateJets_pass_to_quotients p) hR hH1 hM.1.2.2.2.2.1 hJ)
  have hJ4 : AugmentationJetsHodgeTate p ρ1' := hD H1 F ρ3 (D v) ρ1' hH1 hG1.2.2.1 hG1.2.2.2.1
    (TruncatedMagnusSeries.CuspSections₃.sec_act_tw p _ ρ3 κ cκ e3 hG1.2.2.2.2.1) hDc hM1.1.2.2.2.1 e4 hJ3
  have hW2 := hCap hW H1 (D v) ρ1' _ _ _ _ _ hM2 (hZ2.trans hZ1) hJ4
  exact (TruncatedMagnusSeries.CuspSections₃.hypothesesPassToTwist_holds p H1 (D v) ρ1' _ _ _ _ _ hM2 (fun σ => (f2 σ)⁻¹) ρ1 c2.inv
    (fun σ τ => by rw [m2, e2, map_inv]; group) (fun σ z => by rw [e2]; group)).2.2 hW2

end
end AbsoluteGrothendieck.UniformWeights.TwistedJets
