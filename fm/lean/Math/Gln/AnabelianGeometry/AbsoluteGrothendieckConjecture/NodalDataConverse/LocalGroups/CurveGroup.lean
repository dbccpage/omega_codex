import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.TowerGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.CuspUnitPowers

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lc_loc (hI : In p) (hC : SmoothCurveNoNode.CurveGroupIsMarkedExtension p) : Loc_Cut p := by
  classical
  intro hR hp Γ J X g m ev h ε hΓ hX hm h3 hε
  let S : Finset (Place (Qb p) X.M) := Finset.univ.image fun c : Fin m => X.b (ev c)
  have hS : ∀ V : Place (Qb p) X.M, V ∈ S ↔ ∃ c : Fin m, X.b (ev c) = V := fun V => by simp [S]
  obtain ⟨B, _, _, _, _, _, _, pr, π, Φ, hc, hs, hG, hP⟩ := lc_tower hI X ev hΓ hX hε S hS
  obtain ⟨hg, hb, ha, ho⟩ := hX
  have : CharZero X.M := charZero_of_injective_algebraMap (algebraMap (Qb p) X.M).injective
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_const).isCompact
  have hnu : ∀ c : Fin m, ∃ γ : GaM X.M, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (X.b (ev c)) γ := fun c => by
    obtain ⟨O, hO⟩ := (hI.pow (Qb p) X.M (AlgebraicClosure X.M) ε (X.b (ev c)) hε).1
    obtain ⟨γ, hγ⟩ := ((hI.grp (Qb p) X.M (AlgebraicClosure X.M) S).2.2 pr.ker π hG).2 ε hε _ O hO
    exact ⟨γ, O, hγ⟩
  choose γ0 hγ0 using hnu
  have hE : CrossedProductExtension.IsCurveE p pr.ker.subtype pr (fun c => π (γ0 c)) g := by
    refine ⟨X.M, _, _, inferInstance, _, inferInstance, fun c => X.b (ev c), S, π, X.a, ε, Φ, hg,
      hb.comp ev.injective, hS, hG.1, hG.2.1, fun γ => (hG.2.2 γ).trans (unramified_elements_iff S γ).symm,
      fun σ => ⟨(ha σ).1, fun c => (ha σ).2 _⟩, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
      fun T hT => hP.2.2.2.2 T fun z hz => hT z fun σ => ?_, hε, fun c => ?_⟩
    · obtain ⟨e, rfl⟩ := hs σ
      exact hz e
    · obtain ⟨O, hO⟩ := hγ0 c
      exact ⟨O, γ0 c, hO.1.1, hO.1.2, IsConj.refl _, hO.2⟩
  obtain ⟨hPP, ⟨α, β, x', hx', hM⟩, hME, hW, hN⟩ := hC hp Γ B pr g m _ hΓ hc hs hm h3 hE
  obtain ⟨α', β', y, hM', hy⟩ := hR pr.ker g m α β x' h⁻¹ hPP hM
  have hyx : ∀ c : Fin m, ∃ w s : pr.ker, IsPadicPower₄ p (π (γ0 c)) (h⁻¹ : ℤ_[p]ˣ) w ∧ y c = s * w * s⁻¹ := fun c => by
    obtain ⟨w, hw, hwy⟩ := hy c
    obtain ⟨t, ht⟩ := isConj_iff.1 (hx' c).symm
    obtain ⟨r, hr⟩ := isConj_iff.1 hwy
    refine ⟨t * w * t⁻¹, r * t⁻¹, ht ▸ padicPower_conj t hw, ?_⟩
    rw [← hr]
    group
  have hev : (fun j : Fin m => y (ev.symm (ev j))) = y := funext fun j => by rw [Equiv.symm_apply_apply]
  refine ⟨B, _, _, ‹_›, ‹_›, ‹_›, ‹_›, pr, ⟨X.M, X.b, S, π, X.a.comp pr, Φ⟩, fun c => y (ev.symm c), α', β',
    RingEquiv.refl _, ⟨⟨hg, hb, fun V => (hS V).trans
      (ev.surjective.exists (p := fun c => X.b c = V)).symm, hG, fun e => ha (pr e), hP.1, hP.2.1, hP.2.2.1,
      hP.2.2.2.1, hP.2.2.2.2, fun c => ?_⟩, ?_, ?_⟩, fun s => rfl, fun e z => rfl, fun c z => Iff.rfl⟩
  · obtain ⟨j, rfl⟩ := ev.surjective c
    obtain ⟨w, s, hw, hs⟩ := hyx j
    have h1 := padicPower_conj s (padicPower_symm hw)
    rw [inv_inv, ← hs] at h1
    refine ⟨γ0 j, s * π (γ0 j) * s⁻¹, hγ0 j, ?_, isConj_iff.2 ⟨s, rfl⟩⟩
    simpa only [Equiv.symm_apply_apply] using h1
  · rw [hev]
    exact ⟨hΓ, hc, hs, hPP, hM', extension_marking_of_conj_unit_powers hyx hME, hW⟩
  · rw [hev]
    intro c h1 h2
    exact hN c h1 (lc_cusp hyx ▸ h2)

end
end AbsoluteGrothendieck.NodalDataConverse.Lc
