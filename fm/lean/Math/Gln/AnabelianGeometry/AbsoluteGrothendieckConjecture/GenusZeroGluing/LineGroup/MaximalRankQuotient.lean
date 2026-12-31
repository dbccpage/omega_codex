import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.InertiaOutside
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable (l : ℕ) [Fact l.Prime]

theorem ge_ker (hH : Hopf_Cut l) : Ker_Cut l := by
  intro K _ _ Ω _ _ _ _ _ F _ _ _ _ _ _ n y b π _hy hb hπc hπs hout γ
  constructor
  · intro h1
    have hgal := ge_gal (K := K) (Ω := Ω)
    let j : (Ω ≃ₐ[RatFunc (AA K Ω)] Ω) →* Geo K Ω := (iota K Ω).codRestrict (Geo K Ω) ge_iota_geo
    have hjc : Continuous j := ge_iota_cont.subtype_mk _
    have hjs : Function.Surjective j := fun g => ⟨kap g.1 g.2, Subtype.ext (ge_iota_kap _ _)⟩
    let π' := π.comp j
    obtain ⟨-, ⟨F0, _, _, _, _, _, _, π0, hG⟩, hall⟩ :=
      CurveSurfaceGroup.curveGroupExists_holds l (AA K Ω) (RatFunc (AA K Ω)) Ω (geS K Ω y)
    have hP0 := (hall F0 π0 hG).1
    let T : Set (Ω ≃ₐ[RatFunc (AA K Ω)] Ω) :=
      {δ | ∃ (V : Place (AA K Ω) (RatFunc (AA K Ω))) (O : ValuationSubring Ω), V ∉ geS K Ω y ∧ CurveSurfaceGroup.Ine V O δ}
    have hT : ∀ δ ∈ T, π' δ = 1 := by
      rintro δ ⟨V, O, hV, hO, hI⟩
      exact hout (j δ) (ge_out y V hV O hO δ hI)
    have hk : π0.ker ≤ π'.ker := fun g hg => by
      have hInG := (hG.2.2 g).1 hg
      exact ge_kill l hb.1 π' (hπc.comp hjc) (hπs.comp hjs) T hT g fun N hN hNo hNi hNT =>
        hInG N hN hNo hNi (fun V O δ hV hI => hNT ⟨V, O, hV, hI⟩)
    obtain ⟨q, hqc, hq⟩ := ge_fac π0 π' hG.1 hG.2.1 (hπc.comp hjc) hk
    obtain ⟨m, e, hfs, hm⟩ :=
      CurveSurfaceGroup.curveGroup_freeness_holds l (AA K Ω) (RatFunc (AA K Ω)) Ω F0 π0 (geS K Ω y) hG (ge_S_ne y)
    rw [FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero] at hm
    have hmn : m ≤ n := by have := ge_S_card (K := K) (Ω := Ω) y; omega
    have hqs : Function.Surjective q := fun f => by
      obtain ⟨g, rfl⟩ := (hπs.comp hjs) f
      exact ⟨π0 g, hq g⟩
    have hqi := (hH F n b hb).2 F0 m (fun i => (e i : F0)) q (fre_of_freeSys_top l hP0 hfs) hmn hqc hqs
    obtain ⟨σ, rfl⟩ := hjs γ
    have h0 : π0 σ = 1 := hqi (by rw [hq, map_one]; exact h1)
    have hInG := (hG.2.2 σ).1 h0
    refine ⟨(j σ).2, fun V hN hVo hVi hVO => ?_⟩
    obtain ⟨a, ha⟩ := hVi
    exact hInG (V.comap j) (hN.comap j) (hVo.preimage hjc)
      ⟨a, by rw [Subgroup.index_comap_of_surjective _ hjs, ha]⟩
      (fun V' O δ hV' hI => hVO (j δ) (ge_out y V' hV' O hI.1 δ hI.2))
  · rintro ⟨hg, hV⟩
    exact ge_kill l hb.1 π hπc hπs {δ | Out K y (δ : Ω ≃ₐ[RatFunc K] Ω)} (fun t ht => hout t ht) γ
      fun V hN hO hi hT => hV V hN hO hi (fun δ hδ => hT hδ)

end
end AbsoluteGrothendieck.GenusZeroProLGluing
