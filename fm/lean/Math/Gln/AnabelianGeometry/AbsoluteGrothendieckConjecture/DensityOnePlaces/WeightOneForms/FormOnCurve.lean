import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.WeightOneForms.FormTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.TowerComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weightOneForms_of_towerProperty (hI : ProPCurveIsomorphisms.In p) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hInj : LocalLinesDensityOne.Inj_Cut p) (hPl : Plc_Cut p) (hTw : TowerProperty p)
    (hZ : Zen_Cut p) (hQ : CuspSectionOpenSubgroup p) (hCo : SmoothCurveNoNode.CoreStatement₂ p) : Forms_Cut p := by
  intro hp F1 _ _ _ _ _ _ g1 n1 α β y KK _ _ af D _ _ _ _ pd Φ κ t w hP hM hn hGT hAr hκ ht hft hw0 hwc hwa hW hwy
  obtain ⟨W, hWo, hW⟩ := hW
  obtain ⟨G1, ρ1, M, _, _, _, _, _, b, S, π, a, ε, x, θ, ac, hcw, hG1, hy, hlk, ha, -, hfix, hl, haf, -, -⟩ :=
    ProfiniteSurfaceGroupLocal.Tr.tr_side hp hCur hI.grp hI.sec hI.rho hPl hI.w.genG hP hM hGT hAr hκ
  let c0 : Fin n1 := ⟨0, hM.1⟩
  obtain ⟨G3, H0, ρ3, ρ, α', β', y', s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    hQ hp G1 F1 ρ1 g1 n1 x M b S π a ε c0 hcw hG1 hM.2.1
  obtain ⟨m, hm⟩ := (hfix (θ t)).1 fun d => by rw [← haf, hft]
  have hmt : Transcendental (Qb p) m := by
    rw [← transcendental_algebraMap_iff (algebraMap M (KernelFixedField₃ π)).injective, hm]
    exact fun h => ht ((isAlgebraic_algHom_iff (AlgEquiv.ofRingEquiv (f := θ) hl).toAlgHom θ.injective).1 h)
  have hx : ∀ c : Fin n1, w (y' c) = 0 := fun c => by
    obtain ⟨u, hu⟩ := isConj_iff.1 (a2 c)
    obtain ⟨v, hv⟩ := hy c
    rw [← hu, additive_map_conj_eq hwa, ← additive_map_conj_eq hwa v]
    refine LocalLinesDensityOne.T1.additive_eq_zero_on_cyc_conj (X := ProPIsomorphismAssembly.cuspSectionMarkedGroup hI.w.w.ex a3 a4 a7) hwc hwa (hwy c) 1 _ ?_
    rw [one_mul, inv_one, mul_one]
    exact hv ▸ ProfiniteSurfaceGroupLocal.Tr.tr_self _
  have hwK : w ∈ WeightOneHomomorphisms (ProPIsomorphismAssembly.cuspSectionArithAction hI.w.w.ex a3 a4 a7 a5 a6) ⊤ := by
    refine ⟨hwc.continuousOn, fun v _ v' _ => hwa v v', W.map pd, isOpen_map_pr_padicAbsGaloisGroup hAr.1 hAr.2.1 hWo,
      fun τ hτ v _ => ⟨trivial, ?_⟩⟩
    obtain ⟨d, hd, e⟩ := hτ
    obtain ⟨-, u, hu⟩ := a13 τ ⟨τ, a1 τ.2⟩ rfl
    obtain ⟨u', hu'⟩ := hlk ⟨τ, a1 τ.2⟩ d e
    show w (ρ3 τ v) = _
    rw [hu, additive_map_conj_eq hwa, hu', additive_map_conj_eq hwa, hW d hd, e]
  obtain ⟨g0, hg0⟩ := exists_form_in_field_of_weightOneHom (X := ProPIsomorphismAssembly.cuspSectionMarkedGroup hI.w.w.ex a3 a4 a7) (A := ProPIsomorphismAssembly.cuspSectionArithAction hI.w.w.ex a3 a4 a7 a5 a6)
    hI.w.w.om hI.w.w.gal hInj hPl hTw hZ hI a8 a9 a10 a11 a12 ha hcw.1 m hmt c0 a7 hn
    (fun T hT => AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext a3 a5 (hCo _ _ c0 T a7 hT)) hwK hw0 hwc hwa hx
  obtain ⟨g, rfl⟩ := θ.surjective g0
  rw [hm] at hg0
  exact ⟨g, form_of_form_map_ringEquiv θ hl haf hg0⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
