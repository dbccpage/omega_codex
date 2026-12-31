import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
theorem tp_of_ts (ts : CompleteTargetForStructures) : CompleteTargetCase := by
  intro p _ Y X M k G
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨S, i, k0, i1, i2⟩ := curveRestriction_T0 p Y X M k G
  obtain ⟨Z, B, π, fB, ex, cf, -, h1, h2, h3⟩ := placeModelReduction_holds₂ p Y X M k G
  have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
  have nr : Z.HoldsNearOne ⊤ Z.H2 := ⟨⊤, fun e he _ => w.2.2 e he⟩
  have F := fun O n (x : Ix n → _) sy => weightCriterion_fl_of_ht_fb_hf padicSimpson_ht fb_holds₃ fieldNaturality_holds p Y Z ⊤ (lo_top_of_ex ex) O n x S sy w.1 nr (ar_top_of_compatible fB h1 h2 h3 S i k0 i1 i2)
  have K : ∀ (O : OpenSubgroup Y.Q) n (x : Ix n → _), Y.IsSurfaceSystemOf O.toSubgroup x → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l →
      (l ∘ x ∈ S.CocycleValueSpan O.toSubgroup x 1 ↔ (fun u : O.toSubgroup => l u) ∈ HodgeTateWeightZeroPart p k O.toSubgroup) := fun O n x sy l z => by
    rw [(F _ n x sy).1 0 1 (by simp [PrimePowerTorsionTuples]), (weightCriterion_dw_holds p Y Z ⊤ (lo_top_of_ex ex) _ n x sy w.1 nr).2.2 l z, wk_zero_eq_comap_fz fB h1 h2 h3 G.2.2.1 O]
    rfl
  refine ⟨?_, fun X' t B' J ρ mp hz r3 => ?_⟩
  · by_contra! H
    obtain ⟨n, x, sy⟩ := (weightCriterion_sy_holds p Y ⊤).1 isOpen_univ
    obtain ⟨hn, ex, un, -⟩ := (weightCriterion_sy_holds p Y ⊤).2 n x sy
    have T : S.CocycleValueSpan ⊤ x 1 = ⊤ := eq_top_iff.2 fun v _ => by
      obtain ⟨ψ, c, z, a, rfl⟩ := (ex 1 0 (by simp) v).1 (by simp [SeriesGrowthTranscendence.sy])
      obtain rfl : ψ = 1 := funext fun u => (un ψ c 1 0 z ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (by
        rw [a]; funext i; simp)).1 trivial
      exact (K ⊤ n x sy c z).2 (H c z)
    obtain ⟨-, z, hz, sf⟩ := sy
    obtain rfl : x = fun i => (z i).1 := funext hz
    obtain ⟨c, fb⟩ := fb_holds₃ p Y.odd
    have d := (fb Y.Q Y.g n S ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩ z Y.pro sf hn).1
    have d' : Module.finrank ℂ_[p] (S.CocycleValueSpan ⊤ (fun i => (z i).1) 1) = n := d
    rw [T, finrank_top] at d'
    simp at d'
    omega
  · obtain ⟨θ, hθ⟩ := ts p X' t B' J Y S ρ mp k0 (fun O n x sy => (F O n x sy).2) (fun O l z e => by
      obtain ⟨n, x, sy⟩ := (weightCriterion_sy_holds p Y O.toSubgroup).1 O.isOpen'
      exact hz O.toOpenSubgroup l z ((K O.toOpenSubgroup n x sy l z).1 (Submodule.subset_span ⟨1, l, z, funext fun i => by simp, rfl, e⟩))) r3
    refine ⟨i.trans θ, fun s hs => ?_⟩
    obtain ⟨γ, hγ, a, b⟩ := hθ s hs
    obtain ⟨δ, hδ, -⟩ := exists_aut_conj_res_eq i γ
    obtain ⟨u, hu⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := M) δ.toRingEquiv fun x hx => i.injective ((hδ x).trans (mem_Fx_iff_forall_apply_eq.1 hγ _ ((i1 x).2 hx)))
    have e : ∀ x, γ (i x) = i (u.1 x) := fun x => (hδ x).symm.trans (congrArg i (hu x).symm)
    exact ⟨u, fun x => (a _).trans (congrArg θ (e x)), (i2 u γ e).symm.trans b⟩
theorem completeTargetCase_of_fieldMapGluing (fz : FZ) (ts : CompleteTargetForStructures) : CompleteTargetCase := (fun _ : FZ => tp_of_ts ts) fz
end ProPGrothendieck.HyperbolicCurves
