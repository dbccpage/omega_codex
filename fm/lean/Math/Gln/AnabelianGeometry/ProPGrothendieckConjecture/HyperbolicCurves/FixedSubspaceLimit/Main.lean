import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.NodalCurveReduction
theorem limit_const_subspace_le_span {I C D J : Type} [NormedField C] [NormedField D] [Fintype J] {U : Ultrafilter I} {l : (I → C) → D} (H : IsStandardPartMap U l) {e : C → D}
    (he : ∀ c, l (fun _ => c) = e c) (Φ : Submodule C (J → C)) : ls U l (fun _ => Φ) ≤ Submodule.span D ((e ∘ ·) '' Φ) := by
  classical
  obtain ⟨P, hP⟩ := Φ.subtype.exists_leftInverse_of_injective Φ.ker_subtype
  refine Submodule.span_le.2 fun w ⟨v, m, hv⟩ => ?_
  have : w = ∑ k, w k • e ∘ (P (Pi.single k 1)).1 := funext fun j => by
    have q : (⟨(v · j), (hv j).1⟩ : fnR C U) = ∑ k, ⟨(v · k), (hv k).1⟩ * ⟨fun _ => (P (Pi.single k 1)).1 j, _, .of_forall fun _ => le_rfl⟩ := by
      ext i
      have : v i = (P (∑ k, v i k • Pi.single k 1)).1 := by
        rw [← pi_eq_sum_univ']
        exact congrArg Subtype.val (DFunLike.congr_fun hP ⟨_, m i⟩).symm
      simpa using congrFun this j
    have := congrArg H.hom q
    rw [map_sum] at this
    rw [Finset.sum_apply, ← (hv j).2]
    refine Eq.trans this (Finset.sum_congr rfl fun k _ => (map_mul _ _ _).trans ?_)
    exact congrArg₂ (· * ·) (hv k).2 (he _)
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (P _).2, rfl⟩)
theorem targetOverLimitField_holds : TargetOverLimitField := by
  intro p _ _ Q G _ _ _ _ _ _ _ g h r x hQ hL S F d cs
  obtain ⟨L⟩ := nodalLayerExists_holds p Q G g h r x hQ hL S
  obtain ⟨b, hb⟩ := dc5_of_dc1_dc2_dc3_dc4 ev_holds₂ functionAndNormValues_holds padicSimpson_ht ub_holds fb_holds₃ padicSimpson_r1 padicSimpson_r2 changeOfScale_holds nodalLayerPointsFunctions_holds nodalLayerDegrees_holds (nodalLayerForms_of_dualisingSheafSections dualisingSheafSections_holds) nodalLayerSheets_holds p Q G g h r x hQ hL
  obtain ⟨y, hy, hy'⟩ := hb S L
  have cx := dc7_of_dc1_dc2_dc6 functionAndNormValues_holds dualisingSheafSections_holds periodStatement_holds chu_holds deepLayerStatement_holds nodalLayerPointsFunctions_holds nodalLayerDegrees_holds chowFormLimitsAgree_and_flowExistence_and_quotientTower.2.2.2.2.1 p Q G g h r x hQ hL S L y b F hy hy' cs
  obtain ⟨ad, sz, -⟩ := nodalLayerDegrees_holds p Q G g h r x hQ hL S L
  obtain ⟨n, s⟩ := (rig_sz S).exists
  obtain ⟨k, i1, i2, i3, _, _, l, hl, hs, -⟩ := A.a_head.2.2.2.2.1 p ℂ_[p] (norm_prime_padicComplex₁₃ p) ℕ (hyperfilter ℕ) ⟨id, Nat.hyperfilter_le_atTop⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ_[p] k).injective
  let _ : Algebra SeriesGrowthTranscendence.Ab k := ((algebraMap ℂ_[p] k).comp (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p])).toAlgebra
  have : IsScalarTower SeriesGrowthTranscendence.Ab ℂ_[p] k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have H : IsStandardPartMap (hyperfilter ℕ) l := ⟨fun a b ha hb => (hl.2.2 a b ha hb).1, fun a b ha hb => (hl.2.2 a b ha hb).2.1, fun a ha => (hl.2.2 a a ha ha).2.2, hs⟩
  obtain ⟨s, c, N, hm, hc⟩ := nodalCurveLimits_holds p h ℂ_[p] Fact.out (norm_prime_padicComplex₁₃ p) ℕ (Qb p) k G (algebraMap (Qb p) ℂ_[p]) _ l id (fun _ => L.X) (fun _ => L.B) (fun _ => y)
    (fun _ => S.CocycleValueSpan r.ker x) b _ (AddMonoidHomClass.isometry_of_norm _ (PadicComplex.norm_extends p)) UniformSpace.Completion.denseRange_coe H
    Nat.hyperfilter_le_atTop (fun x => hl.2.1 _) hL.2.2.2.2 (fun _ => L.A) fun _ => ⟨ad, sz n s, hy', d⟩
  refine ⟨k, i1, i3, inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, _, s, c, N, norm_algebraMap' k,
    t_head.2.2.2.2.2.1 ℕ ℂ_[p] k _ l id H Nat.hyperfilter_le_atTop, hm, fun ζ => limit_const_subspace_le_span H hl.2.1 _,
    (hc (fun _ => F) _ (fun _ => cx) ⟨fun z => cx.1.1.1 (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)),
      fun m => ⟨⟨_, .of_forall fun _ => le_rfl⟩, ?_⟩⟩).1⟩
  rw [MvPolynomial.coeff_map]
  exact hl.2.1 _
end ProPGrothendieck.HyperbolicCurves
