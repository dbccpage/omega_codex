import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_smoothStructure_of_two_le_genus (hp : p ≠ 2) (g : ℕ) (hg : 2 ≤ g) : ∃ (Y : ClosedProPSurfaceGroup p) (S : NodalCurveWithGroup p Y.Q Y.g), Y.g = g ∧ S.k = 0 := by
  obtain ⟨Y, Z, W, e, -, dn, -⟩ := (weightCriterion_me_holds p g hp hg).1
  obtain ⟨f, hf, tr⟩ : ∃ f ∈ W.S, Transcendental (Qb p) f := by
    by_contra H
    refine W.fin.2.2 (IntermediateField.adjoin_eq_bot_iff.2 fun f hf => ?_)
    have : IsAlgebraic (Qb p) f := not_not.1 fun h => H ⟨f, hf, h⟩
    exact IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this.isIntegral)))
  obtain ⟨V, hV, cf, -⟩ := dn f (IntermediateField.subset_adjoin _ _ hf) tr 1 one_pos
  have lo := (weightCriterion_lo_holds p Y Z W V hV).1
  obtain ⟨we, ns, h2⟩ := weightCriterion_cw_holds p Y Z _ lo cf
  obtain ⟨S, -, k⟩ := weightCriterion_fi_holds p Y Z _ lo we ⟨⊤, fun e he _ => h2 e he⟩ W.X f tr
  exact ⟨Y, S, e, k ns⟩
theorem smoothStructure_isUnramifiedContinuousMap {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (k : S.k = 0) (v) : IsUnramifiedContinuousMap S.X S.t S.B (S.X.PointwiseFixingSubgroup (S.M v)) (S.π v) := by
  have gm := gm_mem_fx_of_fg (fg_of_gn (S.curveCondition v).2)
  have le := fx_le_fx_insert_Cs_of_mem (S.curveCondition v).1
  refine ⟨⟨S.tr, S.fin.1, le.trans (pointwiseFixer_antitone (Set.subset_insert _ _)), rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => gm_mono_germ gm fun _ a => ⟨a, fun i => i.elim0⟩,
    fun V hV s hs e => ⟨S.et v V hV s hs e, rfl⟩⟩, le.trans (pointwiseFixer_antitone (Set.singleton_subset_iff.2 (Set.mem_insert _ _))), S.fin.2, S.mul v, fun N => ?_, fun V hV s hs e => ?_⟩
  · obtain ⟨T, hT, h⟩ := S.con v N
    refine gm_mono_germ (gm_and_germ gm (⟨T, hT, fun s hs => pointwiseFixer_antitone Set.subset_union_left hs⟩ : AutomorphismCondition S.X (· ∈ S.X.PointwiseFixingSubgroup T))) fun s a => h s ?_
    rw [Fx_union_eq_inf]
    exact ⟨a.2, a.1⟩
  · exact (S.ker v ⟨s, hs⟩).2 fun N _ _ _ h => h V hV.1 (fun b => (b.1.cast k).elim0) ⟨s, hs⟩ e
theorem bz_eq_cv {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (ψ c : Q → ℂ_[p]) (v) (V : S.X.PP S.t S.Bᶜ) : CocycleForm S.X S.t S.B (S.π v) ψ c V = S.cv ψ c 1 v V := by
  simp only [NodalCurveWithGroup.cv, one_mul, inv_one, mul_one]
  rfl
theorem main_statement_holds : MM := by
  intro p _ hp
  obtain ⟨Y, S, g3, k⟩ := exists_smoothStructure_of_two_le_genus hp 3 (by norm_num)
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  refine ⟨S.X, S.t, S.B, _, Y, S, S.π 0, smoothStructure_isUnramifiedContinuousMap S k 0, k, fun O l _ h => funext fun V => (bz_eq_cv S 1 l 0 V).trans (h 1 0 V V.2), ?_⟩
  let O : OpenNormalSubgroup Y.Q := ⟨⊤, Subgroup.normal_top⟩
  have mem : ∀ u, u ∈ O.toSubgroup := fun _ => trivial
  obtain ⟨h, x', sy'⟩ := (weightCriterion_sy_holds p Y O.toSubgroup).1 O.isOpen
  have eh := ((weightCriterion_sy_holds p Y O.toSubgroup).2 h x' sy').1
  obtain ⟨-, z, -, sf⟩ := sy'
  obtain ⟨_, ht⟩ := padicSimpson_ht p hp
  obtain ⟨_, fb⟩ := fb_holds₃ p hp
  obtain ⟨h1, h2, -⟩ := ht Y.Q Y.g h S O z Y.pro sf eh
  have rk := (fb Y.Q Y.g h S O z Y.pro sf eh).1
  have h3 : h = 3 := by
    rw [eh, g3, show O.toSubgroup = ⊤ from rfl, Subgroup.index_top]
  set x : Ix h → Y.Q := fun i => z i
  choose y hy using fun V : S.X.PP S.t S.Bᶜ => h2 1 0 V V.2
  let Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] (S.X.PP S.t S.Bᶜ → ℂ_[p]) :=
    { toFun := fun α V => sy (y V) α
      map_add' := fun a b => funext fun V => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun a b => funext fun V => by simp only [sy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have eΦ : ∀ α, Φ α = CocycleForm S.X S.t S.B (S.π 0) 1 (NodalCurveWithGroup.hm O.toSubgroup x α) := fun α => funext fun V => (hy V α).trans (bz_eq_cv S _ _ 0 V).symm
  have ker : Φ.ker ≤ S.CocycleValueSpan O.toSubgroup x 1 := fun α hα => by
    refine Submodule.subset_span ⟨1, _, (h1 α).1, funext fun _ => (map_one _).symm, (h1 α).2, fun f v V hV => ?_⟩
    obtain rfl : v = 0 := Fin.ext (by have := v.2; have := (weightCriterion_tw_holds p Y S k).1; simp only [Fin.val_zero]; omega)
    have a : ∀ u v, NodalCurveWithGroup.hm O.toSubgroup x α (u * v) = NodalCurveWithGroup.hm O.toSubgroup x α u + NodalCurveWithGroup.hm O.toSubgroup x α v := fun u v => by
      simpa using ((h1 α).1.2.2.2 u (mem _) v (mem _)).2
    have b : ∀ u, NodalCurveWithGroup.hm O.toSubgroup x α (f * u * f⁻¹) = NodalCurveWithGroup.hm O.toSubgroup x α u := fun u => by
      rw [a, add_comm, ← a, inv_mul_cancel_left]
    have := congrFun ((eΦ α).symm.trans hα) ⟨V, hV⟩
    simp only [NodalCurveWithGroup.cv, b]
    exact this
  have r3 : 3 ≤ Module.finrank ℂ_[p] Φ.range := by
    have a := Φ.finrank_range_add_finrank_ker
    have b := Submodule.finrank_mono ker
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at a
    omega
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank r3
  choose α hα using fun i => (w i).2
  refine ⟨O, fun i => NodalCurveWithGroup.hm O.toSubgroup x (α i), fun i => ⟨(h1 _).1, fun j => j.elim0⟩, ?_⟩
  simp only [← eΦ, hα]
  exact hw.map' Φ.range.subtype (Submodule.ker_subtype _)
end ProPGrothendieck.HyperbolicCurves
