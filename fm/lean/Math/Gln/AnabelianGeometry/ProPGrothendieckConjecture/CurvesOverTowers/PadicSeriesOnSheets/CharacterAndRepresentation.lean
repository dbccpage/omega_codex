import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.ModuleOfClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Residues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology PadicInt
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem module_finite_classes (hp : p ≠ 2) (A : CurveWithCusps X) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : Module.Finite ℤ_[p] (baM A) := by
  let B : CurveWithCusps X := ⟨A.J, {W | W ∈ A.C ∨ ∃ s ∈ A.J, s • V = W}, A.lv, by
    rintro W (w | ⟨s, j, rfl⟩)
    exacts [⟨(A.st W w).1, fun s j => .inl ((A.st W w).2 s j)⟩, ⟨Pl_smul_valuationSubring v s, fun u k => .inr ⟨_, mul_mem k j, mul_smul _ _ _⟩⟩], by
    obtain ⟨T, f, h⟩ := A.fin
    refine ⟨insert V T, f.insert V, ?_⟩
    rintro W (w | ⟨s, j, rfl⟩)
    exacts [(h W w).imp fun _ a => ⟨a.1, .inr a.2⟩, ⟨_, inv_mem j, .inl (inv_smul_smul _ _)⟩]⟩
  have : Module.Finite ℤ_[p] (baM B) := by
    by_cases k : B.K = B.J
    · refine Module.Finite.iff_fg.2 (((baM B).eq_bot_iff.2 fun e a => funext fun s => (em (s ∈ B.J)).elim (fun j => by_contra fun n => ?_) (a.2.1 s)).symm ▸ Submodule.fg_bot)
      exact (a.2.2 _ (compl_singleton_mem_nhds (Ne.symm n))).elim fun H o => o.2 s (sInf_le (s := {H | B.IsCoveringGroup H}) o.1 (k.ge j)) rfl
    · exact ((eulerRankExistsUnique_of_levelsRanksParameters levelsRanksParameters_holds p X hp B ⟨V, .inr ⟨1, one_mem _, one_smul _ _⟩⟩).1 k).exists.elim fun _ => finite_classModule_of_eulerRank
  exact .of_injective (Submodule.inclusion (p := baM A) (p' := baM B) fun e a => ⟨a.1, a.2.1, fun W w => (a.2.2 W w).imp fun _ o => ⟨⟨o.1.1, o.1.2.1, fun U u c => o.1.2.2 U u fun m => c (.inl m)⟩, o.2⟩⟩) (Submodule.inclusion_injective _)
theorem exists_continuous_GL_ker_eq_character_inf_rep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ} (π : G →* GL (Fin n) ℤ_[p]) (χ : G →* ℤ_[p]ˣ) (c : Continuous fun σ => (π σ).1) (d : Continuous fun σ => (χ σ).1) :
    ∃ θ : G →* GL (Fin (n + 1)) ℤ_[p], Continuous θ ∧ ∀ σ, θ σ = 1 ↔ χ σ = 1 ∧ π σ = 1 := by
  let F : G →* Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ_[p] := ⟨⟨fun σ => .fromBlocks (π σ).1 0 0 ((χ σ).1 • 1), by simp⟩, fun a b => by simp [Matrix.fromBlocks_multiply, smul_smul, mul_comm]⟩
  let E := Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (finSumFinEquiv (m := n) (n := 1))
  let θ := E.toMulEquiv.toMonoidHom.comp F
  have ct : Continuous θ := (c.matrix_fromBlocks continuous_const continuous_const (d.smul continuous_const)).matrix_reindex _ _
  refine ⟨θ.toHomUnits, Units.continuous_iff.2 ⟨ct, (ct.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv θ.toHomUnits σ)⟩, fun σ => Units.ext_iff.trans ((map_eq_one_iff _ E.injective).trans ?_)⟩
  change Matrix.fromBlocks (π σ).1 0 0 ((χ σ).1 • 1) = 1 ↔ _
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, Units.ext_iff, Units.ext_iff]
  exact ⟨fun h => ⟨by simpa using congrFun (congrFun h.2.2.2 0) 0, h.1⟩, fun h => ⟨h.2, rfl, rfl, by simp [h.1]⟩⟩
theorem smallTowerSecondLemma_holds : SmallTowerSecondLemma := by
  intro p _ X hp A
  obtain ⟨S, fS, hS, t₀, -, ht⟩ := A.lv
  obtain ⟨V, v, -⟩ := PP_singleton_nonempty ht 0
  have := module_finite_classes hp A v
  obtain ⟨t, ρ, b, sh⟩ := ((levelsRanksParameters_holds p X hp A).2.2.2.1 V v).1
  obtain ⟨S', f', a'⟩ := (levelsRanksParameters_holds p X hp A).2.2.1
  refine ⟨?_, ?_⟩
  · let β := Module.finBasis ℤ_[p] (baM A)
    refine ⟨_, (baM A).subtype ∘ β, β.linearIndependent.map' _ (baM A).ker_subtype, fun x => ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
    rfl
  obtain ⟨n, φ, β, f1⟩ := exists_matrix_rep_classModuleNormalizer (A := A)
  have nr {R} (n : HyperbolicCurves.HoldsNearIdentity₃ X R) : ∀ᶠ σ in 𝓝 1, ∃ g ∈ X.PointwiseFixingSubgroup (S ∪ S'), X.res g = σ ∧ R g := by
    obtain ⟨T, f, a⟩ := n
    obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer v (f.union (fS.union f'))
    filter_upwards [U.mem_nhds_one] with σ m
    obtain ⟨g, x, -, z⟩ := u σ m
    exact ⟨g, Fx_le_Fx_of_subset Set.subset_union_right x, z, a g (Fx_le_Fx_of_subset Set.subset_union_left x)⟩
  have le : X.PointwiseFixingSubgroup (S ∪ S') ≤ classModuleNormalizer A := fun g m => a' g (Fx_le_Fx_of_subset Set.subset_union_right m)
  obtain ⟨π, hπ⟩ := exists_monoidHom_map_factor_of_ker_le X.res _ (φ.comp (Subgroup.inclusion le)) fun g k => (f1 _).1.2 fun e => conjAction_eq_self_of_mem_classModule
    (hS.ge ((Fx_union_eq_inf _ _).ge ⟨Fx_le_Fx_of_subset Set.subset_union_left g.2, res_eq_one_iff_fixes_Cs.1 k⟩))
  replace hπ : ∀ g (m : g ∈ X.PointwiseFixingSubgroup (S ∪ S')) σ, X.res g = σ.1 → π σ = φ ⟨g, le m⟩ := hπ
  have ct : Continuous fun σ => (π σ).1 := continuous_of_continuousAt_one ((Units.coeHom _).comp π) (continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => tendsto_of_eventually_pow_dvd_sub fun m => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (nr (Nr_baR_sub_eq_pow_smul l1_holds hp sh (β k) m))] with σ ⟨g, a, x, y⟩
    obtain ⟨y, z⟩ := y (le a)
    rw [map_one, MonoidHom.comp_apply, hπ g a σ x]
    exact (f1 _).2 i k _ y z)
  obtain ⟨θ, c, q⟩ := exists_continuous_GL_ker_eq_character_inf_rep π (padicCyclotomicChar.comp (Subgroup.subtype _)) ct (padicCyclotomicChar_cont.comp continuous_subtype_val)
  refine ⟨_, ⟨(X.PointwiseFixingSubgroup (S ∪ S')).map X.res, Subgroup.isOpen_of_mem_nhds _ ((nr (R := fun _ => True) ⟨∅, by simp⟩).mono fun _ ⟨g, a, b, _⟩ => ⟨g, a, b⟩)⟩, θ, c,
    S ∪ S', fS.union f', fun g m => ⟨⟨g, m, rfl⟩, (q _).trans (and_congr (chi_eq_one_iff_fixes_zeta.trans (forall_congr' fun k => ?_)) ((Eq.congr_left (hπ g m _ rfl)).trans (f1 _).1))⟩⟩
  rw [← c_res_eq_apply_c, X.c.injective.eq_iff]
end ProPGrothendieck.CurvesOverTowers
