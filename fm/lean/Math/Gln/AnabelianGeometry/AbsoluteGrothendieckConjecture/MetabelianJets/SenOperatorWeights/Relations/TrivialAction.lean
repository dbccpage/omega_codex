import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.InducedModule

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_linearMap_inducedModule_trivial_action {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {h n g f : ℕ} {W : Subgroup G}
    {a : G → Fin h → ℤ_[p]} {E : G → Fin n → padicIntMvPowerSeries p h}
    (hE : ∀ v ∈ W, ∀ y, E (v * y) = E v + th p (a v) • E y)
    (hlc : ∀ (k : ℕ) (i : Fin n), IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E y i))
    (gen : Fin g × Fin 2 → G) (j0 : Fin g × Fin 2) {ι : Type} {c : ι → G} (hc : ∀ y, ∃ k, y * (c k)⁻¹ ∈ W)
    (hbas : ∀ t : ι → Fin g × Fin 2 → padicIntMvPowerSeries p h, ∃ lam : (Fin n → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h,
      ∀ k j, lam (E (c k * gen j) - E (c k)) = t k j)
    (hd : ∀ K : Set G, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ j, v * gen j ∈ K) → K = Set.univ)
    (q : Fin f → G) (y : G) (m : characterInducedModule W a) :
    ∃ lam : (Fin n → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h, ∀ l,
      lam (E (q l * SenOperatorDepthTwo.w21_x gen) - E (q l)) = m.1 (q l) - m.1 (q l * y) := by
  classical
  let T : ((Fin n → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] (Fin f → padicIntMvPowerSeries p h) :=
    { toFun := fun lam l => lam (E (q l * SenOperatorDepthTwo.w21_x gen) - E (q l))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : characterInducedModule W a →ₗ[padicIntMvPowerSeries p h] (Fin f → padicIntMvPowerSeries p h) :=
    { toFun := fun m l => m.1 (q l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hone : ∀ (j : Fin g × Fin 2) (m : characterInducedModule W a), ∃ lam, inducedDifferenceFunction hE lam (gen j) = m ∧
      ∀ j', j' ≠ j → inducedDifferenceFunction hE lam (gen j') = 0 := fun j m => by
    obtain ⟨lam, hl⟩ := hbas fun k j' => if j' = j then m.1 (c k) else 0
    exact ⟨lam, characterInducedModule_ext_of_coset_reps hc fun k => (hl k j).trans (if_pos rfl),
      fun j' hj => characterInducedModule_ext_of_coset_reps hc fun k => (hl k j').trans (if_neg hj)⟩
  have hgen : ∀ j, gen j ∈ quotientTrivialSubgroup (inducedRightTranslation W a) ((LinearMap.range T).comap ev) := by
    refine gen_mem_quotientTrivialSubgroup gen _ _ fun j m => ?_
    obtain ⟨lam, h1, h2⟩ := hone j m
    refine ⟨inducedDifferenceFunction hE lam, fun y z => Subtype.ext (funext fun x => ?_), h1, h2, lam, rfl⟩
    show lam (E (x * (y * z)) - E x) = lam (E (x * y) - E x) + lam (E (x * y * z) - E (x * y))
    rw [← map_add, mul_assoc]
    congr 1
    abel
  have hcl : IsClosed ((quotientTrivialSubgroup (inducedRightTranslation W a) ((LinearMap.range T).comap ev) : Subgroup G) : Set G) := by
    refine isClosed_of_closure_subset fun z hz m => ?_
    obtain ⟨lam, h1, -⟩ := hone j0 m
    have hm : ∀ k : ℕ, IsLocallyConstant fun x => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (m.1 x) := fun k => by
      have e1 := isLocallyConstant_quotient_linearMap_comp _ (hlc k) lam
      have e2 := e1.comp_continuous (continuous_id.mul (continuous_const (y := gen j0)))
      have e3 := (e2.prodMk e1).comp fun t => t.1 - t.2
      rw [← h1]
      convert e3 using 1
      funext x
      show Ideal.Quotient.mk _ (lam (E (x * gen j0) - E x)) = _
      rw [map_sub, map_sub]
      rfl
    refine foxDerivation_mem_submodule_of_mem_closure (W := ⊤) isOpen_univ (D := fun y l => m.1 (q l) - m.1 (q l * y)) (fun k l => ?_)
      (LinearMap.range T) ((quotientTrivialSubgroup (inducedRightTranslation W a) ((LinearMap.range T).comap ev) : Subgroup G) : Set G)
      (fun y hy _ => hy m) (Subgroup.mem_top z) hz
    have e1 := ((hm k).comp_continuous (f := fun y : (⊤ : Subgroup G) => q l * (y : G))
      (continuous_const.mul continuous_subtype_val)).comp
      fun t => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (m.1 (q l)) - t
    convert e1 using 1
    funext y
    exact map_sub _ _ _
  have hall := hd _ hcl (one_mem _) fun v hv j => mul_mem hv (hgen j)
  have hy : y ∈ quotientTrivialSubgroup (inducedRightTranslation W a) ((LinearMap.range T).comap ev) := by
    rw [← SetLike.mem_coe, hall]
    trivial
  obtain ⟨lam, hl⟩ := hy m
  exact ⟨lam, fun l => congrFun hl l⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
