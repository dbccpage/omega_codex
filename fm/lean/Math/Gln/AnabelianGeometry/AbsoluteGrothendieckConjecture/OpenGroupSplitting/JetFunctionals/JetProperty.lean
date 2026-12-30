import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.Jet

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isJet_coordinateJetFunctional {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V W : Subgroup F}
    (hVW : V ≤ W) (hVo : IsOpen (V : Set F)) (hWo : IsOpen (W : Set F)) {h N n j m : ℕ}
    (ab : F → Fin h → ℤ_[p]) (hab : ∀ i, IsHom p V fun y => ab y i) (D : F → Fin N → padicIntMvPowerSeries p h)
    (hD : ∀ v ∈ V, ∀ y ∈ W, D (v * y) = D v + th p (ab v) • D y)
    (hD4 : ∀ (k : ℕ) (i : Fin N),
      IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
    (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) (l : Fin N × Fin m → ℂ_[p]) :
    IsTwistedJetFunctional p (powDivisibleSubgroup p V ab hab n) 1 j (fun y => coordinateJetFunctional p π l (extendCrossedMap W V D y)) := by
  have hT := AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h
  have hV'V : ∀ {v}, v ∈ powDivisibleSubgroup p V ab hab n → v ∈ V := fun hv => hv.1
  have hadd : ∀ x ∈ V, ∀ y ∈ V, ab (x * y) = ab x + ab y := fun x hx y hy =>
    funext fun i => (hab i).2 x hx y hy
  have hab1 : ab 1 = 0 := funext fun i => isHom_apply_one p (hab i)
  have hdy : ∀ x ∈ V, ∀ y, coordinateJetFunctional p π l (extendCrossedMap W V D (x * y)) - coordinateJetFunctional p π l (extendCrossedMap W V D x) =
      coordinateJetFunctional p π l (th p (ab x) • extendCrossedMap W V D y) := fun x hx y => by
    rw [extendCrossedMap_mul p hVW ab D hD hx y, coordinateJetFunctional_add, add_sub_cancel_left]
  have hE1 : extendCrossedMap W V D 1 = 0 := by
    have := extendCrossedMap_mul p hVW ab D hD V.one_mem 1
    rw [mul_one, hab1, hT.2.1, one_smul] at this
    exact left_eq_add.mp this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coordinateJetFunctional, complexPadicCoordinates, pc]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((AbsoluteGrothendieck.TruncatedMagnusSeries.Top.continuous_padicIntToComplexPadic p).comp
      (AbsoluteGrothendieck.IwasawaAlgebraModules.IwasawaAlgebraUnits.uni_cont p π hπ (fun y => extendCrossedMap W V D y i.1) (fun k => isLocallyConstant_extendCrossedMap p hVW hVo hWo D hD4 k i.1) i.2))
  · simp [hE1, coordinateJetFunctional, complexPadicCoordinates, pc]
  · intro u hu v hv w hw y
    beta_reduce
    have huv := V.mul_mem (hV'V hu) (hV'V hv)
    have hvu := V.mul_mem (hV'V hv) (hV'V hu)
    rw [hdy _ (V.mul_mem (hV'V hw) huv), hdy _ (V.mul_mem (hV'V hw) hvu), hadd _ (hV'V hw) _ huv,
      hadd _ (hV'V hw) _ hvu, hadd _ (hV'V hu) _ (hV'V hv), hadd _ (hV'V hv) _ (hV'V hu), add_comm (ab u)]
  · intro L hL y
    have e : (fun z : powDivisibleSubgroup p V ab hab n => coordinateJetFunctional p π l (extendCrossedMap W V D (z * y)) - coordinateJetFunctional p π l (extendCrossedMap W V D z)) =
        fun z : powDivisibleSubgroup p V ab hab n => coordinateJetFunctional p π l (th p (ab z) • extendCrossedMap W V D y) :=
      funext fun z => hdy _ (hV'V z.2) y
    show twistedDifference _ L (fun z : powDivisibleSubgroup p V ab hab n =>
      coordinateJetFunctional p π l (extendCrossedMap W V D (z * y)) - coordinateJetFunctional p π l (extendCrossedMap W V D z)) = 0
    rw [e, iterated_difference_coordinateJetFunctional p π l _ (fun v => by simp) (fun z : powDivisibleSubgroup p V ab hab n => th p (ab z))
      (by simp [hab1, hT.2.1]) (fun x z => by
        simp only [Subgroup.coe_mul]; rw [hadd _ (hV'V x.2) _ (hV'V z.2), hT.1])]
    refine G_kill p π l hπ ?_ _
    have := list_prod_mem_ideal_pow (OmegaIdeal p h n) (L.map fun v : powDivisibleSubgroup p V ab hab n => th p (ab v) - 1) (fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      exact hT.2.2.2 n (ab v) v.2.2)
    rwa [List.length_map, hL] at this
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
