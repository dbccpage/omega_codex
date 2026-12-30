import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.DifferencesGenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.RankBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.CocyclePullback

namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Step
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h h' : ℕ}
theorem th_hs (β : (Fin h → ℤ_[p]) → CC) :
    MvPowerSeries.HasSubst (fun i : Fin h => es (β (Pi.single i 1)) - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    show PowerSeries.constantCoeff _ = 0
    simp [constantCoeff_expSeries_scaled]
def th_J (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : padicIntMvPowerSeries p h →+* PowerSeries CC :=
  ((MvPowerSeries.substAlgHom (R := CC) (th_hs β)).toRingHom.comp (MvPowerSeries.map io)).comp
    (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
theorem th_J_eq (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicIntMvPowerSeries p h) : th_J io β f = onZ io β f :=
  congrFun (MvPowerSeries.coe_substAlgHom (th_hs β)) _
theorem th_J_phi (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (hth : ∀ a, onZ io β (th p a) = es (β a))
    (π : (Fin h' → ℤ_[p]) → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p h') :
    th_J io β (binomialSubstRingHom (fun i => π (Pi.single i 1)) f) = th_J io (fun a => β (π a)) f := by
  rw [th_J_eq, th_J_eq, binomialSubstRingHom_apply]
  unfold onZ onS
  have h1 := T_hasSubst (p := p) fun i => π (Pi.single i 1)
  have h2 : MvPowerSeries.HasSubst fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (binomialSubstSeries (fun i => π (Pi.single i 1)) i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [binomialSubstSeries, constantCoeff_binomialMonomial]
  have h3 : MvPowerSeries.HasSubst fun i =>
      MvPowerSeries.map io (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (binomialSubstSeries (fun i => π (Pi.single i 1)) i)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [binomialSubstSeries, constantCoeff_binomialMonomial]
  rw [MvPowerSeries.map_subst h1, MvPowerSeries.map_subst h2,
    MvPowerSeries.subst_comp_subst_apply h3 (th_hs β)]
  congr 1
  funext i
  have := th_J_eq io β (binomialSubstSeries (fun i => π (Pi.single i 1)) i)
  rw [binomialSubstSeries, map_sub, map_one, th_J_eq, hth] at this
  exact this.symm
end

variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {R m h h' : ℕ} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]} {ab' : F → Fin h' → ℤ_[p]}

theorem th_exp (hB : Bas p V W b q) (hab' : ∀ i, IsHom p V fun y => ab' y i) (M : Fin h' → Fin h → ℤ_[p])
    (hπ : ∀ v ∈ V, ab v = ∑ k, ab' v k • M k) {E : F → padicIntMvPowerSeries p h}
    (hE : ∀ v ∈ W, ∀ y ∈ W, E (v * y) = E v + th p (ab v) * E y)
    (hEl : ∀ k, IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E y)) {y : F} (hy : y ∈ W) :
    E y = ∑ l, E (b l) * binomialSubstRingHom M (foxDerivation hB.2.1 ab' W q y (Fin.castAdd m l)) +
      ∑ j, E (q j) * binomialSubstRingHom M (foxDerivation hB.2.1 ab' W q y (Fin.natAdd R j)) := by
  have h1 : ∀ u ∈ V, E u = ∑ l, E (b l) * binomialSubstRingHom M (paddedFoxDerivation hB.2.1 ab' m u (Fin.castAdd m l)) := fun u hu =>
    crossedMap_eq_sum_of_basis hB.2.1 hab' M hπ (fun v hv y hy => hE v (hB.1 hv) y (hB.1 hy))
      (fun k => (hEl k).comp_continuous (continuous_subtype_val.subtype_mk fun v : V => hB.1 v.2))
      (D' := fun y l => paddedFoxDerivation hB.2.1 ab' m y (Fin.castAdd m l))
      (fun v hv y hy => funext fun l => congrFun (E_crossed hB.2.1 hab' hv hy) _)
      (fun k l => isLocallyConstant_paddedFoxDerivation hB.2.1 k _)
      (fun l => funext fun l' => by
        have := congrFun (foxDerivation_basis (ab := ab') (W := W) (q := q) hB.2.1 l) (Fin.castAdd m l')
        rw [D_V _ (b l).2] at this
        rw [this]
        simp [Pi.single_apply]) hu
  have h2 : ∀ u ∈ V, ∀ j, paddedFoxDerivation hB.2.1 ab' m u (Fin.natAdd R j) = 0 := fun u hu j => by
    rw [paddedFoxDerivation_of_mem _ hu, Fin.append_right, Pi.zero_apply]
  by_cases hyV : y ∈ V
  · rw [D_V _ hyV, ← h1 y hyV]
    simp [h2 y hyV]
  · obtain ⟨k, hk, -⟩ := hB.2.2.2 y hy hyV
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ V, y = u * q k := ⟨_, hk, by rw [inv_mul_cancel_right]⟩
    have h3 : ∀ l, Fin.castAdd m l ≠ Fin.natAdd R k := fun l e => by
      have h4 := congrArg Fin.val e
      have h5 := l.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h4
      omega
    rw [foxDerivation_mul_coset_rep _ hB hu, hE u (hB.1 hu) _ (hB.2.2.1 k).1, ← pushforward_groupLike_eq M hπ hu]
    simp only [Pi.add_apply, Pi.smul_apply, h2 u hu, Pi.single_apply, h3, if_false, smul_zero, add_zero,
      zero_add, ← h1 u hu, Fin.natAdd_inj]
    simp [apply_ite (binomialSubstRingHom M), mul_comm]
end
end AbsoluteGrothendieck.W72.Th
