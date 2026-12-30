import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.FunctionSpace

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem ht_basis (hE : StableSubspaceWeightBasis p) (hP : Pair p ρ V act ab)
    (hsp : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ}) :
    ∃ (f : Fin h → V → ℂ_[p]) (k : Fin h → ℤ) (g : Fin h → Fin h → ℂ_[p]),
      (∀ i, (k i = 0 ∨ k i = 1) ∧ WtA p (acW p ρ V) act.G (k i) (f i)) ∧
      LinearIndependent ℂ_[p] f ∧ (∀ i, f i = ht_L p V ab (g i)) ∧
      Submodule.span ℂ_[p] (Set.range f) = LinearMap.range (ht_L p V ab) := by
  obtain ⟨m, f, k, hk, hli, hspan⟩ := hE (↥V) (acW p ρ V) act.G {0, 1}
    (LinearMap.range (ht_L p V ab)) inferInstance (ht_E_le hP hsp) (ht_E_stab hP)
  have hm : m = h := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, LinearMap.finrank_range_of_inj (ht_L_inj hP.2.2.2.1)] at h1
    simpa using h1.symm
  subst hm
  have hmem : ∀ i, f i ∈ LinearMap.range (ht_L p V ab) :=
    fun i => hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  choose g hg using fun i => LinearMap.mem_range.mp (hmem i)
  exact ⟨f, k, g, fun i => ⟨by simpa using (hk i).1, (hk i).2⟩, hli, fun i => (hg i).symm, hspan⟩

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
