import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.WeightVectorBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.WeightOneInjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.WeightEquations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.ActionContinuity

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem ht_gen (hE : StableSubspaceWeightBasis p) (hT : TateTwistNoInvariants p) (hp : p ≠ 2) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) {V : Subgroup F} (hV : IsOpen (V : Set F))
    {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} (hP : Pair p ρ V act ab)
    (hF : Full p ρ V ab)
    (hsp : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ})
    (hnz : ∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0) :
    ∃ (k : Fin h → ℤ) (C : Fin h → (padicRationalSpace p h →+ ℂ_[p])), (∃ i, k i = 1) ∧
      (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
      (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧ (∀ i, Continuous (C i)) ∧
      (∀ a, (∀ i, k i = 1 → C i a = 0) → a = 0) ∧
      (∀ σ ∈ act.G, ∀ i, k i = 1 → ∀ a, C i (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • C i a) ∧
      (∀ σ ∈ act.G, ∀ i, k i ≠ 1 → ∀ a, C i (act σ a) = σ • C i a) ∧
      ∀ l : Fin h → ℂ_[p], (∀ a, ∑ i, l i * C i a = 0) → l = 0 := by
  obtain ⟨f, k, g, hk, hli, hfg, hspan⟩ := ht_basis hE hP hsp
  have hk01 := fun i => (hk i).1
  have hkw := fun i => (hk i).2
  refine ⟨k, fun i => ht_C (g i), ?_, fun σ a ha i => ht_int hP σ a ha i, ht_cont hP hA,
    fun i => ht_C_cont _, ht_inj hT hp hV hP hF hkw hk01 hli hspan hfg, ?_, ?_, ?_⟩
  · by_contra hne
    push_neg at hne
    obtain ⟨φ, hφ, hφ0⟩ := hnz
    obtain ⟨c, rfl, hc0⟩ := weight_one_hom_expansion hT hp hV hP hF hkw hli hspan hφ
    apply hφ0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hc0 i ((hk01 i).resolve_right (hne i)), zero_smul]
  · intro σ hσ i hi a
    beta_reduce
    rw [ht_wt_eq hP hkw hfg hσ i a, hi, ht_chi_one]
  · intro σ hσ i hi a
    beta_reduce
    rw [ht_wt_eq hP hkw hfg hσ i a, (hk01 i).resolve_right hi, cl_chi_zero, one_mul]
  · intro l hl
    have h0 : ∑ i, l i • f i = 0 := by
      funext v
      have := hl (fun m => ((ab (v : F) m : ℤ_[p]) : ℚ_[p]))
      simp only [ht_C_cast, ← hfg] at this
      simpa [Finset.sum_apply] using this
    exact funext fun i => Fintype.linearIndependent_iff.mp hli l h0 i

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
