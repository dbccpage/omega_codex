import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.HodgeTateData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelInjectivity

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_hodgeTate_data_of_pair_atEveryPrime (hE : StableSubspaceWeightBasis p) (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) {V : Subgroup F} (hV : IsOpen (V : Set F))
    {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} (hP : Pair p ρ V act ab)
    {Φ : Set (V → ℂ_[p])} (hΦ : Φ ⊆ HomsOfWeight₂ p ρ V 1) (hF : ∀ v : V, ab (v : F) = 0 ↔ ∀ φ ∈ Φ, φ v = 0)
    (hsp : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ})
    (hnz : ∃ φ ∈ Φ, φ ≠ 0) :
    ∃ (d e : ℕ) (hh : h = d + 1 + e) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), openActionHodgeTateData p d e (hh ▸ act) c up := by
  obtain ⟨f, k, g, hk, hli, hfg, hspan⟩ := ht_basis hE hP hsp
  have hk01 := fun i => (hk i).1
  have hkw := fun i => (hk i).2
  have hex : ∃ i, k i = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ, hφ0⟩ := hnz
    obtain ⟨c, rfl, hc0⟩ := exists_expansion_weight_one_of_ker_atEveryPrime hT hp hV hP hkw hli hspan (hΦ hφ) fun u hu => (hF u).mp hu φ hφ
    apply hφ0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hc0 i ((hk01 i).resolve_right (hne i)), zero_smul]
  obtain ⟨i0, hi0⟩ := hex
  have h4 := eq_zero_of_weight_one_components_zero_atEveryPrime hT hp hV hP hΦ hF hkw hk01 hli hspan hfg
  have h5 : ∀ σ ∈ act.G, ∀ i, k i = 1 → ∀ a,
      ht_C (g i) (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • ht_C (g i) a := by
    intro σ hσ i hi a
    rw [ht_wt_eq hP hkw hfg hσ i a, hi, ht_chi_one]
  have h6 : ∀ σ ∈ act.G, ∀ i, k i ≠ 1 → ∀ a, ht_C (g i) (act σ a) = σ • ht_C (g i) a := by
    intro σ hσ i hi a
    rw [ht_wt_eq hP hkw hfg hσ i a, (hk01 i).resolve_right hi, cl_chi_zero, one_mul]
  have h7 : ∀ l : Fin h → ℂ_[p], (∀ a, ∑ i, l i * ht_C (g i) a = 0) → l = 0 := by
    intro l hl
    have h0 : ∑ i, l i • f i = 0 := by
      funext v
      have := hl (fun m => ((ab (v : F) m : ℤ_[p]) : ℚ_[p]))
      simp only [ht_C_cast, ← hfg] at this
      simpa [Finset.sum_apply] using this
    exact funext fun i => Fintype.linearIndependent_iff.mp hli l h0 i
  have hpos : 0 < Fintype.card {i // k i = 1} := Fintype.card_pos_iff.mpr ⟨⟨i0, hi0⟩⟩
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card {i // k i = 1} = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨e, he⟩ : ∃ e, Fintype.card {i // ¬k i = 1} = e := ⟨_, rfl⟩
  have hle := Fintype.card_subtype_le (fun i : Fin h => k i = 1)
  have hc := Fintype.card_subtype_compl (fun i : Fin h => k i = 1)
  simp only [Fintype.card_fin] at hle hc
  have hh : h = d + 1 + e := by omega
  subst hh
  exact ⟨d, e, rfl, _, _, ht_reindex k (fun i => ht_C (g i)) (Fintype.equivFinOfCardEq hd).symm
    (Fintype.equivFinOfCardEq he).symm (fun σ a ha i => ht_int hP σ a ha i) (ht_cont hP hA)
    (fun i => ht_C_cont _) h4 h5 h6 h7⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
