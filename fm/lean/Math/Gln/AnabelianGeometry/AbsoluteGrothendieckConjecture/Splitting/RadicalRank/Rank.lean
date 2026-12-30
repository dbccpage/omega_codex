import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.WeightZeroRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.SpanDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.GenericTorsionPoint

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finrank_radicalAt_eq_one (A : ChainFormData p) (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (h1 : ζ ≠ 1)
    (hrad : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1)
    (hg : ¬ (A.kz ζ ≠ A.kg ∨ Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) ≠ Module.finrank (padicIntMvPowerSeries p A.h) A.J)) :
    Module.finrank ℂ_[p] (A.radicalAt ζ) = 1 := by
  rw [not_or, not_not, not_not, ChainFormData.kz, ChainFormData.kg, hrad] at hg
  have h2 : Module.finrank ℂ_[p] (A.radicalAt ζ) ≤ Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) := Submodule.finrank_mono inf_le_left
  have h3 : Module.finrank ℂ_[p] (A.radicalAt ζ) ≠ 0 := fun e =>
    rhoz_ne_zero A hA hζ h1 (by
      have := rhoz_mem_radicalAt A hA hζ
      rwa [Submodule.finrank_eq_zero.1 e, Submodule.mem_bot] at this)
  omega

theorem radicalRank_of_generic_of_torsionPoint (hG : Gen_Cut p) (hP : Pt_Cut p) : Rank_Cut p := by
  classical
  intro A act U N T s hGal hh hrad
  obtain ⟨hA, hAct, -, hsym, -, hW⟩ := hGal
  obtain ⟨c, hc⟩ := (hG A hA).2
  obtain ⟨ζ, hζ, h1, hg, hg'⟩ := exists_tor_ne_one_avoiding_sparse_set (by omega) _ c hc
  have hζ' := ap_tor_inv hζ
  have h1' : ζ⁻¹ ≠ 1 := fun e => h1 (inv_eq_one.1 e)
  have hr := finrank_radicalAt_eq_one A hA hζ h1 hrad hg
  have hr' := finrank_radicalAt_eq_one A hA hζ' h1' hrad hg'
  have hP1 := (hP A act U N T hA hAct).1
  obtain ⟨m, a, k, I, hE, hind, hspan, hcnt, hI, hone, hpos⟩ := hW ζ hζ
  obtain ⟨m', a', k', I', hE', hind', -, hcnt', hI', hone', hpos'⟩ := hW ζ⁻¹ hζ'
  simp only [if_neg h1, add_zero] at hcnt
  simp only [if_neg h1', add_zero] at hcnt'
  have hle : ∀ i ∈ I, k i ≤ 1 :=
    weight_le_one_of_mem_annihilator_rows A act U hA hζ' h1' hr' (hP1 ζ⁻¹ hζ') a' k' I' hE' (fun x => (hI' x).1) hpos' a k I
      (by rw [inv_inv]; exact hE) (by rw [inv_inv]; exact hind) (by rw [inv_inv]; exact fun x => (hI x).2)
  have h0 : ∀ j, k j = 0 → j ∈ I :=
    mem_annihilator_rows_of_weight_zero A act U hA hζ h1 hr (hP1 ζ hζ) a k I hE hspan (fun x => (hI x).1) a' k' I' hE' hind'
      (fun x => (hI' x).2) hone' (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        convert (hcnt' 1).trans ((hsym 1).trans (hcnt 0).symm))
  have hcount := card_add_two_mul_neg_eq k s hsym (fun w => by convert hcnt w) I fun i =>
    ⟨fun hi => ⟨hpos i hi, hle i hi⟩, fun hi => by
      by_cases e : k i = 0
      · exact h0 i e
      · exact hone i (by omega)⟩
  have hd := dz_ne_zero_of_ne_one A hA hζ h1
  have d1 := finrank_add_card_add_one_eq a (A.dz ζ) hd hind I (A.SpanOfValuesAt ζ) hI
  have d2 := finrank_add_card_add_one_eq a (A.dz ζ) hd hind Finset.univ (Submodule.span ℂ_[p] {A.ρz ζ}) fun x => by
    constructor
    · intro hx
      obtain ⟨c, e, h⟩ := hspan x (hx _ (Submodule.mem_span_singleton_self _))
      exact ⟨c, e, fun i hi => absurd (Finset.mem_univ i) hi, h⟩
    · rintro ⟨c, e, -, rfl⟩ z hz
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [dotProduct_smul, add_dotProduct, smul_dotProduct, dz_dotProduct_rhoz A hA hζ, sum_dotProduct,
        Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, (hE i).1, smul_zero]]
      simp
  rw [finrank_span_singleton (rhoz_ne_zero A hA hζ h1), Finset.card_univ, Fintype.card_fin] at d2
  rw [not_or, not_not, not_not] at hg
  have := hg.2
  omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det2
