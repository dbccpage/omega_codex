import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)}

theorem secondHomology_weight_unique_atEveryPrime (hp : 2 ≤ p) (hS : SurfSys p ⊤ g A B) {w w' : ℤ} (h : H2O p ρ A B w)
    (h' : H2O p ρ A B w') : w' = w := by
  obtain ⟨H, hH, hle, h⟩ := h
  obtain ⟨H', hH', -, h'⟩ := h'
  by_contra hne
  refine one_ne_zero (tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_holds_atEveryPrime hp) (H ⊓ H') (by rw [Subgroup.coe_inf]; exact hH.inter hH')
    (w' - w) (sub_ne_zero.2 hne) (1 : ℂ_[p]) fun σ hσ => ?_)
  have e := Units.ext (wt_by_uniq p hS (h ⟨σ, hle hσ.1⟩ hσ.1) (h' ⟨σ, hle hσ.1⟩ hσ.2))
  have e' : inertiaCyclotomicChar p σ ^ w = inertiaCyclotomicChar p σ ^ w' := e
  have h1 : σ • (1 : ℂ_[p]) = 1 := map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  rw [h1, mul_one, cyclotomicCharPow, zpow_sub, ← e', mul_inv_cancel, Units.val_one, map_one]

theorem wt_pair_atEveryPrime (hA : InertiaStableLineFixedAtEveryPrime p) (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (hS : SurfSys p ⊤ g A B) (V : Subgroup F)
    (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]) (hV : IsOpen (V : Set F))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hφ0 : φ ≠ 0) (hφ : isCyclotomicEigenHom p ρ V H k φ) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (k' : ℤ) (ψ : V → ℂ_[p]), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧ ψ ≠ 0 ∧
      isCyclotomicEigenHom p ρ V H1 k' ψ ∧ H2O p ρ A B (k + k') := by
  classical
  obtain ⟨hp, -, hP, -, hAct, hG1⟩ := hG
  obtain ⟨g1, a, b, hS1, hrel⟩ := wt_sys p hP hS V hV
  obtain ⟨H1, hH1, hle, hK, hdec⟩ := hG1 V hV
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hφ0
  obtain ⟨l, hl, hdual⟩ := u0_h2_orthExists p hS1 y.2
  obtain ⟨n, c, ψ, kk, hψ, hrep⟩ := hdec _ (u0_h2_isHomC p hl)
  have hne : ∃ i, intersectionFormCp p a b (ψ i) φ ≠ 0 := by
    by_contra hall
    push Not at hall
    have e := intersectionFormCp_eq_apply_of_dual p hV hS1 y.2 hdual hφ.1
    rw [intersectionFormCp_sum_left p a b _ φ c ψ (fun u => congrFun hrep u)] at e
    simp only [hall, mul_zero, Finset.sum_const_zero] at e
    exact hy e.symm
  obtain ⟨i, hi⟩ := hne
  choose u hu using fun σ : H0 => wt_by p hS (ρ σ)
  have hc : ∀ σ : H0, Continuous (ρ σ) := fun σ =>
    hAct.comp (continuous_const.prodMk continuous_id : Continuous fun x : F => (σ, x))
  obtain ⟨G', hG', hG'le, hη⟩ := hA hp (H1 ⊓ H)
    (fun σ => if h : σ ∈ H0 then ((inertiaCyclotomicChar p σ ^ (-(kk i + k)) : ℤ_[p]ˣ) : ℤ_[p]) * u ⟨σ, h⟩ else 0)
    (intersectionFormCp p a b (ψ i) φ) (by rw [Subgroup.coe_inf]; exact hH1.inter hH) hi (fun σ hσ => by
      have h0 : σ ∈ H0 := hle hσ.1
      have hkeep : ∀ v : V, ρ ⟨σ, h0⟩ (v : F) ∈ V := fun v => (hK ⟨σ, h0⟩ hσ.1 v).2 v.2
      rw [dif_pos h0]
      exact wt_step p hV hS1 (ρ ⟨σ, h0⟩) hkeep _ (hrel _ _ (hc _) hkeep (hu _)) σ (hψ i).1 hφ.1
        (fun v => (hψ i).2 ⟨σ, h0⟩ hσ.1 v _) (fun v => hφ.2 ⟨σ, h0⟩ hσ.2 v _))
  refine ⟨H1, kk i, ψ i, hH1, hle, fun h0 => hi ?_, hψ i, G', hG', fun σ hσ => hle (hG'le hσ).1,
    fun σ hσ => ?_⟩
  · simp [intersectionFormCp, h0]
  · have e := hη σ hσ
    rw [dif_pos σ.2, zpow_neg, Units.inv_mul_eq_one] at e
    rw [add_comm k, e]
    exact hu σ

theorem wt_form_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (hS : SurfSys p ⊤ g A B) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : (⊤ : Subgroup F) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      φ ≠ 0 ∧ isCyclotomicEigenHom p ρ ⊤ H k φ := by
  obtain ⟨H, hH, hle, -, hdec⟩ := hG.2.2.2.2.2 ⊤ (by simp)
  obtain ⟨l, m, hl, hm, h1⟩ := h2_dual_pair p hS
  obtain ⟨n, c, ψ, kk, hψ, hrep⟩ := hdec _ (u0_h2_isHomC p hl)
  by_contra hall
  have h0 : ∀ i, ψ i = 0 := fun i => by
    by_contra hi
    exact hall ⟨H, kk i, ψ i, hH, hle, hi, hψ i⟩
  have e := intersectionFormCp_coe p A B l m
  rw [intersectionFormCp_sum_left p A B _ _ c ψ (fun u => congrFun hrep u), h1, map_one] at e
  simp [intersectionFormCp, h0] at e

end

theorem wt_main_atEveryPrime : AbsoluteGrothendieck.CharacterOnH2FromWeights.Wt_Cut_atEveryPrime p := by
  intro hA H0 F _ _ _ _ _ _ ρ g A B hG hS hW
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := by simp
  obtain ⟨H, k, φ, hH, hle, hφ0, hφ⟩ := wt_form_atEveryPrime p hG hS
  obtain ⟨H1, k', ψ, hH1, hle1, hψ0, hψ, hw⟩ := wt_pair_atEveryPrime p hA hG hS ⊤ H k φ hT hH hφ0 hφ
  have hk := hW ⊤ H k φ hT hH hle hφ0 hφ
  have hk' := hW ⊤ H1 k' ψ hT hH1 hle1 hψ0 hψ
  refine ⟨k + k', hw, fun w' h' => secondHomology_weight_unique_atEveryPrime p hG.1 hS hw h', by omega, fun h1 => ?_, ?_⟩
  · rcases hk with rfl | rfl
    · obtain rfl : k' = 1 := by omega
      exact ⟨⊤, H1, ψ, hT, hH1, hle1, hψ0, hψ⟩
    · exact ⟨⊤, H, φ, hT, hH, hle, hφ0, hφ⟩
  · intro V H2 j χ hV hH2 _ hχ0 hχ
    obtain ⟨H3, j', χ', hH3, hle3, h0, hE, hw'⟩ := wt_pair_atEveryPrime p hA hG hS V H2 j χ hV hH2 hχ0 hχ
    have e := secondHomology_weight_unique_atEveryPrime p hG.1 hS hw hw'
    have hj := hW V H3 j' χ' hV hH3 hle3 h0 hE
    omega

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
