import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RelationBoundaryDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {ζ : Fin h → ℂ_[p]}

theorem exists_character_eq_eval_at_torsion_point (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (hζ : Tor p ζ) :
    ∃ χ : W →* ℂ_[p]ˣ, ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v) :=
  ⟨(Units.map (torsionEvalHom hζ).toMonoidHom).comp ψ, fun _ => torsionEvalHom_apply hζ _⟩

theorem isPPowerOrderChar_of_eval_torsion_point (hC : Chr p W ab ψ) {n : ℕ} (hζ : ∀ i, ζ i ^ p ^ n = 1) (χ : W →* ℂ_[p]ˣ)
    (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) : IsPPowerOrderChar p W χ := by
  have e : ∀ v : W, (χ v : ℂ_[p]) = ∏ i, ζ i ^ (PadicInt.toZModPow n (ab v i)).val := fun v => by
    rw [hχ, hC.2.2, ap_th_grp, ((DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).2.1]
  refine ⟨IsLocallyConstant.desc _ Units.val ?_ Units.val_injective, n, fun v => Units.ext ?_⟩
  · have h1 : IsLocallyConstant fun v : W => fun j => PadicInt.toZModPow n (ab (v : F) j) :=
      SenSplittingMarkedGroup.OpenGroupFoxCalculus.isLocallyConstant_pi_fin fun j => (FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ n).comp_continuous (hC.1 j).1.domRestrict
    have := h1.comp fun z => ∏ i, ζ i ^ (z i).val
    convert this using 1
    funext v
    exact e v
  · rw [Units.val_pow_eq_pow_val, e, ← Finset.prod_pow, Units.val_one]
    exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

theorem character_eq_one_iff_point_eq_one (hC : Chr p W ab ψ) (hζ : Tor p ζ) (χ : W →* ℂ_[p]ˣ)
    (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) : χ = 1 ↔ ζ = 1 := by
  constructor
  · rintro rfl
    funext i
    obtain ⟨v, hv, e⟩ := hC.2.1 (Pi.single i 1)
    have := hχ ⟨v, hv⟩
    rw [hC.2.2, e, ap_th_grp, (DeterminantFactorization.w64_GR p h).2.2.2.1, ← torsionEvalHom_apply hζ, map_add, map_one, torsionEvalHom_apply,
      ap_ev_X hζ] at this
    simpa using this.symm
  · rintro rfl
    ext v
    rw [hχ, (DeterminantFactorization.w64_EV p h).1, hC.2.2, ap_th_grp, ((DeterminantFactorization.w64_GR p h).2.2.1 _).1]
    exact map_one _

theorem isCocycle_character_sub_one (hC : Chr p W ab ψ) {n : ℕ} (hζ : ∀ i, ζ i ^ p ^ n = 1) (χ : W →* ℂ_[p]ˣ)
    (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) : ProPSurfaceGroupDuality.IsCoc χ fun v => (χ v : ℂ_[p]) - 1 :=
  ⟨(continuous_character_at_torsion_point hC hζ χ hχ).sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩

theorem kos_ev (hT : Tor p ζ) {m : ℕ} (c : Fin m → padicIntMvPowerSeries p h) (l j : Fin m) :
    (fun r => ev p ζ (koszulVector₃ c l j r)) = koszulVector₃ (fun r => ev p ζ (c r)) l j := by
  funext r
  simp only [koszulVector₃, Pi.sub_apply, Pi.single_apply, ← torsionEvalHom_apply hT, map_sub]
  split_ifs <;> simp only [map_zero]

theorem eval_groupElement_eq_one_of_relation_eq_zero (A : ChainFormData p) (hA : A.Ok) {ξ : Fin A.h → ℂ_[p]} (hT : Tor p ξ) (h0 : ∀ l, A.ρz ξ l = 0) (r : Fin A.R) :
    ev p ξ (th p (A.δ r)) = 1 := by
  have h3 := congrArg (torsionEvalHom hT) (formMatrix_mulVec_relation_apply A hA r)
  simp only [mulVec, dotProduct, map_sum, map_mul, map_sub, map_one] at h3
  rw [Finset.sum_eq_zero fun r _ => by rw [torsionEvalHom_apply hT (A.ρ r), show ev p ξ _ = 0 from h0 r, mul_zero]] at h3
  have h4 : torsionEvalHom hT (th p (A.δ r)) * torsionEvalHom hT (th p (-A.δ r)) = 1 := by
    rw [← map_mul, ap_th_grp, ap_th_grp, ← (DeterminantFactorization.w64_GR p A.h).2.1, add_neg_cancel, (DeterminantFactorization.w64_GR p A.h).1, map_one]
  rw [← torsionEvalHom_apply hT]
  linear_combination h4 + torsionEvalHom hT (th p (A.δ r)) * h3

theorem isCoc_apply_eq_sum_of_chain (hWo : IsOpen (W : Set F)) (hPW : ProP p W) {N : Subgroup F} (hS : Sys p W g s)
    (hC : Chr p W ab ψ) (hOk : (al p s ab ψ N).Ok) (h2 : 2 ≤ h) {n : ℕ} (hζ : ∀ i, ζ i ^ p ^ n = 1)
    (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) {φ : W → ℂ_[p]} (hφ : ProPSurfaceGroupDuality.IsCoc χ φ)
    {y : W} {k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h} (hk : IsChainOf₂ p s ψ y k) :
    φ y = ∑ r, φ (s ((eG g).symm r)) * ev p ζ (k r) := by
  have hT : Tor p ζ := ⟨n, hζ⟩
  have hdot : ∀ a : (al p s ab ψ N).P, a ⬝ᵥ (al p s ab ψ N).ρ = 0 →
      (fun t => a (eG g t)) ⬝ᵥ ProPSurfaceGroupDuality.rho (ψ ∘ s) = 0 := fun a ha => by
    rw [← ha, dotProduct, dotProduct, ← (eG g).symm.sum_comp]
    exact Finset.sum_congr rfl fun r _ => by rw [Equiv.apply_symm_apply]; rfl
  have key : (fun r => φ (s ((eG g).symm r))) ∈ chainValueRows s χ ζ y k := by
    by_cases h0 : ∃ l, (al p s ab ψ N).ρz ζ l ≠ 0
    · obtain ⟨l, hl⟩ := h0
      refine mem_of_kos _ _ l hl (fun j => ?_) _ ((dotProduct_rho_eq_zero_iff_exists_isCoc hWo hPW N hS hC hζ χ hχ _).2 ⟨φ, hφ, rfl⟩)
      have := eval_row_mem_chainValueRows hWo hPW hS hC hζ χ hχ hk _ (hdot _ (kos_dot _ l j))
      simp only [Equiv.apply_symm_apply] at this
      exact (congrArg (· ∈ chainValueRows s χ ζ y k) (kos_ev hT _ l j)).mp this
    · simp only [not_exists, not_not] at h0
      have h1 : ζ = 1 := by
        refine (character_eq_one_iff_point_eq_one hC hT χ hχ).1 ?_
        have := isCoc_eq_of_eq_on_generators₂ hWo hPW hS hC hζ χ hχ (isCocycle_character_sub_one hC hζ χ hχ) (φ' := fun _ => 0)
          ⟨continuous_const, fun v w => by simp⟩ fun j => by
            have h3 : ev p ζ (th p (ab (s ((eG g).symm (eG g j))))) = 1 := eval_groupElement_eq_one_of_relation_eq_zero _ hOk hT h0 (eG g j)
            rw [Equiv.symm_apply_apply] at h3
            rw [hχ, hC.2.2, h3, sub_self]
        ext v
        simpa [sub_eq_zero] using congrFun this v
      subst h1
      refine lin_top _ hOk h2 _ (fun a ha ha0 i => ?_) _
      have := linearCoeff_row_mem_chainValueRows hWo hPW hS hC χ hχ hk _ (hdot a ha) (fun t => ha0 _) i
      simp only [Equiv.apply_symm_apply] at this
      exact this
  obtain ⟨φ', hφ', e, hy⟩ := key
  have := isCoc_eq_of_eq_on_generators₂ hWo hPW hS hC hζ χ hχ hφ hφ' fun j => by simpa using congrFun e (eG g j)
  rw [← hy, this]

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
