import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.ValuesOnChains

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

theorem sh_span_dot {L K : Type} [CommRing L] [Field K] {m : ℕ} (E : L →+* K) (f : L → K) (hE : ∀ t, E t = f t)
    (S : Set (Fin m → L)) (x : Fin m → K) (h0 : ∀ c ∈ S, x ⬝ᵥ (fun r => f (c r)) = 0) :
    ∀ z ∈ Submodule.span K {v : Fin m → K | ∃ c ∈ Submodule.span L S, v = fun r => f (c r)}, x ⬝ᵥ z = 0 := by
  obtain rfl : f = E := funext fun t => (hE t).symm
  have hJ : ∀ c ∈ Submodule.span L S, x ⬝ᵥ (fun r => E (c r)) = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem y hy => exact h0 y hy
    | zero => simp [dotProduct]
    | add a b _ _ ha hb =>
      simp only [dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul a b _ hb =>
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (E a), ← Finset.mul_sum] at hb ⊢
      rw [hb, mul_zero]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨c, hc, rfl⟩ := hy; exact hJ c hc
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul a b _ hb => rw [dotProduct_smul, hb, smul_zero]

variable (hH : sh_H W N g h s ab ψ) (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ)

theorem restrict_mem_formsVanishingOn_iff_row_mem_annihilator (φ : crossedHomSubmodule p W (sh_chi W ψ ζ)) : sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ ∈ FormsVanishingOn p M N ↔
    sh_row s _ φ ∈ sh_ann ((al p s ab ψ N).SpanOfValuesAt ζ) := by
  have hT := sh_tor hL hζ
  have ch : ∀ {y : W} {c}, IsChainOf₂ p s ψ y c → (φ : W → ℂ_[p]) y = sh_row s _ φ ⬝ᵥ fun r => ev p ζ (c r) := fun hc =>
    TorsionPointWeights.isCoc_apply_eq_sum_of_chain hH.Wo (TorsionPointWeights.proP_of_isOpen_subgroup₂ hH.P hH.Wo) hH.S hH.C hH.Ok hH.h2 (sh_lev hL hζ) _ (sh_chi_spec ψ hT) φ.2 hc
  refine (mem_formsVanishingOn_iff _).trans (Iff.trans ⟨fun h0 z hz => ?_, fun h0 y hy => ?_⟩ (sh_mem_ann _ _).symm)
  · refine sh_span_dot (torsionEvalHom hT) (ev p ζ) (torsionEvalHom_apply hT) _ _ ?_ z hz
    rintro c ⟨y, hy, hx⟩
    have hM : (y : F) ∈ M := hL.ker y y.2 fun j => by rw [hH.abN y hy]; exact dvd_zero _
    exact (ch hx).symm.trans (h0 ⟨y, hM⟩ hy)
  · obtain ⟨c, hc⟩ := hH.ch ⟨y, hL.MLeW y.2⟩
    have hJ : c ∈ (al p s ab ψ N).J := by
      unfold al
      exact Submodule.subset_span ⟨_, hy, hc⟩
    exact (ch hc).trans (h0 _ (Submodule.subset_span ⟨c, hJ, rfl⟩))

theorem sh_res_ker (φ : crossedHomSubmodule p W (sh_chi W ψ ζ)) : sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ = 0 ↔
    sh_row s _ φ ∈ (ℂ_[p] ∙ (al p s ab ψ N).dz ζ : Submodule ℂ_[p] (Fin (al p s ab ψ N).R → ℂ_[p])) := by
  have hT := sh_tor hL hζ
  have h := (AbsoluteGrothendieck.FreeProPHodgeTateWeights.crossedHom_restriction_iso_psiPart p F W M hL.MLeW hH.Wo (sh_open hH.Wo hH.C hL) (sh_conj hH.C hL) _
    (TorsionPointWeights.isPPowerOrderChar_of_eval_torsion_point hH.C (sh_lev hL hζ) _ (sh_chi_spec ψ hT)) fun u => sh_chi_M hH.C hL hζ _ u.2).1 φ φ.2
  let β : crossedHomSubmodule p W (sh_chi W ψ ζ) := ⟨_, TorsionPointWeights.isCocycle_character_sub_one hH.C (sh_lev hL hζ) _ (sh_chi_spec ψ hT)⟩
  have hβ : sh_row s _ β = (al p s ab ψ N).dz ζ := funext fun r => by
    change (sh_chi W ψ ζ _ : ℂ_[p]) - 1 = ev p ζ (th p (ab _) - 1)
    rw [sh_chi_th hH.C hT, ← torsionEvalHom_apply hT (_ - 1), map_sub, map_one, torsionEvalHom_apply]
  refine Iff.trans ⟨fun e u => congrFun (congrArg Subtype.val e) u, fun e => Subtype.ext (funext e)⟩
    (h.trans (Submodule.mem_span_singleton.trans (Iff.trans ⟨?_, ?_⟩
      (Submodule.mem_span_singleton (M := Fin (al p s ab ψ N).R → ℂ_[p])).symm)))
  · rintro ⟨c, hc⟩
    have : c • β = φ := Subtype.ext hc
    exact ⟨c, ((congrArg (c • ·) hβ).symm.trans (map_smul (sh_row s _) c β).symm).trans (congrArg (sh_row s _) this)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, congrArg Subtype.val (sh_row_inj hH hT (a₁ := c • β)
      (((map_smul (sh_row s _) c β).trans (congrArg (c • ·) hβ)).trans hc))⟩

theorem sh_res_onto (f : ContinuousPadicComplexHoms p M) (hf : ∀ v, sh_c (sh_conj hH.C hL) v f = (sh_chi W ψ ζ v : ℂ_[p]) • f) :
    ∃ φ, sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ = f := by
  obtain ⟨φ, hφ, e⟩ := (AbsoluteGrothendieck.FreeProPHodgeTateWeights.crossedHom_restriction_iso_psiPart p F W M hL.MLeW hH.Wo (sh_open hH.Wo hH.C hL) (sh_conj hH.C hL) _
    (TorsionPointWeights.isPPowerOrderChar_of_eval_torsion_point hH.C (sh_lev hL hζ) _ (sh_chi_spec ψ (sh_tor hL hζ))) fun u => sh_chi_M hH.C hL hζ _ u.2).2 f f.2
    fun v u => congrFun (congrArg Subtype.val (hf v)) u
  exact ⟨⟨φ, hφ⟩, Subtype.ext (funext e)⟩

include hH in
theorem sh_split [Fintype Ξ] (f : ContinuousPadicComplexHoms p M) : ∃ x : Ξ → ContinuousPadicComplexHoms p M,
    (∀ i v, sh_c (sh_conj hH.C hL) v (x i) = (sh_chi W ψ (i : Fin h → ℂ_[p]) v : ℂ_[p]) • x i) ∧ ∑ i, x i = f := by
  have := sh_normal hH.C hL
  have := finiteIndex_subgroupOf_of_level hH.Wo hH.C hL
  exact sh_span (M.subgroupOf W) _ (sh_c_mul _) (sh_c_M _) _
    (fun i m hm => sh_chi_M hH.C hL i.2 m (Subgroup.mem_subgroupOf.1 hm)) (sh_orth hH.Wo hH.C hL).1
    (sh_orth hH.Wo hH.C hL).2 f

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
