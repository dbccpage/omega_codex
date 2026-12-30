import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.ValuesOnChains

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
variable {N : Subgroup F} {χ : W →* ℂ_[p]ˣ}

structure FloorTorsionPointCharacter (N : Subgroup F) (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ab : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ)
    (ζ : Fin h → ℂ_[p]) (χ : W →* ℂ_[p]ˣ) : Prop where
  o : IsOpen (W : Set F)
  pro : ProP p W
  sys : Sys p W g s
  chr : Chr p W ab ψ
  ok : (al p s ab ψ N).Ok
  ch : ∀ y : W, ∃ k, IsChainOf₂ p s ψ y k
  two : 2 ≤ h
  tor : Tor p ζ
  chi : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)

def generatorValueRow (s : ProPSurfaceGroupDuality.Gen g 0 → W) (φ : W → ℂ_[p]) : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p] :=
  fun r => φ (s ((eG g).symm r))

theorem value_eq_generatorValueRow_dotProduct (D : FloorTorsionPointCharacter N s ab ψ ζ χ) {φ : W → ℂ_[p]} (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) {y : W}
    {k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h} (hk : IsChainOf₂ p s ψ y k) :
    φ y = generatorValueRow s φ ⬝ᵥ fun r => ev p ζ (k r) :=
  isCoc_apply_eq_sum_of_chain D.o D.pro D.sys D.chr D.ok D.two D.tor.choose_spec χ D.chi hφ hk

theorem dz_eq_row_character_sub_one (D : FloorTorsionPointCharacter N s ab ψ ζ χ) : (al p s ab ψ N).dz ζ = generatorValueRow s fun v => (χ v : ℂ_[p]) - 1 := by
  funext r
  show ev p ζ (th p (ab (s ((eG g).symm r))) - 1) = (χ (s ((eG g).symm r)) : ℂ_[p]) - 1
  rw [D.chi, D.chr.2.2, ← torsionEvalHom_apply D.tor, map_sub, map_one, torsionEvalHom_apply]

theorem dotProduct_relation_eq_zero_iff_generatorValueRow (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    x ⬝ᵥ (al p s ab ψ N).ρz ζ = 0 ↔ ∃ φ : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc χ φ ∧ x = generatorValueRow s φ :=
  dotProduct_rho_eq_zero_iff_exists_isCoc D.o D.pro N D.sys D.chr D.tor.choose_spec χ D.chi x

theorem chain_one_rho (hWo : IsOpen (W : Set F)) (hPW : ProP p W) (hS : Sys p W g s) (hC : Chr p W ab ψ) :
    IsChainOf₂ p s ψ 1 fun r => ProPSurfaceGroupDuality.rho (ψ ∘ s) ((eG g).symm r) := by
  intro φ hφ
  have : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hWo).isCompact
  have hP := pres_of_sys hS
  obtain ⟨hL1, -⟩ := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W g 0 s hPW hP (padicIntMvPowerSeries p h) ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 h).1 ψ (continuous_groupRing_character hC)
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  have h1 := hL1 φ hφ
  rw [(ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ (padicIntMvPowerSeries p h) g 0 (ψ ∘ s) hrel).1, dotProduct, ← (eG g).symm.sum_comp] at h1
  have h2 : φ 1 = 0 := by simpa using hφ.2 1 1
  rw [h2]
  exact h1.symm

theorem generatorValueRow_eq_smul_boundary_of_restrict_zero (D : FloorTorsionPointCharacter N s ab ψ ζ χ) {M : Subgroup F} (hMW : M ≤ W) (hMo : IsOpen (M : Set F))
    (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {φ : W → ℂ_[p]}
    (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) (h0 : ∀ u : M, φ ⟨u, hMW u.2⟩ = 0) :
    ∃ e : ℂ_[p], generatorValueRow s φ = e • (al p s ab ψ N).dz ζ := by
  have := ((crossedHom_restriction_iso_psiPart p F W M hMW D.o hMo hMn χ (isPPowerOrderChar_of_eval_torsion_point D.chr D.tor.choose_spec χ D.chi) hχM).1 φ hφ).1 h0
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨e, by rw [dz_eq_row_character_sub_one D, ← he]; rfl⟩

theorem eq_smul_boundary_of_kills_subgroup_chains (D : FloorTorsionPointCharacter N s ab ψ ζ χ) {M : Subgroup F} (hMW : M ≤ W) (hMo : IsOpen (M : Set F))
    (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1)
    (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p])
    (hx : ∀ (u : M) k, IsChainOf₂ p s ψ ⟨u, hMW u.2⟩ k → (x ⬝ᵥ fun r => ev p ζ (k r)) = 0) :
    ∃ e : ℂ_[p], x = e • (al p s ab ψ N).dz ζ := by
  obtain ⟨φ, hφ, rfl⟩ := (dotProduct_relation_eq_zero_iff_generatorValueRow D x).1 (hx 1 _ (chain_one_rho D.o D.pro D.sys D.chr))
  refine generatorValueRow_eq_smul_boundary_of_restrict_zero D hMW hMo hMn hχM hφ fun u => ?_
  obtain ⟨k, hk⟩ := D.ch ⟨u, hMW u.2⟩
  rw [value_eq_generatorValueRow_dotProduct D hφ hk, hx u k hk]

theorem dotProduct_Jz_eq_zero_iff_exists_isCoc (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    (∀ z ∈ (al p s ab ψ N).SpanOfValuesAt ζ, x ⬝ᵥ z = 0) ↔
      ∃ φ : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc χ φ ∧ x = generatorValueRow s φ ∧ ∀ y : W, (y : F) ∈ N → φ y = 0 := by
  constructor
  · intro hx
    obtain ⟨φ, hφ, rfl⟩ := (dotProduct_relation_eq_zero_iff_generatorValueRow D x).1 (hx _ (Submodule.subset_span ⟨_, D.ok.2.2.2.2.2.1, rfl⟩))
    refine ⟨φ, hφ, rfl, fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := D.ch y
    rw [value_eq_generatorValueRow_dotProduct D hφ hk]
    have hJ : k ∈ Submodule.span (padicIntMvPowerSeries p h) {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k} :=
      Submodule.subset_span ⟨y, hy, hk⟩
    exact hx _ (Submodule.subset_span ⟨k, hJ, rfl⟩)
  · rintro ⟨φ, hφ, rfl, h0⟩
    have h1 : ∀ z : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h,
        z ∈ Submodule.span (padicIntMvPowerSeries p h) {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k} →
        (generatorValueRow s φ ⬝ᵥ fun r => ev p ζ (z r)) = 0 := by
      intro z hz
      simp only [← torsionEvalHom_apply D.tor]
      induction hz using Submodule.span_induction with
      | mem k hk =>
        obtain ⟨y, hy, hk⟩ := hk
        simp only [torsionEvalHom_apply]
        rw [← value_eq_generatorValueRow_dotProduct D hφ hk, h0 y hy]
      | zero => simp [dotProduct]
      | add a b _ _ ha hb =>
        simp only [dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      | smul c a _ ha =>
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (torsionEvalHom D.tor c),
          ← Finset.mul_sum] at ha ⊢
        rw [ha, mul_zero]
    have h2 : (al p s ab ψ N).SpanOfValuesAt ζ ≤ LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] (generatorValueRow s φ)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      exact h1 z hz
    exact fun z hz => h2 hz

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
