import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Decomposition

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

theorem annihilates_iff_mem_radical_at_trivial_character (hH : sh_H W N g h s ab ψ) (x : Fin (al p s ab ψ N).R → ℂ_[p]) :
    ((∀ z ∈ (al p s ab ψ N).SpanOfValuesAt 1, x ⬝ᵥ z = 0) ∧ ∀ z ∈ (al p s ab ψ N).orthogonalComplementAt 1, x ⬝ᵥ z = 0) ↔
      ∃ φ ∈ Rad p W N, x = fun r => (φ : W → ℂ_[p]) (s ((eG g).symm r)) := by
  classical
  set Ξ0 : Set (Fin h → ℂ_[p]) := {ζ | ζ ∈ Lev p h 0 ∧ ∀ v ∈ W, ev p ζ (th p (ab v)) = 1} with hΞ0
  have hL : sh_L W ab W 0 Ξ0 := ⟨le_rfl, fun v hv _ => hv, rfl⟩
  have hf := sh_fin hL
  haveI : Fintype Ξ0 := hf.fintype
  have h1 : (1 : Fin h → ℂ_[p]) ∈ Ξ0 := sh_one_mem hL
  have hall : ∀ i : Ξ0, i = ⟨1, h1⟩ := by
    intro i
    apply Subtype.ext
    funext j
    have := i.2.1 j
    simpa using this
  haveI : Unique Ξ0 := ⟨⟨⟨1, h1⟩⟩, hall⟩
  obtain ⟨r, -, -, -, hrd, hval⟩ := sh_decomp hH hL
  have hd1 : (al p s ab ψ N).dz 1 = 0 := (boundary_at_point_eq_zero_iff _ hH.Ok ap_tor_one).2 rfl
  have hρ1 : (al p s ab ψ N).ρz 1 = 0 := (sh_r_rho_d _ hH.Ok ap_tor_one).2 hd1
  have hX : ∀ y, y ∈ sh_X (al p s ab ψ N) 1 := by
    intro y
    rw [sh_X, sh_mem_ann]
    intro z hz
    rw [hρ1, Submodule.span_singleton_eq_bot.2 rfl] at hz
    rw [(Submodule.mem_bot _).1 hz, dotProduct_zero]
  have hpi : (fun _ : Ξ0 => x) ∈ sh_pi (fun i : Ξ0 => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])) := by
    rw [sh_mem_pi]
    intro i
    rw [hall i]
    exact hX x
  have hs : ∑ i : Ξ0, r i ((fun _ : Ξ0 => x) i) = r ⟨1, h1⟩ x := by
    rw [Fintype.sum_unique, hall default]
  have key := hrd _ hpi
  rw [hs] at key
  have hann : (fun _ : Ξ0 => x) ∈ sh_pi (fun i : Ξ0 =>
      sh_ann ((al p s ab ψ N).SpanOfValuesAt (i : Fin h → ℂ_[p]) ⊔ (al p s ab ψ N).orthogonalComplementAt (i : Fin h → ℂ_[p]))) ↔
      x ∈ sh_ann ((al p s ab ψ N).SpanOfValuesAt 1 ⊔ (al p s ab ψ N).orthogonalComplementAt 1) := by
    rw [sh_mem_pi]
    exact ⟨fun h' => h' ⟨1, h1⟩, fun h' i => by rw [hall i]; exact h'⟩
  rw [hann, sh_ann_sup, Submodule.mem_inf, sh_mem_ann, sh_mem_ann] at key
  obtain ⟨φ, hφ, hxφ, hrφ⟩ := hval ⟨1, h1⟩ x (hX x)
  have hrφ' : ((r ⟨1, h1⟩ x : ContinuousPadicComplexHoms p W) : W → ℂ_[p]) = φ := by
    funext m
    exact hrφ m
  constructor
  · intro hx
    refine ⟨r ⟨1, h1⟩ x, key.2 hx, ?_⟩
    rw [hrφ']
    exact hxφ
  · rintro ⟨φ', hφ'R, rfl⟩
    apply key.1
    have hlev : ∀ i, (1 : Fin h → ℂ_[p]) i ^ p ^ 0 = 1 := fun i => by simp
    have hcoc : ProPSurfaceGroupDuality.IsCoc (sh_chi W ψ 1) (φ' : W → ℂ_[p]) := by
      refine ⟨(φ'.2 : isContinuousHomToCp p W _).1, fun v w => ?_⟩
      rw [(φ'.2 : isContinuousHomToCp p W _).2 v w, sh_chi_th hH.C ap_tor_one v, sh_ev_one, one_mul]
    have := TorsionPointWeights.isCoc_eq_of_eq_on_generators₂ hH.Wo (TorsionPointWeights.proP_of_isOpen_subgroup₂ hH.P hH.Wo) hH.S hH.C hlev _ (sh_chi_spec ψ ap_tor_one) hφ hcoc (fun j => ?_)
    · have hr : r ⟨1, h1⟩ (fun r => (φ' : W → ℂ_[p]) (s ((eG g).symm r))) = φ' := by
        apply Subtype.ext
        exact hrφ'.trans this
      exact (congrArg (· ∈ Rad p W N) hr).mpr hφ'R
    · have := congrFun hxφ ((eG g) j)
      simp only [Equiv.symm_apply_apply] at this
      exact this.symm


end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
