import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def toTopSubgroupHom₂ (V : Subgroup F) : V →* (⊤ : Subgroup V) where
  toFun x := ⟨x, trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_toTopSubgroupHom (V : Subgroup F) : Continuous (toTopSubgroupHom₂ V) :=
  Continuous.subtype_mk continuous_id _

theorem toTopSubgroupHom_coe (V : Subgroup F) (x : (⊤ : Subgroup V)) : toTopSubgroupHom₂ V (x : V) = x := rfl

theorem comp_toTopSubgroupHom_mem_coboundary_iff (V : Subgroup F) (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (f : (⊤ : Subgroup V) → ℂ_[p]) :
    (fun v => f (toTopSubgroupHom₂ V v)) ∈ coboundarySubmodule p V (ψ.comp (toTopSubgroupHom₂ V)) ↔ f ∈ coboundarySubmodule p ⊤ ψ := by
  unfold coboundarySubmodule
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun x => congrFun hc (x : V)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun v => congrFun hc (toTopSubgroupHom₂ V v)⟩

theorem comp_toTopSubgroupHom_mem_crossedHom_iff (V : Subgroup F) (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (f : (⊤ : Subgroup V) → ℂ_[p]) :
    (fun v => f (toTopSubgroupHom₂ V v)) ∈ crossedHomSubmodule p V (ψ.comp (toTopSubgroupHom₂ V)) ↔ f ∈ crossedHomSubmodule p ⊤ ψ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.comp continuous_subtype_val, fun x y => h2 (x : V) (y : V)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.comp (continuous_toTopSubgroupHom V), fun x y => h2 (toTopSubgroupHom₂ V x) (toTopSubgroupHom₂ V y)⟩

variable {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
  {H1 : Subgroup (padicInertiaSubgroup p)} {h10 : H1 ≤ H0} (hK : actionPreservesSubgroup p ρ H1 V) (ρ1 : H1 →* MulAut V)
  (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
include hK hρ1

theorem twistedEquivarianceDefect_comp_toTopSubgroupHom (σ : H1) (k : ℤ) (f : (⊤ : Subgroup V) → ℂ_[p]) :
    twistedEquivarianceDefect p ρ V ⟨σ, h10 σ.2⟩ k (fun v => f (toTopSubgroupHom₂ V v)) =
      fun v => twistedEquivarianceDefect p ρ1 ⊤ σ k f (toTopSubgroupHom₂ V v) := by
  funext v
  have h1 : ρ ⟨σ, h10 σ.2⟩ (v : F) ∈ V := (hK ⟨σ, h10 σ.2⟩ σ.2 v).2 v.2
  have h2 : ρ1 σ ((toTopSubgroupHom₂ V v : (⊤ : Subgroup V)) : V) ∈ (⊤ : Subgroup V) := Subgroup.mem_top _
  unfold twistedEquivarianceDefect
  rw [dif_pos h1, dif_pos h2]
  have e : toTopSubgroupHom₂ V ⟨ρ ⟨σ, h10 σ.2⟩ (v : F), h1⟩ =
      ⟨ρ1 σ ((toTopSubgroupHom₂ V v : (⊤ : Subgroup V)) : V), h2⟩ :=
    Subtype.ext (Subtype.ext (hρ1 σ v).symm)
  beta_reduce
  rw [e]

theorem hasCohomologyWeights_comp_toTopSubgroupHom (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (m : ℕ) (ks : Fin m → ℤ)
    (hW : HasCohomologyWeights p ρ1 ⊤ ψ m ks) : HasCohomologyWeights p ρ V (ψ.comp (toTopSubgroupHom₂ V)) m ks := by
  obtain ⟨H, hHo, hH1, hKC, φ, hφZ, hli, hsp, htw⟩ := hW
  have hsum : ∀ c : Fin m → ℂ_[p], (∑ i, c i • fun v => φ i (toTopSubgroupHom₂ V v)) =
      fun v => (∑ i, c i • φ i) (toTopSubgroupHom₂ V v) := by
    intro c
    funext v
    simp [Finset.sum_apply]
  refine ⟨H, hHo, hH1.trans h10, ⟨fun σ hσ => hK σ (hH1 hσ), fun σ hσ v h => ?_⟩,
    fun i v => φ i (toTopSubgroupHom₂ V v), fun i => (comp_toTopSubgroupHom_mem_crossedHom_iff p V ψ _).2 (hφZ i), fun c hc => ?_,
    fun f hf => ?_, fun σ hσ i => ?_⟩
  · have h2 := hKC.2 ⟨σ, hH1 hσ⟩ hσ (toTopSubgroupHom₂ V v) (Subgroup.mem_top _)
    have e : toTopSubgroupHom₂ V ⟨ρ σ (v : F), h⟩ =
        ⟨ρ1 ⟨σ, hH1 hσ⟩ ((toTopSubgroupHom₂ V v : (⊤ : Subgroup V)) : V), Subgroup.mem_top _⟩ :=
      Subtype.ext (Subtype.ext (hρ1 ⟨σ, hH1 hσ⟩ v).symm)
    show ((ψ (toTopSubgroupHom₂ V ⟨ρ σ (v : F), h⟩) : ℂ_[p]ˣ) : ℂ_[p]) = _
    rw [e]
    exact h2
  · rw [hsum] at hc
    exact hli c ((comp_toTopSubgroupHom_mem_coboundary_iff p V ψ _).1 hc)
  · obtain ⟨c, hc⟩ := hsp (fun x => f (x : V)) ((comp_toTopSubgroupHom_mem_crossedHom_iff p V ψ _).1 hf)
    refine ⟨c, ?_⟩
    rw [hsum]
    exact (comp_toTopSubgroupHom_mem_coboundary_iff p V ψ _).2 hc
  · have h2 := (comp_toTopSubgroupHom_mem_coboundary_iff p V ψ _).2 (htw ⟨σ, hH1 hσ⟩ hσ i)
    rw [← twistedEquivarianceDefect_comp_toTopSubgroupHom p hK ρ1 hρ1] at h2
    exact h2

theorem weights_top_of_weights_subgroup (S : Finset ℤ) (hW : HasWeightsIn₂ p ρ V S) : HasWeightsIn₂ p ρ1 ⊤ S := by
  classical
  intro ψ hψ m ks hH
  have h1 := hW (ψ.comp (toTopSubgroupHom₂ V)) ⟨hψ.1.comp_continuous (continuous_toTopSubgroupHom V),
    hψ.2.imp fun n hn v => hn (toTopSubgroupHom₂ V v)⟩ m ks (hasCohomologyWeights_comp_toTopSubgroupHom p hK ρ1 hρ1 ψ m ks hH)
  refine ⟨h1.1, ?_⟩
  have e : ψ.comp (toTopSubgroupHom₂ V) = 1 ↔ ψ = 1 :=
    ⟨fun h => MonoidHom.ext fun x => DFunLike.congr_fun h (x : V), fun h => by rw [h]; rfl⟩
  have h2 := h1.2
  simp only [e] at h2
  convert h2
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
