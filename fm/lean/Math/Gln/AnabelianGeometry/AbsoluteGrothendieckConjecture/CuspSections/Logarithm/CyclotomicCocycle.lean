import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.AffineRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem log_kappa {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [T2Space V] (ρ : H →* MulAut V)
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hact : isJointlyContinuousAction p H V ρ)
    (e : Multiplicative ℤ_[p] →* V) (he : Continuous e) (hinj : Function.Injective e)
    (hρe : Near p H (fun σ => ρ σ (e (Multiplicative.ofAdd 1)) =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))))
    (f : H → V) (hf : Coc p ρ f) (hfr : Near p H (fun σ => f σ ∈ e.range))
    (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) :
    ∃ (H5 : Subgroup (padicInertiaSubgroup p)) (κ : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H5 : Set (padicInertiaSubgroup p)) ∧ H5 ≤ H1 ∧
      H5 ≤ H ∧ (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H5 → f σ = e (Multiplicative.ofAdd (κ σ))) ∧
      (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H5 → ∀ a : ℤ_[p], ρ σ (e (Multiplicative.ofAdd a)) =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a))) ∧
      (∀ σ ∈ H5, ∀ τ ∈ H5, κ (σ * τ) = κ σ + inertiaCyclotomicCharVal p σ * κ τ) ∧
      ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H5 → (p : ℤ_[p]) ^ k ∣ κ σ := by
  classical
  obtain ⟨H2, o2, le2, h2⟩ := hρe
  obtain ⟨H3, o3, le3, hfc, hfm⟩ := hf
  obtain ⟨H4, o4, le4, h4⟩ := hfr
  set κ : padicInertiaSubgroup p → ℤ_[p] := fun σ =>
    if h : σ ∈ H then Multiplicative.toAdd (Function.invFun e (f ⟨σ, h⟩)) else 0 with hκdef
  have hfe : ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H4 → f σ = e (Multiplicative.ofAdd (κ σ)) := by
    intro σ hσ
    have : κ σ = Multiplicative.toAdd (Function.invFun e (f σ)) := by
      simp only [hκdef, σ.2, dif_pos]
    rw [this, ofAdd_toAdd, Function.invFun_eq (h4 σ hσ)]
  have hρa : ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ a : ℤ_[p], ρ σ (e (Multiplicative.ofAdd a)) =
      e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) := by
    intro σ hσ a
    have hc : Continuous (ρ σ) := hact.comp (Continuous.prodMk_right σ)
    have := CuspGroups₂.grp_loc_ext p (ρ σ) hc e he (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) 1 (by
      rw [h2 σ hσ]; simp) a
    simpa using this
  refine ⟨H1 ⊓ H2 ⊓ H3 ⊓ H4, κ, ((hH1.inter o2).inter o3).inter o4,
    fun σ hσ => hσ.1.1.1, fun σ hσ => le4 hσ.2, fun σ hσ => hfe σ hσ.2,
    fun σ hσ => hρa σ hσ.1.1.2, ?_, ?_⟩
  · intro σ hσ τ hτ
    have hσH : σ ∈ H := le4 hσ.2
    have hτH : τ ∈ H := le4 hτ.2
    have h := hfm ⟨σ, hσH⟩ ⟨τ, hτH⟩ hσ.1.2 hτ.1.2
    rw [hfe ⟨σ, hσH⟩ hσ.2, hfe ⟨τ, hτH⟩ hτ.2, hρa ⟨σ, hσH⟩ hσ.1.1.2,
      hfe (⟨σ, hσH⟩ * ⟨τ, hτH⟩) (H4.mul_mem hσ.2 hτ.2), ← map_mul, ← ofAdd_add] at h
    exact Multiplicative.ofAdd.injective (hinj h)
  · intro k
    have hemb := hH.isOpenEmbedding_subtypeVal
    have hn : 𝓝 (1 : padicInertiaSubgroup p) = Filter.map Subtype.val (𝓝 (1 : H)) :=
      (hemb.map_nhds_eq (1 : H)).symm
    rw [hn, Filter.eventually_map]
    have hS3 : {σ : H | (σ : padicInertiaSubgroup p) ∈ H3} ∈ 𝓝 (1 : H) :=
      (o3.preimage continuous_subtype_val).mem_nhds H3.one_mem
    have hS4 : {σ : H | (σ : padicInertiaSubgroup p) ∈ H4} ∈ 𝓝 (1 : H) :=
      (o4.preimage continuous_subtype_val).mem_nhds H4.one_mem
    have hf1 : f 1 = 1 := by
      have h := hfm 1 1 H3.one_mem H3.one_mem
      rw [mul_one, map_one, MulAut.one_apply] at h
      exact (mul_eq_left.1 h.symm)
    have t1 : Tendsto f (𝓝 (1 : H)) (𝓝 1) := by
      have := (hfc.continuousAt hS3).tendsto
      rwa [hf1] at this
    have t2 : Tendsto (fun σ : H => e (Multiplicative.ofAdd (κ σ))) (𝓝 (1 : H)) (𝓝 (e 1)) := by
      rw [map_one]
      refine t1.congr' ?_
      filter_upwards [hS4] with σ hσ using hfe σ hσ
    have t3 : Tendsto (fun σ : H => Multiplicative.ofAdd (κ σ)) (𝓝 (1 : H)) (𝓝 1) :=
      (he.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.2 t2
    have t4 : Tendsto (fun σ : H => κ σ) (𝓝 (1 : H)) (𝓝 0) :=
      (continuous_toAdd.tendsto 1).comp t3
    filter_upwards [log_dvd_of_tendsto p _ 0 t4 k] with σ hσ _
    simpa using hσ

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
