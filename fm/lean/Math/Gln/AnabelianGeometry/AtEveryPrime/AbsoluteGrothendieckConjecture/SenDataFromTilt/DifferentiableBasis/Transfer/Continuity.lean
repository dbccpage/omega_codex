import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DensePowers

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dense_closed_atEveryPrime (hp3 : 2 ≤ p) {S : Set (baseGaloisGroup p)} (hS : IsClosed S)
    {H' : Subgroup (baseGaloisGroup p)} (hSH : S ⊆ H') (hmul : ∀ σ ∈ S, ∀ τ ∈ S, σ * τ ∈ S)
    (hker : ∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → σ ∈ S) {g : baseGaloisGroup p} (hg : g ∈ S)
    (hg1 : ‖((inertiaCyclotomicChar p g : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    ∀ σ ∈ H', ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ ‖((inertiaCyclotomicChar p g : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ →
      σ ∈ S := by
  intro σ hσ hσg
  have hp1 := p_one_lt p
  set χ' : baseGaloisGroup p → ℤ_[p] := fun σ => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) with hχ'
  have hχc : Continuous χ' := inertiaCyclotomicChar_cont (p := p)
  have hpow : ∀ x : ℕ, g ^ x ∈ S := by
    intro x
    induction x with
    | zero => rw [pow_zero]; exact hker 1 (one_mem _) (map_one _)
    | succ x ih => rw [pow_succ]; exact hmul _ ih _ hg
  have hd := fun L => AbsoluteGrothendieck.SenOperatorRankOne.A.natPowersApproximate_holds_atEveryPrime p hp3 (χ' g) (χ' σ) hg1 hσg L
  choose x hx using hd
  have hχpow : ∀ y : ℕ, χ' (g ^ y) = χ' g ^ y := fun y => by
    simp only [hχ', map_pow, Units.val_pow_eq_pow_val]
  have htend : Tendsto (fun L => χ' (g ^ x L)) atTop (𝓝 (χ' σ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun L : ℕ => ‖χ' g - 1‖ * ((p : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)).const_mul
        ‖χ' g - 1‖
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) h0
    rw [hχpow, ← norm_neg, neg_sub]; exact hx L
  have hcpt : IsCompact S := hS.isCompact
  obtain ⟨τ, hτS, hcl⟩ := hcpt.exists_clusterPt (f := map (fun L => g ^ x L) atTop)
    (by rw [le_principal_iff, mem_map]; exact Eventually.of_forall (fun L => hpow _))
  have hcl2 : ClusterPt (χ' τ) (𝓝 (χ' σ)) :=
    hcl.map hχc.continuousAt (by rw [tendsto_map'_iff]; exact htend)
  have heq : χ' τ = χ' σ := eq_of_nhds_neBot hcl2
  have hker1 : inertiaCyclotomicChar p (σ * τ⁻¹) = 1 := by
    have hu : inertiaCyclotomicChar p τ = inertiaCyclotomicChar p σ := Units.ext heq
    rw [map_mul, map_inv, hu, mul_inv_cancel]
  have hστ : σ * τ⁻¹ ∈ S := hker _ (mul_mem hσ (inv_mem (hSH hτS))) hker1
  have := hmul _ hστ _ hτS
  simpa using this

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
