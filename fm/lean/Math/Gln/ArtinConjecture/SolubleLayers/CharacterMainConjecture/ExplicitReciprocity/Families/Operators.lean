import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
open Symb
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {𝒢 ι κ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] {α : Char p 𝒢 → M p ι}

namespace Ops
theorem on_unit (χ : Char p 𝒢) (art : Kˣ →ₜ* 𝒢) {a : K} (h : a ≠ 0) : χ.on art a = χ.toC (art (.mk0 a h)) := by
  simp [Char.on, h]

theorem norm_on (χ : Char p 𝒢) (art : Kˣ →ₜ* 𝒢) {a : K} (h : a ≠ 0) : ‖χ.on art a‖ = 1 := by
  rw [on_unit χ art h, Char.norm_toC]

theorem form_mem (ν : Char p 𝒢 → M p ι →L[ℂ_[p]] ℂ_[p]) (h : ∀ a, (ν · (.single a)) ∈ iwasawaFunctionRing₂ 𝒢 R) (hα : IsFam R α) :
    (fun χ => ν χ (α χ)) ∈ iwasawaFunctionRing₂ 𝒢 R := by
  have : HasSum (fun a => (α · a) * (ν · (.single a))) fun χ => ν χ (α χ) :=
    Pi.hasSum.2 fun χ => by simpa using (ν χ).hasSum (M.hasSum_single (α χ))
  exact iwasawaFunctionRing₂.isClosed.mem_of_tendsto this (.of_forall fun s => sum_mem fun a _ => mul_mem (hα a) (h a))

theorem op_mem (f : Char p 𝒢 → M p ι →L[ℂ_[p]] M p κ) (h : ∀ a, IsFam R (f · (.single a))) (hα : IsFam R α) :
    IsFam R fun χ => f χ (α χ) := fun b => form_mem (fun χ => ev b ∘L f χ) (h · b) hα

theorem over_mem {f : M p ι →L[ℂ_[p]] M p κ} (h : M.IsOver R f) (hα : IsFam R α) : IsFam R fun χ => f (α χ) :=
  op_mem (fun _ => f) (fun a b => iwasawaFunctionRing₂.const_mem (h a b)) hα

theorem smul_mem {f : Char p 𝒢 → ℂ_[p]} (h : f ∈ iwasawaFunctionRing₂ 𝒢 R) (hα : IsFam R α) : IsFam R fun χ => f χ • α χ := fun a => mul_mem h (hα a)

theorem exists_pair {μ : Pole p ι → ℂ_[p]} (h : ∀ a, ‖μ a‖ ≤ 1) :
    ∃ ν : M p ι →L[ℂ_[p]] ℂ_[p], (∀ a, ν (.single a) = μ a) ∧ ∀ α, M.pair μ α = ν α := by
  obtain ⟨ν, e, -⟩ := M.exists_clm (p := p) μ h
  exact ⟨ν, e, fun α => by simpa [M.pair, e, mul_comm] using (ν.hasSum (M.hasSum_single α)).tsum_eq⟩

theorem single_eq (a : Pole p (ι ⊕ κ)) : M.single a = (M.single (poleEquiv a).1).tmul (.single (poleEquiv a).2) := by
  rw [single_tmul]; simp

variable (κ) in
theorem exists_contr (ν : M p ι →L[ℂ_[p]] ℂ_[p]) (h : ∀ a, ‖ν (.single a)‖ ≤ 1) :
    ∃ f : M p (ι ⊕ κ) →L[ℂ_[p]] M p κ, ∀ α β, f (M.tmul α β) = ν α • β := by
  have hb (a : Pole p (ι ⊕ κ)) : ‖ν (.single (poleEquiv a).1) • M.single (poleEquiv a).2‖ ≤ 1 := by
    rw [norm_smul]; exact mul_le_one₀ (h _) (norm_nonneg _) (norm_single _)
  obtain ⟨f, e, -⟩ := M.exists_clm _ hb
  have h1 (a β) : f ((M.single a).tmul β) = ν (.single a) • β := by
    simpa using clm_ext (f ∘L tmulLeftFactor (.single a)) (ν (.single a) • ContinuousLinearMap.id ℂ_[p] (M p κ)) (fun b => by simp [single_tmul, e]) β
  exact ⟨f, fun α β => by simpa using clm_ext (f ∘L tmulRightFactor β) (ν.smulRight β) (fun a => by simp [h1]) α⟩

variable [Fintype ι] [DecidableEq ι] (G : Cover p K ι) (U : Unif p K) {c : ℂ_[p]}

theorem mem_cob {α : M p ι} : α ∈ G.cob U c ↔ ∃ β, c • G.act U.π β - β = α := Iff.rfl

theorem isClosed_cob [Nonempty ι] (hc : ‖c‖ = 1) : IsClosed (G.cob U c : Set (M p ι)) :=
  (AddMonoidHomClass.isometry_of_norm (c • (G.act U.π).toLinearMap - 1) (G.norm_sub_act U hc)).isClosedEmbedding.isClosed_range

theorem mem_cob_of_tendsto [Nonempty ι] (hc : ‖c‖ = 1) {d : ℕ → ℂ_[p]} (hd : ∀ n, ‖d n‖ = 1) (h : Tendsto d atTop (𝓝 c))
    {α : ℕ → M p ι} {β} (hα : Tendsto α atTop (𝓝 β)) (H : ∀ᶠ n in atTop, α n ∈ G.cob U (d n)) : β ∈ G.cob U c := by
  simp only [mem_cob] at H
  obtain ⟨γ, H⟩ := H.choice
  refine (isClosed_cob G U hc).mem_of_tendsto (f := fun n => c • G.act U.π (γ n) - γ n) (hα.congr_dist ?_) (.of_forall fun n => ⟨γ n, rfl⟩)
  have := (tendsto_iff_norm_sub_tendsto_zero.1 h).mul hα.norm
  rw [MulZeroClass.zero_mul] at this
  refine this.congr' (H.mono fun n e => ?_)
  dsimp only
  rw [← e, G.norm_sub_act U (hd n), dist_eq_norm, sub_sub_sub_cancel_right, ← sub_smul, norm_smul, G.norm_act U.ne]

variable {G} in
theorem exists_change (z : P.Roots p) (art : Kˣ →ₜ* 𝒢) {I v v'} (h : G.IsBase I v) (h' : G.IsBase I v') :
    ∃ a : 𝒢, ∀ (χ : Char p 𝒢) k, HasIntegerWeights (χ.on art) k → (∀ i, 1 ≤ k (I i)) →
      G.F z I v' (χ.on art) k - χ.toC a • G.F z I v (χ.on art) k ∈ G.cob U (χ.on art U.π) := by
  obtain ⟨a, ha, rfl⟩ := h.exists_smul h'
  refine ⟨art (.mk0 a ha), fun χ k hχ hk => ?_⟩
  have := Submodule.smul_mem _ (∏ τ, G.per z (a • v) τ ^ k τ) (h.frac_smul_base U hχ hk ha)
  rw [smul_sub, smul_smul] at this
  rw [Cover.F, Cover.F, smul_smul]
  have h0 : ∏ τ : Emb p K, τ a ^ k τ ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((map_ne_zero τ).2 ha)
  have e : (∏ τ, G.per z (a • v) τ ^ k τ) * smooth (χ.on art) k a = χ.toC (art (.mk0 a ha)) * ∏ τ, G.per z v τ ^ k τ := by
    simp only [G.per_smul z ha, mul_zpow, Finset.prod_mul_distrib, smooth, algChar, on_unit χ art ha]
    field_simp
  rwa [e] at this

end Ops
end ArtinSoluble.C.Rec
