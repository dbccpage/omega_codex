import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

private theorem isT_conj {I : Type} {A : Set I} {a a' : M I} {g τ : G (M I)}
    (hτ : τ ∈ P a a') (h : IsClusterTwist A a g) : IsClusterTwist A a' (τ * g * τ⁻¹) := by
  obtain ⟨b, γ, hγ, t, ht, rfl⟩ := h
  exact ⟨b, γ, hγ, τ * t, P.mul hτ ht, by group⟩

theorem CuspLoopStars.cuspLoopStar_holds : CuspLoopStars.STm := by
  intro hB hS I _ hI a
  obtain ⟨ρ, x, ℓ, T, h1, h2, h3, h4⟩ := hS I hI
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have := (hB.cn (Option I)).2.1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∈ P (inc ρ x) a := ⟨_, cls_mem (PathConnectedSpace.somePath _ _)⟩
  refine ⟨fun i => τ * profinitePathMap (inc ρ) (ℓ i) * τ⁻¹, fun w => τ * T w * τ⁻¹,
    fun i => isT_conj hτ (((hB.on I).2 ρ x).2.2.1 i _ (h1 i)), fun w => isT_conj hτ (h2 w),
    fun i w h => (h3 i w h).map (MulAut.conj τ), fun g hg h0 => ?_⟩
  obtain ⟨h, hh, e⟩ := (hB.ex I ρ x x).surjOn (a := τ⁻¹ * g * τ)
    ⟨P.mul (P.mul (P.inv hτ) (mem_Pi.1 hg)) hτ, by rw [map_mul, map_mul, h0, mul_one, ← map_mul, inv_mul_cancel, map_one]⟩
  have eg : g = τ * profinitePathMap (inc ρ) h * τ⁻¹ := by rw [e]; group
  rw [eg]
  refine P.ind (S := {h | τ * profinitePathMap (inc ρ) h * τ⁻¹ ∈ (Subgroup.closure (Set.range
    fun i => τ * profinitePathMap (inc ρ) (ℓ i) * τ⁻¹)).topologicalClosure})
    ((Subgroup.isClosed_topologicalClosure _).preimage
      ((continuous_const.mul (profinitePathMap (inc ρ)).continuous).mul continuous_const)) (fun p => ?_) hh
  refine Subgroup.le_topologicalClosure _ ?_
  have hle : Subgroup.closure (Set.range ℓ) ≤ (Subgroup.closure (Set.range
      fun i => τ * profinitePathMap (inc ρ) (ℓ i) * τ⁻¹)).comap
      ((MulAut.conj τ).toMonoidHom.comp (profinitePathMap (inc ρ)).toMonoidHom) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_comap.2 (Subgroup.subset_closure ⟨i, rfl⟩)
  exact hle (h4 p)

end PadicSections.GrothendieckTeichmullerTheory
