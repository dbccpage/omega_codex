import Mathlib
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy

noncomputable section

open Filter Topology

namespace PadicSections
namespace G

private theorem exists_conj_mem_closure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group Y]
    [IsTopologicalGroup Y] [CompactSpace Y] (A B : Set (X × Y)) (g : X) (x : Y)
    (hA : (g, x) ∈ closure A) (U : Set X) (hU : U ∈ 𝓝 g)
    (h : ∀ g' x', (g', x') ∈ A → g' ∈ U → ∃ σ : Y, (g', σ⁻¹ * x' * σ) ∈ B) :
    ∃ c : Y, (g, c⁻¹ * x * c) ∈ closure B := by
  classical
  have : (𝓝[A] (g, x)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hA
  let s : X × Y → Y := fun p =>
    if hp : ∃ σ : Y, (p.1, σ⁻¹ * p.2 * σ) ∈ B then hp.choose else 1
  have hev : ∀ᶠ p in 𝓝[A] (g, x), (p.1, (s p)⁻¹ * p.2 * s p) ∈ B := by
    have h1 : ∀ᶠ p in 𝓝[A] (g, x), p ∈ A := self_mem_nhdsWithin
    have h2 : ∀ᶠ p in 𝓝[A] (g, x), p.1 ∈ U :=
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hU
    filter_upwards [h1, h2] with p hp1 hp2
    have hex : ∃ σ : Y, (p.1, σ⁻¹ * p.2 * σ) ∈ B := h p.1 p.2 hp1 hp2
    simp only [s, dif_pos hex]
    exact hex.choose_spec
  let 𝒰 : Ultrafilter (X × Y) := Ultrafilter.of (𝓝[A] (g, x))
  have h𝒰 : (𝒰 : Filter (X × Y)) ≤ 𝓝[A] (g, x) := Ultrafilter.of_le _
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map s) (by simp)
  refine ⟨c, ?_⟩
  have ht1 : Tendsto (fun p : X × Y => p) 𝒰 (𝓝 (g, x)) := h𝒰.trans nhdsWithin_le_nhds
  have ht2 : Tendsto s 𝒰 (𝓝 c) := hc
  have ht : Tendsto (fun p : X × Y => (p.1, (s p)⁻¹ * p.2 * s p)) 𝒰 (𝓝 (g, c⁻¹ * x * c)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact (continuous_fst.tendsto _).comp ht1
    · exact ((ht2.inv.mul ((continuous_snd.tendsto _).comp ht1)).mul ht2)
  exact mem_closure_of_tendsto ht (h𝒰 hev)

theorem ConjugationAuxiliaryProofs.compactConjugateLimit_holds : PadicSections.G.LevelZeroConjugationFacts.CompactConjugateLimit := by
  intro X Y ι _ _ _ _ _ _ _ _ A B g x hB hA hstep
  let C : ι → Set Y := fun S => {c : Y | (g, c⁻¹ * x * c) ∈ closure (B S)}
  have hcont : Continuous (fun c : Y => (g, c⁻¹ * x * c)) := by fun_prop
  have hclosed : ∀ S, IsClosed (C S) := fun S => isClosed_closure.preimage hcont
  have hne : ∀ S, (C S).Nonempty := by
    intro S
    obtain ⟨S', U, hU, h⟩ := hstep S
    exact exists_conj_mem_closure (A S') (B S) g x (hA S') U hU h
  have hdir : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, fun c hc => closure_mono (hB hik) hc, fun c hc => closure_mono (hB hjk) hc⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun S => (hclosed S).isCompact) hclosed
  exact ⟨c, fun S => Set.mem_iInter.mp hc S⟩

end G
end PadicSections

end
