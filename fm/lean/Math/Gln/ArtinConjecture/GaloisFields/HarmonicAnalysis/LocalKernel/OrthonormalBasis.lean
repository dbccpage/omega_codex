import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.GramSchmidt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem exists_orthonormal_basis_adapted_filtration (E : ℕ → Submodule ℂ (G → ℂ)) (hE : Monotone E) (hc : ∀ k, ∀ f ∈ E k, Continuous f)
    (hd : ∀ k, Module.Finite ℂ (E k)) (L : ℕ) :
    ∃ (d : ℕ) (e : Fin d → G → ℂ) (j : Fin d → ℕ), (∀ a, j a ≤ L ∧ e a ∈ E (j a)) ∧
      (∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0) ∧
      (∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k})) := by
  classical
  let C : C(G, ℂ) →ₗ[ℂ] (G → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  let T : C(G, ℂ) →ₗ[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ).toLinearMap
  have hT : Function.Injective T := ContinuousMap.toLp_injective μ
  let Ec : ℕ → Submodule ℂ C(G, ℂ) := fun k => (E k).comap C
  have hEc : ∀ k, (Ec k).map C = E k := by
    intro k; apply le_antisymm (Submodule.map_comap_le _ _)
    intro f hf; exact ⟨⟨f, hc k f hf⟩, hf, rfl⟩
  let V : ℕ → Submodule ℂ (Lp ℂ 2 μ) := fun k => (Ec k).map T
  have hVm : Monotone V := fun a b h => Submodule.map_mono (Submodule.comap_mono (hE h))
  have hVf : ∀ k, FiniteDimensional ℂ (V k) := by
    intro k
    haveI := hd k
    have : Module.Finite ℂ (Ec k) := by
      refine Module.Finite.of_injective ((C.comp (Ec k).subtype).codRestrict (E k) (fun x => x.2)) ?_
      intro x y h
      exact Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
    exact Module.Finite.map _ _
  obtain ⟨d, b, j, hon, hj, hsp⟩ := gs V hVm hVf L
  have hex : ∀ a, ∃ f ∈ Ec (j a), T f = b a := fun a => (hj a).2
  choose f hf1 hf2 using hex
  refine ⟨d, fun a => ⇑(f a), j, fun a => ⟨(hj a).1, hf1 a⟩, ?_, ?_⟩
  · intro a a'
    have h := ContinuousMap.inner_toLp μ (f a') (f a)
    have h2 : T (f a') = b a' := hf2 a'
    have h3 : T (f a) = b a := hf2 a
    change ⟪T (f a'), T (f a)⟫_ℂ = _ at h
    rw [h2, h3, orthonormal_iff_ite.mp hon] at h
    rw [← h]; simp only [eq_comm]
  · intro k hk
    have h1 : Ec k = Submodule.span ℂ (f '' {a | j a ≤ k}) := by
      apply Submodule.map_injective_of_injective hT
      rw [Submodule.map_span, ← Set.image_comp]
      have : (T ∘ f) = b := funext hf2
      rw [this, ← hsp k hk]
    rw [← hEc k, h1, Submodule.map_span, ← Set.image_comp]
    rfl

end ArtinGaloisProofs.LocalKernelBound
