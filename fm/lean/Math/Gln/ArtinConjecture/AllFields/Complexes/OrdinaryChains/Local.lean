import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
open Topology
namespace ArtinAllFields.Cx.Lc
variable {N : ℕ} {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [AddCommGroup W']
  [Module R' W'] {S : Set (Pl K)} {U U' : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} {f : GA K N → W}

theorem mem_coef : f ∈ coef S U π ↔ (∀ x, (fun a => f (x * part S a)) ∈ π) ∧ (∀ u ∈ U, ∀ a, f (a * part Sᶜ u) = f a) ∧
    (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) ∧ ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → f a = 0 := .rfl

theorem coef_mono {π' : Submodule R (GA K N → W)} (hU : U' ≤ U) (hπ : π ≤ π') : coef S U π ≤ coef S U' π' :=
  fun _ h => ⟨fun x => hπ (h.1 x), fun u m => h.2.1 u (hU m), h.2.2⟩

variable (h : f ∈ coef S U π)
include h

theorem coef_level : ∃ q : ℕ, q ≠ 0 ∧ ∀ x ∈ cong q K N, ∀ a, f (x * a) = f a := hasBasis_cong.eventually_iff.1 h.2.2.1

theorem coef_smooth : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun a =>
  (((continuous_mul_const a⁻¹).tendsto' a 1 (by simp)).eventually h.2.2.1).mono fun x e => by simpa using e a

theorem coef_translate (g : GA K N) : (fun a => f (g * a)) ∈ coef S U π := by
  obtain ⟨h1, h2, h3, C, c, h4⟩ := h
  refine ⟨fun x => by simpa only [mul_assoc] using h1 (g * x), fun u m a => by simpa only [mul_assoc] using h2 u m (g * a), ?_,
    _, c.image (continuous_const_mul (part Sᶜ g)⁻¹), fun a k => h4 _ fun m => k ⟨_, m, by simp⟩⟩
  exact (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually h3).mono fun x e a => by simpa [mul_assoc] using e (g * a)

theorem coef_pointwise {π' : Submodule R' (GA K N → W')} (φ : GA K N → W → W') (zero : ∀ a, φ a 0 = 0)
    (right : ∀ u ∈ U, ∀ a, φ (a * part Sᶜ u) = φ a) (left : ∀ᶠ x in 𝓝 1, ∀ a, φ (x * a) = φ a)
    (mem : ∀ x, ∀ g ∈ π, (fun a => φ (x * part S a) (g a)) ∈ π') : (fun a => φ a (f a)) ∈ coef S U π' := by
  obtain ⟨h1, h2, h3, C, c, h4⟩ := h
  exact ⟨fun x => mem x _ (h1 x), fun u m a => by simp only [right u m, h2 u m], (left.and h3).mono fun x e a => by simp only [e.1, e.2],
    C, c, fun a k => by simp only [h4 a k, zero]⟩

theorem coef_finite (o : IsOpen (U' : Set (GA K N))) : ∃ T : Finset (GA K N), ∀ a, f a ≠ 0 → ∃ t ∈ T, t⁻¹ * part Sᶜ a ∈ U' := by
  obtain ⟨C, c, e⟩ := h.2.2.2
  obtain ⟨T, hT⟩ := c.elim_finite_subcover _ (fun t : GA K N => o.preimage (continuous_const_mul t⁻¹)) fun t _ => Set.mem_iUnion.2 ⟨t, by simp⟩
  exact ⟨T, fun a k => by simpa using hT (not_imp_comm.1 (e a) k)⟩

end ArtinAllFields.Cx.Lc
