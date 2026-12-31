import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.Ch

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

variable (R M) in
def Dom : Prop := ∃ (H : M →ₗ[R] M) (F : Submodule R M), F.FG ∧ Deg 1 H ∧ ∀ x, x - d (H x) - H (d x) ∈ F

theorem Dom.finite_homology [IsNoetherianRing R] (h : IsDifferentialGraded R M) (D : Dom R M) (i : ℤ) :
    Module.Finite R (h.cx.homology i) := by
  obtain ⟨H, F, fg, dH, mem⟩ := D
  have : Module.Finite R F := Module.Finite.iff_fg.2 fg
  let K := h.cx
  let G : Submodule R (K.cycles i) := F.comap ((h.val i) ∘ₗ (K.iCycles i).hom)
  have inj : Function.Injective ((K.iCycles i).hom) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Module.Finite R G := by
    refine Module.Finite.of_injective (S := R) (N := F) (σ := RingHom.id R) (σ' := RingHom.id R) ⟨⟨fun z => ⟨h.val i ((K.iCycles i).hom z.1), z.2⟩, ?_⟩, ?_⟩ ?_
    · intro a b; ext; simp
    · intro r a; ext; simp
    · intro a b e
      apply Subtype.ext; apply inj; apply h.val_injective
      simpa using congrArg Subtype.val e
  have surj : Function.Surjective ((K.homologyπ i).hom ∘ₗ G.subtype) := by
    intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance y
    set x := (K.iCycles i).hom z
    have dx : d (h.val i x) = 0 := by
      have e := congrArg (fun f => (ModuleCat.Hom.hom f) z) (K.iCycles_d i (i + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at e
      rw [← h.val_d rfl, e, map_zero]
    have hm : H (h.val i x) ∈ h.term (i - 1) := by
      have := dH (h.val_mem x)
      change H (h.val i x) ∈ DifferentialGrading.X (-(i - 1))
      convert this using 2; ring
    let w : K.X (i - 1) := ⟨H (h.val i x), hm⟩
    refine ⟨⟨z - (K.toCycles (i - 1) i).hom w, ?_⟩, ?_⟩
    · change h.val i ((K.iCycles i).hom (z - (K.toCycles (i - 1) i).hom w)) ∈ F
      have e1 : (K.iCycles i).hom ((K.toCycles (i - 1) i).hom w) = (K.d (i - 1) i).hom w := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.toCycles_i]
      rw [map_sub, e1, map_sub, h.val_d (by ring)]
      have := mem (h.val i x)
      rw [dx, map_zero, sub_zero] at this
      exact this
    · change (K.homologyπ i).hom (z - (K.toCycles (i - 1) i).hom w) = (K.homologyπ i).hom z
      rw [map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.toCycles_comp_homologyπ]
      simp
  exact Module.Finite.of_surjective _ surj

theorem Dom.of_retract {f : M →ₗ[R] N} {g : N →ₗ[R] M} (hf : IsHom 0 f) (hg : IsHom 0 g) (ht : Htpy R 0 (g ∘ f) id)
    (D : Dom R N) : Dom R M := by
  obtain ⟨H, F, fg, dH, mem⟩ := D
  obtain ⟨k, dk, ek⟩ := ht
  refine ⟨g ∘ₗ H ∘ₗ f - k, F.map g, fg.map g, ?_, fun x => ?_⟩
  · intro n x hx
    have h1 : g (H (f x)) ∈ DifferentialGrading.X (n + 1) := by
      have := hg.deg (dH (hf.deg hx)); simpa using this
    have h2 : k x ∈ DifferentialGrading.X (n + 1) := by simpa using dk hx
    simpa using sub_mem h1 h2
  · have e := ek x
    simp only [Function.comp_apply, id] at e
    have : x - d ((g ∘ₗ H ∘ₗ f - k) x) - (g ∘ₗ H ∘ₗ f - k) (d x) = g (f x - d (H (f x)) - H (d (f x))) := by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ← hg.comm, ← hf.comm]
      have e' : g (f x) = x + d (k x) + k (d x) := by rw [sub_eq_iff_eq_add] at e; rw [e]; abel
      rw [e']; abel
    rw [this]
    exact ⟨_, mem _, rfl⟩

end ArtinAllFieldsProofs.NeatLevelResolution
