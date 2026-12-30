import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem comap_eq_of_dominates {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K)
    (W : ValuationSubring L) (hle : ∀ a ∈ V, algebraMap K L a ∈ W)
    (hd : ∀ a : K, V.valuation a < 1 → W.valuation (algebraMap K L a) < 1) :
    W.comap (algebraMap K L) = V := by
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hxW => ?_, fun hx => hle x hx⟩
  by_contra hxV
  have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
  have hinv : x⁻¹ ∈ V.nonunits := (V.inv_mem_nonunits_iff).2 (Or.inr hxV)
  have h1 := hd _ ((V.mem_nonunits_iff).1 hinv)
  have h2 : W.valuation (algebraMap K L x) ≤ 1 := (W.valuation_le_one_iff _).2 hxW
  have h3 : W.valuation (algebraMap K L (x * x⁻¹)) < 1 := by
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2) h1
  rw [mul_inv_cancel₀ hx0, map_one, map_one] at h3
  exact lt_irrefl _ h3

theorem exists_valuationSubring_over_residueMap {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
    (ι : L →+* Ω) (V : ValuationSubring K) (ψ : V →+* Ω) (βL : L)
    (hker : ∀ f : V[X], f.eval₂ ((ι.comp (algebraMap K L)).comp V.subtype) (ι βL) = 0 →
      f.eval₂ ψ (ι βL) = 0)
    (h0 : ∀ a : V, V.valuation (a : K) < 1 → ψ a = 0)
    (hv : ∀ a : V, ψ a = 0 ∨ ∃ n : ℕ, ψ a = ι βL ^ n) :
    ∃ W : ValuationSubring L, W.comap (algebraMap K L) = V ∧
      ∀ (a : V) (c : L), ι c = ψ a → W.valuation (algebraMap K L a - c) < 1 := by
  classical
  set Φ : V[X] →+* L := eval₂RingHom ((algebraMap K L).comp V.subtype) βL with hΦ
  set Ψ : V[X] →+* Ω := eval₂RingHom ψ (ι βL) with hΨ
  have hk : RingHom.ker Φ.rangeRestrict ≤ RingHom.ker Ψ := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have hf' : Φ f = 0 := by
      have := congrArg Subtype.val hf
      simpa using this
    have h2 := congrArg ι hf'
    rw [map_zero, hΦ, coe_eval₂RingHom, hom_eval₂] at h2
    rw [hΨ, coe_eval₂RingHom]
    apply hker
    simpa [RingHom.comp_assoc] using h2
  have hs : Function.Surjective Φ.rangeRestrict := RingHom.rangeRestrict_surjective Φ
  let φ : Φ.range →+* Ω := Φ.rangeRestrict.liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨Ψ, hk⟩
  have hφ : ∀ f, φ (Φ.rangeRestrict f) = Ψ f := fun f =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ f
  have hI : RingHom.ker φ ≠ ⊤ := RingHom.ker_ne_top φ
  obtain ⟨W, hAW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ f : V[X], Ψ f = 0 → W.valuation (Φ f) < 1 := by
    intro f hf
    apply (W.mem_nonunits_iff).1
    apply hIW
    refine ⟨Φ.rangeRestrict f, ?_, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, hf]
  have hC : ∀ a : V, Φ (C a) = algebraMap K L a := fun a => by simp [hΦ]
  have hX : ∀ (a : V) (n : ℕ), Φ (C a - X ^ n) = algebraMap K L a - βL ^ n :=
    fun a n => by simp [hΦ]
  have hcomap : W.comap (algebraMap K L) = V := by
    refine comap_eq_of_dominates V W (fun a ha => ?_) (fun a ha => ?_)
    · have : Φ (C ⟨a, ha⟩) ∈ Φ.range := ⟨_, rfl⟩
      rw [hC] at this
      exact hAW this
    · have haV : a ∈ V := (V.valuation_le_one_iff a).1 ha.le
      have hp : ψ ⟨a, haV⟩ = 0 := h0 ⟨a, haV⟩ ha
      have := hmem (C ⟨a, haV⟩) (by simp [hΨ, hp])
      rwa [hC] at this
  refine ⟨W, hcomap, fun a c hc => ?_⟩
  rcases hv a with h | ⟨n, h⟩
  · have hc0 : c = 0 := ι.injective (by rw [hc, h, map_zero])
    have := hmem (C a) (by simp [hΨ, h])
    rwa [hC, ← sub_zero (algebraMap K L a), ← hc0] at this
  · have hcn : c = βL ^ n := ι.injective (by rw [hc, h, map_pow])
    have := hmem (C a - X ^ n) (by simp [hΨ, h])
    rwa [hX, ← hcn] at this

end G
end PadicSections
