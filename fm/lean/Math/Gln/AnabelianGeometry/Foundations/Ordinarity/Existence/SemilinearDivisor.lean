import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CharacterStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem isDivOf_push_of_isDivOf₂ {k F : Type u} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    {f : F} {D : HDiv k F} (hfD : IsDivOf k F f D) : IsDivOf k F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hfD V _ (IsUnif.of_push s V ht)

theorem TExBetaCl_holds (q : ℕ) : SemilinearDivisorSubNsmulPrincipal q := by
  intro k F _ _ _ β κ N D f h hN hf hfD hβ
  have hβf : β.σ f ≠ 0 := by simpa using hf
  have hh : h ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', mul_zero] at hβ
    exact hβf hβ
  refine ⟨h, hh, fun W t ht => ?_⟩
  have h1 := isDivOf_push_of_isDivOf₂ β hfD W t ht
  have h2 := hfD W t ht
  have hu := Voc_unif_ne_zero W ht
  rw [hβ, map_mul, map_pow, map_pow, h2, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply] at h1
  have hX : (W.1.valuation t ^ (N • D W)) ^ (q ^ κ) ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hu)
  apply (pow_left_inj₀ zero_le zero_le hN.ne').1
  apply mul_left_cancel₀ hX
  rw [h1, Finsupp.sub_apply, Finsupp.smul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add₀ hu]
  congr 1
  simp only [nsmul_eq_mul]
  push_cast
  ring

end O
end PadicSections
