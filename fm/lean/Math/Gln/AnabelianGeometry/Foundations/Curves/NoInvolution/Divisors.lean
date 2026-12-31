import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.NegationOnPicard

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisorMultipleCancellation

open B

theorem div_push {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) {f : F}
    {E : HDiv k F} (h : IsDivOf k F f E) : IsDivOf k F (s.σ f) (HDiv.push s E) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact h V _ (IsUnif.of_push s V ht)

theorem nsmul_cancel {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ} (hm : m ≠ 0)
    {D D' : HDiv k F} (h : m • D = m • D') : D = D' := by
  ext V
  have := congrArg (fun X : HDiv k F => X V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hm) this

theorem not_div_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    (hF : IsFunField k F) {X : HDiv k F} (h : IsDivOf k F 0 X) : False := by
  obtain ⟨-, hu, -, -, hinf, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨V⟩ := hinf.nonempty
  obtain ⟨t, ht⟩ := hu V
  have := h V t ht
  rw [map_zero] at this
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm

end DivisorMultipleCancellation

end PadicSections.G.Mv
