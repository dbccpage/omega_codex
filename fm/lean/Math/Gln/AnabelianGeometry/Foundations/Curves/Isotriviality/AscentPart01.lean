import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem automorphismPowerCommutes_holds : AutomorphismPowerCommutes := by
  intro k E _ _ _ hfin σ _ h2
  have hc : ∀ c : k, σ (σ.symm (algebraMap k E c)) = algebraMap k E c := fun c =>
    RingEquiv.apply_symm_apply σ _
  let conj : (E ≃ₐ[k] E) → (E ≃ₐ[k] E) := fun γ =>
    AlgEquiv.ofRingEquiv (f := σ.symm.trans (γ.toRingEquiv.trans σ)) (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      have h3 : σ (algebraMap k E c') = algebraMap k E c := by rw [← hc', hc]
      simp only [RingEquiv.trans_apply]
      rw [hc']
      change σ (γ (algebraMap k E c')) = _
      rw [AlgEquiv.commutes, h3])
  have hconj : ∀ γ z, conj γ z = σ (γ (σ.symm z)) := fun γ z => rfl
  have hinj : Function.Injective conj := by
    intro γ δ h
    ext z
    have := congrArg (fun φ : E ≃ₐ[k] E => φ (σ z)) h
    simp only [hconj, RingEquiv.symm_apply_apply] at this
    exact σ.injective this
  let π : Equiv.Perm (E ≃ₐ[k] E) := Equiv.ofBijective conj (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ (i : ℕ) (γ : E ≃ₐ[k] E) (w : E), ((π ^ i) γ) ((σ ^ i) w) = (σ ^ i) (γ w) := by
    intro i
    induction i with
    | zero => intro γ w; rfl
    | succ i ih =>
      intro γ w
      rw [ringAut_pow_succ_apply₂, ringAut_pow_succ_apply₂, pow_succ', Equiv.Perm.mul_apply]
      change conj ((π ^ i) γ) (σ ((σ ^ i) w)) = _
      rw [hconj, RingEquiv.symm_apply_apply, ih]
  refine ⟨orderOf π, orderOf_pos π, fun γ z => ?_⟩
  have := hπ (orderOf π) γ z
  rw [pow_orderOf_eq_one] at this
  exact this.symm

end PadicSections.G.Mv
