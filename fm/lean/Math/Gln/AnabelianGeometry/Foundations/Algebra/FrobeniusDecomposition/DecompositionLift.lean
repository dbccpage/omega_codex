import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionLift

theorem dec_lift {A0 A : Type} [CommRing A0] [CommRing A] [Algebra A0 A] (q d : ℕ)
    (s : A0 →+* A0) (y : A0)
    (hdec : Function.Bijective (fun b : Fin q → A0 => ∑ i, s (b i) * y ^ (i : ℕ)))
    (σ : A →+* A) (hσ : ∀ a, σ (algebraMap A0 A a) = algebraMap A0 A (s a))
    (e0 e1 : Module.Basis (Fin d) A0 A) (he : ∀ l, e1 l = σ (e0 l)) :
    Function.Bijective (fun b : Fin q → A =>
      ∑ i, σ (b i) * algebraMap A0 A y ^ (i : ℕ)) := by
  set Dm := fun b : Fin q → A0 => ∑ i, s (b i) * y ^ (i : ℕ) with hDm
  have key : ∀ b : Fin q → A, ∑ i, σ (b i) * algebraMap A0 A y ^ (i : ℕ) =
      ∑ l, Dm (fun i => e0.repr (b i) l) • e1 l := by
    intro b
    calc ∑ i, σ (b i) * algebraMap A0 A y ^ (i : ℕ)
        = ∑ i, σ (∑ l, e0.repr (b i) l • e0 l) * algebraMap A0 A y ^ (i : ℕ) := by
          simp_rw [e0.sum_repr]
      _ = ∑ i, ∑ l, (algebraMap A0 A (s (e0.repr (b i) l)) * e1 l) *
            algebraMap A0 A y ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Algebra.smul_def, map_mul, hσ, he]
      _ = ∑ l, ∑ i, (algebraMap A0 A (s (e0.repr (b i) l)) * e1 l) *
            algebraMap A0 A y ^ (i : ℕ) := Finset.sum_comm
      _ = ∑ l, Dm (fun i => e0.repr (b i) l) • e1 l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hDm, Algebra.smul_def, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow]; ring
  have hsym : ∀ r : Fin d → A0, ∑ l, r l • e1 l = e1.equivFun.symm r := fun r => by
    rw [Module.Basis.equivFun_symm_apply]
  constructor
  · intro b b' h
    simp only at h
    rw [key, key, hsym, hsym] at h
    have h2 := e1.equivFun.symm.injective h
    funext i
    rw [e0.ext_elem_iff]
    intro l
    have h3 : Dm (fun i => e0.repr (b i) l) = Dm (fun i => e0.repr (b' i) l) := congrFun h2 l
    exact congrFun (hdec.1 h3) i
  · intro a
    choose c hc using fun l => hdec.2 (e1.equivFun a l)
    refine ⟨fun i => e0.equivFun.symm (fun l => c l i), ?_⟩
    simp only
    rw [key, hsym]
    have h4 : (fun l => Dm (fun i => e0.repr (e0.equivFun.symm (fun l => c l i)) l)) =
        e1.equivFun a := by
      funext l
      have : (fun i => e0.repr (e0.equivFun.symm (fun l => c l i)) l) = c l := by
        funext i
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rw [this]; exact hc l
    rw [h4, LinearEquiv.symm_apply_apply]

end DecompositionLift
end G
end PadicSections
