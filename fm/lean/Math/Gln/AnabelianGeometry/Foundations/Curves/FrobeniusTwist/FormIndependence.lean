import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.FormGenerates

noncomputable section

open Classical

namespace PadicSections.G.TwistFormScalarAction

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.TwistIsomorphismOnConstants PadicSections.G.PlacePushforward PadicSections.G.FrobeniusTwistData PadicSections.G.FrobeniusPowerEquiv
  PadicSections.G.TwistFormGenerates

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {p i : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing k p] [PerfectRing Ω p]
  {C C₁ : Cv k Ω} {Θ : C.F ≃+* C₁.F} {j : C.F →ₐ[Ω] C₁.F}

theorem th_smul (H : FrobeniusTwistData₄ p i C C₁ Θ j) (c : k) (x : C.F) :
    Θ (c • x) = ((iterateFrobeniusEquiv k p i).symm c) • Θ x := by
  rw [Algebra.smul_def, map_mul, th_k H, Algebra.smul_def]

theorem twist_symm_smul_eq_pow_smul (H : FrobeniusTwistData₄ p i C C₁ Θ j) (a : Ω) (y : C₁.F) :
    Θ.symm (a • y) = (a ^ p ^ i) • Θ.symm y := by
  rw [Algebra.smul_def, map_mul, twist_symm_algebraMap_eq_pow H, Algebra.smul_def]

theorem linearIndependent_of_mem_map_twist (H : FrobeniusTwistData₄ p i C C₁ Θ j) {L : Subfield k} {F : Subfield C.F}
    (hF : IsFormOver₂ C (Lpw p i L) F) :
    ∀ (n : ℕ) (x : Fin n → C₁.F), (∀ m, x m ∈ F.map Θ.toRingHom) →
      (∀ c : Fin n → k, (∀ m, c m ∈ L) → ∑ m, c m • x m = 0 → ∀ m, c m = 0) →
      LinearIndependent Ω x := by
  intro n x hx hind
  set f : Fin n → C.F := fun m => Θ.symm (x m) with hfdef
  have hfF : ∀ m, f m ∈ F := by
    intro m
    obtain ⟨y, hy, he⟩ := Subfield.mem_map.1 (hx m)
    simp only [hfdef, ← he]
    show Θ.symm (Θ y) ∈ F
    rw [RingEquiv.symm_apply_apply]; exact hy
  have hf : LinearIndependent Ω f := by
    refine hF.2.2.1 n f hfF fun c hc hrel m => ?_
    have hrel' : ∑ m, ((iterateFrobeniusEquiv k p i).symm (c m)) • x m = 0 := by
      have := congrArg Θ hrel
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [th_smul H, hfdef, RingEquiv.apply_symm_apply]
    have hcL : ∀ m, (iterateFrobeniusEquiv k p i).symm (c m) ∈ L := by
      intro m
      obtain ⟨d, hd, he⟩ := exists_eq_pow_of_mem_lpw (hc m)
      rw [he, frob_symm_pow]; exact hd
    have h0 := hind _ hcL hrel' m
    have := congrArg (iterateFrobeniusEquiv k p i) h0
    rwa [RingEquiv.apply_symm_apply, map_zero] at this
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro g hg m
  have hg' : ∑ m, (g m ^ p ^ i) • f m = 0 := by
    have := congrArg Θ.symm hg
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [twist_symm_smul_eq_pow_smul H]
  have := hf _ hg' m
  exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 this

end PadicSections.G.TwistFormScalarAction
