import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_linearIndependent_mem_span_range_eq {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (S : Set F)
    (W : Submodule Ω F) [FiniteDimensional Ω W] (hsp : W = Submodule.span Ω S) (hS : S ⊆ W) :
    ∃ (n : ℕ) (e : Fin n → F), (∀ i, e i ∈ S) ∧ LinearIndependent Ω e ∧
      Submodule.span Ω (Set.range e) = W := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent Ω S
  let f : b → W := fun x => ⟨x, hS (hbS x.2)⟩
  have hf : LinearIndependent Ω f := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  haveI : Finite b := hf.finite
  let eq := Finite.equivFin b
  refine ⟨Nat.card b, fun i => (eq.symm i : F), fun i => hbS (eq.symm i).2,
    hli.comp _ eq.symm.injective, ?_⟩
  have hr : Set.range (fun i => (eq.symm i : F)) = b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (eq.symm i).2
    · intro hy; exact ⟨eq ⟨y, hy⟩, by show ((eq.symm (eq ⟨y, hy⟩) : b) : F) = y; rw [Equiv.symm_apply_apply]⟩
  rw [hr, hspan, hsp]

theorem mem_place_of_mem_riemannRochSpace_smul_single {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) {P : B.HPlace Ω F} {N : ℤ} {f : F}
    (hf : f ∈ B.LSp (N • Finsupp.single P 1 : B.HDiv Ω F)) {V : B.HPlace Ω F} (hV : V ≠ P) :
    f ∈ V.1 := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hV), smul_zero, neg_zero,
    zpow_zero] at h
  exact (V.1.valuation_le_one_iff _).1 h

end PadicSections.G.ThetaVarieties
