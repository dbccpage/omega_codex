import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KillsAlgebraicElements
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.AlgebraicDependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationKernelSubfield {F : Type} [Field F] (S : Subfield F) (e : F → F) (he : DerOn S e) : Subfield F where
  carrier := {f | f ∈ S ∧ e f = 0}
  mul_mem' := fun {a b} ha hb => ⟨S.mul_mem ha.1 hb.1, by
    rw [(he a ha.1 b hb.1).2.2, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩
  one_mem' := ⟨S.one_mem, by
    have := (he 1 S.one_mem 1 S.one_mem).2.2
    rw [mul_one, one_mul] at this
    simpa using this⟩
  add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, by
    rw [(he a ha.1 b hb.1).2.1, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨S.zero_mem, by
    have := (he 0 S.zero_mem 0 S.zero_mem).2.1
    rw [add_zero] at this
    simpa using this⟩
  neg_mem' := fun {a} ha => ⟨S.neg_mem ha.1, by
    have h := (he a ha.1 (-a) (S.neg_mem ha.1)).2.1
    have h0 := (he 0 S.zero_mem 0 S.zero_mem).2.1
    rw [add_zero] at h0
    have h0' : e 0 = 0 := by simpa using h0
    rw [add_neg_cancel, h0', ha.2, zero_add] at h
    exact h.symm⟩
  inv_mem' := fun a ha => by
    by_cases h : a = 0
    · subst h; rw [inv_zero]; exact ha
    refine ⟨S.inv_mem ha.1, ?_⟩
    have h1 := (he a ha.1 a⁻¹ (S.inv_mem ha.1)).2.2
    have h2 := (he 1 S.one_mem 1 S.one_mem).2.2
    rw [mul_one, one_mul] at h2
    have h2' : e 1 = 0 := by simpa using h2
    rw [mul_inv_cancel₀ h, h2', ha.2, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left h

theorem derivation_eq_zero_of_kills_parameter : DerivationEqZeroOfKillsParameter := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ _ L e he hL ht
  obtain ⟨hchar, -, hac, -⟩ := hU
  have hlin := hC.2.2.2.2.2.1
  have hmemL : ∀ a ∈ L, algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L := fun a ha =>
    Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver L ∧ e (algebraMap K C.F c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K Ω C.F]
    exact ⟨hmemL _ (L.algebraMap_mem c), hL _ (L.algebraMap_mem c)⟩
  have hF₀ : ∀ g ∈ C.F₀, g ∈ C.FunctionSubfieldOver L := fun g hg => Subfield.subset_closure (Or.inl hg)
  have hkill : ∀ g ∈ C.F₀, e g = 0 := by
    intro g hg
    obtain ⟨Q, hQ0, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hC.1 Δ.t₀ g
    have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
    obtain ⟨P, hP0, -, hPv⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ0 hQv
    exact derivation_eq_zero_of_algebraic_relation p hp C.F₀ hlin (C.FunctionSubfieldOver L) e he hK Δ.dr Δ.t₀ g Δ.h₀ hg (hF₀ _ Δ.h₀)
      (hF₀ g hg) ht Δ.h₁ _ P le_rfl hP0 hPv
  have hle : C.FunctionSubfieldOver L ≤ DerivationKernelSubfield (C.FunctionSubfieldOver L) e he := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact ⟨hF₀ x hx, hkill x hx⟩
    · exact ⟨hmemL a ha, hL a ha⟩
  exact fun f hf => (hle hf).2

end PadicSections.G.Mv
