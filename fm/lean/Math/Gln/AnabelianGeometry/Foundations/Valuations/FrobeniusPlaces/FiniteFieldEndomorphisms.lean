import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.Datum

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantFieldAction

open HE

theorem finite_subfield_end_eq_pow_card {E : Type} [Field E] (A B : Subfield E) (hAB : A ≤ B) [Finite B] (δ : E →+* E)
    (hδB : ∀ c ∈ B, δ c ∈ B) (hδA : ∀ c ∈ A, δ c = c) :
    ∃ a : ℕ, ∀ c ∈ B, δ c = c ^ (Nat.card A ^ a) := by
  classical
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have : Finite A := Finite.of_injective _ (Subfield.inclusion hAB).injective
  let _ : Fintype A := Fintype.ofFinite A
  let δB : B →ₐ[A] B :=
    { toFun := fun c => ⟨δ c, hδB c c.2⟩
      map_one' := Subtype.ext (map_one δ)
      map_mul' := fun x y => Subtype.ext (map_mul δ _ _)
      map_zero' := Subtype.ext (map_zero δ)
      map_add' := fun x y => Subtype.ext (map_add δ _ _)
      commutes' := fun r => Subtype.ext (hδA r r.2) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow A B).2 δB
  refine ⟨n.1, fun c hc => ?_⟩
  have h1 := congrArg (fun f : B →ₐ[A] B => ((f ⟨c, hc⟩ : B) : E)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  calc δ c = ((δB ⟨c, hc⟩ : B) : E) := rfl
    _ = _ := h1.symm
    _ = c ^ (Fintype.card A ^ n.1) := by simp

variable {K : Type} [Field K]

theorem mem_act (g : GK K) (u : ValuationSubring (Cl K)) (a : Cl K) : a ∈ act g u ↔ g.symm a ∈ u :=
  Iff.rfl

theorem act_mul (g h : GK K) (u : ValuationSubring (Cl K)) : act (g * h) u = act g (act h u) := by
  ext a
  simp only [mem_act]
  rfl

theorem act_one (u : ValuationSubring (Cl K)) : act (1 : GK K) u = u := by
  ext a; rfl

theorem below_act (g : GK K) (u : ValuationSubring (Cl K)) : below (act g u) = below u := by
  ext a
  show g.symm (algebraMap K (Cl K) a) ∈ u ↔ algebraMap K (Cl K) a ∈ u
  rw [AlgEquiv.commutes]

theorem act_ne_top (g : GK K) (u : ValuationSubring (Cl K)) (hu : u ≠ ⊤) : act g u ≠ ⊤ := by
  intro h
  apply hu
  rw [eq_top_iff]
  intro a _
  have : g a ∈ act g u := by rw [h]; exact ValuationSubring.mem_top _
  rw [mem_act] at this
  simpa using this

theorem act_eq_iff (g : GK K) (u : ValuationSubring (Cl K)) :
    act g u = u ↔ ∀ a, g a ∈ u ↔ a ∈ u := by
  constructor
  · intro h a
    calc g a ∈ u ↔ g a ∈ act g u := by rw [h]
      _ ↔ a ∈ u := by rw [mem_act, AlgEquiv.symm_apply_apply]
  · intro h
    ext a
    rw [mem_act, ← h, AlgEquiv.apply_symm_apply]

theorem kSet_map {p : ℕ} {F : Type} [Field F] (f : Cl K →+* F) {c : Cl K} (hc : c ∈ kSet (K := K) p) :
    ∃ n, 1 ≤ n ∧ f c ^ (p ^ n) = f c := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem kSet_g {p : ℕ} (g : GK K) {c : Cl K} (hc : c ∈ kSet (K := K) p) : g c ∈ kSet (K := K) p :=
  kSet_map (g : Cl K →+* Cl K) hc

end FiniteConstantFieldAction
end G
end PadicSections
