import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero (hS : IsFiniteFunctionFieldSetting p ka E A) (K : IntermediateField E A) {x z : A}
    (hz : Polynomial.aeval z (minpoly K x) = 0) : ∃ σ : A ≃ₐ[K] A, σ x = z := by
  have hcl : IsAlgClosure E A := hS.2.2.2.2
  have : IsAlgClosed A := hcl.isAlgClosed
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.tower_top (K := E) K
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) s).isIntegral, IsAlgClosed.splits _⟩) hz
  exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), hφ⟩

def AutEqualizerField (σ ρ : A ≃ₐ[E] A) : IntermediateField E A where
  carrier := {y | σ y = ρ y}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rw [hx, hy]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [hx, hy]
  algebraMap_mem' := by
    intro r
    simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, map_inv₀] at *
    rw [hx]

theorem algEquiv_eq_on_adjoin_union_singleton (K : IntermediateField E A) (a : A) (σ ρ : A ≃ₐ[K] A) (h : σ a = ρ a) :
    ∀ y ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}), σ y = ρ y := by
  intro y hy
  have hle : IntermediateField.adjoin E ((K : Set A) ∪ {a}) ≤
      AutEqualizerField (σ.restrictScalars E) (ρ.restrictScalars E) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · show σ x = ρ x
      have h1 : σ (algebraMap K A ⟨x, hx⟩) = algebraMap K A ⟨x, hx⟩ := σ.commutes _
      have h2 : ρ (algebraMap K A ⟨x, hx⟩) = algebraMap K A ⟨x, hx⟩ := ρ.commutes _
      exact h1.trans h2.symm
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h
  exact hle hy

theorem comap_valuation_lt_one_iff_of_injective (W : ValuationSubring A) (σ : A →+* A) (hσ : Function.Injective σ)
    (z : A) : (W.comap σ).valuation z < 1 ↔ W.valuation (σ z) < 1 := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : σ z ≠ 0 := by
    intro h; apply hz; apply hσ; rw [h, map_zero]
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ _ _ hz, valuation_lt_one_iff_mem_and_inv_not_mem₂ _ _ hz', ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

theorem valuationSubring_comap_ringEquiv_ne_top (W : ValuationSubring A) (hW : W ≠ ⊤) (σ : A ≃+* A) :
    W.comap (σ : A →+* A) ≠ ⊤ := by
  intro ht; apply hW
  rw [eq_top_iff]; intro z _
  obtain ⟨z', rfl⟩ := σ.surjective z
  have : z' ∈ W.comap (σ : A →+* A) := by rw [ht]; exact ValuationSubring.mem_top _
  exact (ValuationSubring.mem_comap).1 this

theorem valuation_multiset_prod_eq_one (W : ValuationSubring A) (s : Multiset A)
    (h : ∀ z ∈ s, W.valuation z = 1) : W.valuation s.prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
      rw [Multiset.prod_cons, map_mul, h b (Multiset.mem_cons_self b s),
        ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)), one_mul]

theorem valuation_multiset_prod_le_one (W : ValuationSubring A) (s : Multiset A)
    (h : ∀ z ∈ s, W.valuation z ≤ 1) : W.valuation s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
      rw [Multiset.prod_cons, map_mul]
      calc W.valuation b * W.valuation s.prod ≤ 1 * 1 := by
            gcongr
            · exact h b (Multiset.mem_cons_self b s)
            · exact ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
        _ = 1 := one_mul 1

end G
end PadicSections
