import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.PoleSeparation

variable {R : Type} [CommRing R]

def SeparatesUnitValuedFinsupp {X A : Type} (f : X → A → R) : Prop :=
  ∀ s : A →₀ R, (∃ a, IsUnit (s a)) → ∃ x, IsUnit (s.sum fun a c => c * f x a)

theorem separating_of_forall_exists_eq {X X' A : Type} {f : X → A → R} {f' : X' → A → R} (hf : SeparatesUnitValuedFinsupp f) (h : ∀ x, ∃ x', f' x' = f x) :
    SeparatesUnitValuedFinsupp f' := by
  intro s hs
  obtain ⟨x, hx⟩ := hf s hs
  obtain ⟨x', e⟩ := h x
  exact ⟨x', by simpa only [e] using hx⟩

theorem separating_comp_equiv {X A A' : Type} {f : X → A → R} (hf : SeparatesUnitValuedFinsupp f) (e : A' ≃ A) :
    SeparatesUnitValuedFinsupp (fun x a' => f x (e a')) := by
  intro s ⟨a, ha⟩
  obtain ⟨x, hx⟩ := hf (s.mapDomain e) ⟨e a, by rwa [Finsupp.mapDomain_apply_of_injective e.injective]⟩
  refine ⟨x, ?_⟩
  rwa [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at hx

theorem separating_mul_prod {X Y A B : Type} {f : X → A → R} {g : Y → B → R} (hf : SeparatesUnitValuedFinsupp f) (hg : SeparatesUnitValuedFinsupp g) :
    SeparatesUnitValuedFinsupp (fun (xy : X × Y) (ab : A × B) => f xy.1 ab.1 * g xy.2 ab.2) := by
  intro t ⟨β, hβ⟩
  obtain ⟨y, hy⟩ := hg (t.curry β.1) ⟨β.2, by rwa [Finsupp.curry_apply]⟩
  obtain ⟨x, hx⟩ := hf (t.curry.mapRange (fun r => r.sum fun b c => c * g y b) Finsupp.sum_zero_index)
    ⟨β.1, by rw [Finsupp.mapRange_apply]; exact hy⟩
  refine ⟨(x, y), ?_⟩
  have e : (t.sum fun ab c => c * (f x ab.1 * g y ab.2)) =
      (t.curry.mapRange (fun r => r.sum fun b c => c * g y b) Finsupp.sum_zero_index).sum fun a c => c * f x a := by
    rw [← Finsupp.sum_curry_index t (fun a b c => c * (f x a * g y b)),
      Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Finsupp.sum_mul]
    exact Finsupp.sum_congr fun b _ => by ring
  simpa only [e] using hx

theorem separating_prod_fin {X A : Type} {f : X → A → R} (hf : SeparatesUnitValuedFinsupp f) :
    ∀ n : ℕ, SeparatesUnitValuedFinsupp (fun (x : Fin n → X) (γ : Fin n → A) => ∏ j, f (x j) (γ j))
  | 0 => by
    intro s ⟨a, ha⟩
    refine ⟨fun i => i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_unique]
    simpa [Subsingleton.elim a default] using ha
  | n + 1 => by
    have h := separating_comp_equiv (separating_mul_prod hf (separating_prod_fin hf n)) (Fin.consEquiv fun _ : Fin (n + 1) => A).symm
    refine separating_of_forall_exists_eq h fun xy => ⟨Fin.cons xy.1 xy.2, funext fun γ => ?_⟩
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, Fin.tail]

theorem separating_prod_fintype {X A : Type} {f : X → A → R} (hf : SeparatesUnitValuedFinsupp f) (J : Type) [Fintype J] :
    SeparatesUnitValuedFinsupp (fun (x : J → X) (γ : J → A) => ∏ j, f (x j) (γ j)) := by
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have h := separating_comp_equiv (separating_prod_fin hf (Fintype.card J)) (Equiv.arrowCongr e (Equiv.refl A))
  refine separating_of_forall_exists_eq h fun x => ⟨x ∘ e, funext fun γ => ?_⟩
  exact Fintype.prod_equiv e _ _ (fun j => by simp [Equiv.arrowCongr_apply])

end ArtinAllFieldsProofs.PoleSeparation
