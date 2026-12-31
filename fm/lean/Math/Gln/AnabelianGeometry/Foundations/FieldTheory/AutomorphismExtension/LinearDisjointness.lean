import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.SumsOfProducts

noncomputable section

namespace PadicSections
namespace G

variable {k A T Ω : Type} [Field k] [Field A] [Field T] [Field Ω] [Algebra k A] [Algebra k T]

omit [Algebra k T] in
theorem pairListValue_eq_sum_expansion (jA : A →+* Ω) (jT : T →+* Ω) {n : ℕ} (e : Fin n → T) (ρ : T → Fin n → k)
    (l : List (A × T))
    (hl : ∀ p ∈ l, jT p.2 = ∑ j, jA (algebraMap k A (ρ p.2 j)) * jT (e j)) :
    PairListValue jA jT l =
      ∑ j, jA ((l.map fun p => p.1 * algebraMap k A (ρ p.2 j)).sum) * jT (e j) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [pairListValue_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
      hl p (List.mem_cons_self ..), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.map_cons, List.sum_cons, map_add, map_mul]
    ring

theorem pairListValue_twist_eq_zero (iA : A →+* Ω) (iT : T →+* Ω)
    (hc : ∀ c : k, iA (algebraMap k A c) = iT (algebraMap k T c))
    (hd : ∀ (n : ℕ) (b : Fin n → T), LinearIndependent k b →
      ∀ x : Fin n → A, ∑ j, iA (x j) * iT (b j) = 0 → ∀ j, x j = 0)
    (si : A →+* A) (h : T →+* T) (κ : k →+* k)
    (hsi : ∀ c, si (algebraMap k A c) = algebraMap k A (κ c))
    (hh : ∀ c, h (algebraMap k T c) = algebraMap k T (κ c))
    (l : List (A × T)) (h0 : PairListValue iA iT l = 0) :
    PairListValue (iA.comp si) (iT.comp h) l = 0 := by
  classical
  let V := Submodule.span k ((l.map Prod.snd).toFinset : Set T)
  let b := Module.finBasis k V
  let ρ : T → Fin (Module.finrank k V) → k := fun t => if ht : t ∈ V then b.repr ⟨t, ht⟩ else 0
  have hmem : ∀ p ∈ l, p.2 ∈ V := fun p hp =>
    Submodule.subset_span (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩)
  have hsum : ∀ p ∈ l, p.2 = ∑ j, algebraMap k T (ρ p.2 j) * (b j : T) := by
    intro p hp
    have := congrArg Subtype.val (b.sum_repr ⟨p.2, hmem p hp⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    simp only [ρ, dif_pos (hmem p hp)]
    exact this.symm
  have e1 := pairListValue_eq_sum_expansion iA iT (fun j => (b j : T)) ρ l (fun p hp => by
    conv_lhs => rw [hsum p hp]
    simp only [map_sum, map_mul, hc])
  have e2 := pairListValue_eq_sum_expansion (iA.comp si) (iT.comp h) (fun j => (b j : T)) ρ l (fun p hp => by
    conv_lhs => rw [RingHom.comp_apply, hsum p hp]
    simp only [map_sum, map_mul, RingHom.comp_apply, hh, hsi, hc])
  have hli : LinearIndependent k (fun j => (b j : T)) :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hz := hd _ _ hli _ (e1 ▸ h0)
  rw [e2]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [RingHom.comp_apply, hz j, map_zero, map_zero, zero_mul]

end G
end PadicSections
