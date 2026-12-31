import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.NewForms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

variable {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)

omit [Algebra k F] [IsScalarTower k F E₁] in
theorem algebraMap_f_pow_eq_y_pow_mul (m : ℕ) : algebraMap E₁ E (c.f ^ m) = c.y ^ (l * m) := by
  rw [map_pow, ← c.pow, pow_mul]

theorem isNewFormSum_pow_smul_pull (hl : l.Prime) (ha : 1 ≤ a)
    (hdec : ∀ h : E₁, ∃ u : ℕ → F,
      h = ∑ m ∈ Finset.range (l ^ (a - 1)), algebraMap F E₁ (u m) * c.f ^ m)
    (j : ℕ) (hj0 : 0 < j) (hjl : j < l) (h : E₁) :
    IsNewFormSum a c θ (c.y ^ j • pull E (h • pull E₁ θ)) := by
  obtain ⟨u, rfl⟩ := hdec h
  rw [Finset.sum_smul, map_sum, Finset.smul_sum]
  refine isNewFormSum_sum c θ _ _ (fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  have e : c.y ^ j • pull E ((algebraMap F E₁ (u m) * c.f ^ m) • pull E₁ θ) =
      c.y ^ (j + l * m) • pull E (pull E₁ (u m • θ)) := by
    rw [LinearMap.map_smul, ← algebraMap_smul E (algebraMap F E₁ (u m) * c.f ^ m), pull_pull_smul,
      map_mul, algebraMap_f_pow_eq_y_pow_mul, smul_smul, smul_smul, pow_add]
    ring_nf
  rw [e]
  have hla : l ^ a = l * l ^ (a - 1) := by
    rw [← pow_succ', show a - 1 + 1 = a by omega]
  refine isNewFormSum_monomial c θ ?_ ?_ _
  · rw [hla]; nlinarith
  · intro hd
    have := (Nat.dvd_add_left (dvd_mul_right l m)).1 hd
    exact absurd (Nat.le_of_dvd hj0 this) (by omega)

theorem isNewFormSum_of_mem_newForms (hl : l.Prime) (ha : 1 ≤ a)
    (hdec : ∀ h : E₁, ∃ u : ℕ → F,
      h = ∑ m ∈ Finset.range (l ^ (a - 1)), algebraMap F E₁ (u m) * c.f ^ m)
    (hline : ∀ η : KaehlerDifferential k E₁, ∃ h : E₁, η = h • pull E₁ θ)
    {ω : KaehlerDifferential k E} (hω : ω ∈ c.newForms) : IsNewFormSum a c θ ω := by
  refine Submodule.span_induction (p := fun x _ => IsNewFormSum a c θ x) ?_ (isNewFormSum_zero c θ)
    (fun x y _ _ hx hy => isNewFormSum_add c θ hx hy) (fun x ω _ hω => isNewFormSum_smul c θ x hω) hω
  rintro _ ⟨j, hj0, hjl, η, rfl⟩
  obtain ⟨h, rfl⟩ := hline η
  exact isNewFormSum_pow_smul_pull c θ hl ha hdec j hj0 hjl h

omit [Algebra k F] [IsScalarTower k F E₁] in
theorem pow_smul_pull_mem_newForms (hl : l.Prime) {j : ℕ} (hj : ¬ l ∣ j) (η : KaehlerDifferential k E₁) :
    c.y ^ j • pull E η ∈ c.newForms := by
  have e : c.y ^ j • pull E η = c.y ^ (j % l) • pull E (c.f ^ (j / l) • η) := by
    rw [LinearMap.map_smul, ← algebraMap_smul E (c.f ^ (j / l)), algebraMap_f_pow_eq_y_pow_mul, smul_smul,
      ← pow_add, Nat.mod_add_div]
  rw [e]
  refine Submodule.subset_span ⟨j % l, ?_, Nat.mod_lt _ hl.pos, _, rfl⟩
  exact Nat.pos_of_ne_zero (fun h => hj (Nat.dvd_of_mod_eq_zero h))

end G
end PadicSections

end
