import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerElements.Descent

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

variable {K : Type} [Field K]

private def FixedSubfieldOfAut (g : HE.GK K) : Subfield (HE.Cl K) where
  carrier := {x | g x = x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb]
  one_mem' := map_one g
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := map_zero g
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv₀, ha]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem geometricPart_fixes_constantFieldCompositum (X : Cv K) (g : HE.GK K) (hg : g ∈ HE.barPart (K := K) p X.G) :
    ∀ x ∈ ConstantFieldCompositum₄ p X, g x = x := by
  intro x hx
  have hle : ConstantFieldCompositum₄ p X ≤ FixedSubfieldOfAut g := by
    refine Subfield.closure_le.2 ?_
    intro y hy
    rcases hy with hy | hy
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 y hy
    · exact hg.2 y hy
  exact hle hx

theorem subfieldWithFiniteConstants_le_constantFieldCompositum (X : Cv K) (a' : ℕ) (ha : 1 ≤ a') :
    SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a' ≤ ConstantFieldCompositum₄ p X := by
  refine Subfield.closure_le.2 ?_
  intro y hy
  rcases hy with hy | hy
  · exact Subfield.subset_closure (Or.inl hy)
  · exact Subfield.subset_closure (Or.inr ⟨a', ha, hy⟩)

theorem geometricPart_end (X : Cv K)
    (hc4 : ∀ (c : HE.Cl K) (n : ℕ), ¬ p ∣ n → c ^ n ∈ ConstantFieldCompositum₄ p X →
      (∀ g ∈ HE.barPart (K := K) p X.G, g c = c) → c ∈ ConstantFieldCompositum₄ p X)
    (α₁ α₂ : HE.Cl K) (a' : ℕ) (ha : 1 ≤ a')
    (h₁ : α₁ ^ (p ^ a' - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a')
    (h₂ : α₂ ^ (p ^ a' - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a')
    (U : Subgroup (HE.GK K)) (k : ℕ) (hpow : ∀ g ∈ X.G, g ^ (p ^ k) ∈ U)
    (hcore : ∀ g ∈ HE.barPart (K := K) p X.G, g ∈ U → g ((α₁ ^ p / α₂) ^ 2) = (α₁ ^ p / α₂) ^ 2) :
    (α₁ ^ p / α₂) ^ 2 ∈ ConstantFieldCompositum₄ p X := by
  have hp := (Fact.out : p.Prime)
  set n := p ^ a' - 1 with hn
  have hpa : 2 ≤ p ^ a' := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a' := Nat.pow_le_pow_right hp.pos ha
  have hn0 : 0 < n := by omega
  have hnd : ¬ p ∣ n := by
    intro h
    have h2 : p ∣ p ^ a' := dvd_pow_self p (by omega)
    have h3 : p ∣ p ^ a' - n := Nat.dvd_sub h2 h
    have h4 : p ^ a' - n = 1 := by omega
    rw [h4] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hm₁ := subfieldWithFiniteConstants_le_constantFieldCompositum p X a' ha h₁
  have hm₂ := subfieldWithFiniteConstants_le_constantFieldCompositum p X a' ha h₂
  have hzn : ((α₁ ^ p / α₂) ^ 2) ^ n ∈ ConstantFieldCompositum₄ p X := by
    have e : ((α₁ ^ p / α₂) ^ 2) ^ n = ((α₁ ^ n) ^ p / α₂ ^ n) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [e]
    exact Subfield.pow_mem _ (Subfield.div_mem _ (Subfield.pow_mem _ hm₁ _) hm₂) _
  refine hc4 _ n hnd hzn ?_
  exact fixed_geometricPart_of_fixed_prime_pow_index p X.G U _ n k hnd hn0 hpow
    (fun g hg => geometricPart_fixes_constantFieldCompositum p X g hg _ hzn) hcore

end AffineCurveCorrespondences
end G
end PadicSections
