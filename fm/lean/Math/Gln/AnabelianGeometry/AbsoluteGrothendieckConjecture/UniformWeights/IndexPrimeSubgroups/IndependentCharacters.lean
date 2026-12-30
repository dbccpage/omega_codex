import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.SmallerGenus

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def threeSurfaceGenerators {Γ : Type} [Group Γ] {h : ℕ} (h2 : 2 ≤ h) (a b : Fin h → (⊤ : Subgroup Γ)) : Fin 3 → (⊤ : Subgroup Γ) :=
  ![a ⟨0, by omega⟩, b ⟨0, by omega⟩, a ⟨1, by omega⟩]

def dualValuesFst {h : ℕ} (h2 : 2 ≤ h) (i : Fin 3) : Fin h → ZMod p :=
  fun k => if (i = 0 ∧ k = ⟨0, by omega⟩) ∨ (i = 2 ∧ k = ⟨1, by omega⟩) then 1 else 0
def dualValuesSnd {h : ℕ} (h2 : 2 ≤ h) (i : Fin 3) : Fin h → ZMod p :=
  fun k => if i = 1 ∧ k = ⟨0, by omega⟩ then 1 else 0

theorem co_three [IsTopologicalGroup F] [CompactSpace F] {N : Subgroup F} {h : ℕ} (hS : IsProPSurfaceQuotient p ⊤ N h) (h2 : 2 ≤ h) :
    ∃ (c : Fin 3 → F → ZMod p) (f : Fin 3 → F), (∀ i, IsLocallyConstantCharacter₂ p ⊤ (c i) ∧ ∀ y ∈ N, c i y = 0) ∧
      ∀ i j, c i (f j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨Γ, _, _, _, _, _, _, π, a, b, hQ, hSr⟩ := hS
  let P := Multiplicative (ZMod p)
  have ht : ∀ i : Fin 3, ∃ t : (⊤ : Subgroup Γ) →* P, IsLocallyConstant t ∧
      (∀ k, t (a k) = Multiplicative.ofAdd (dualValuesFst p h2 i k)) ∧ ∀ k, t (b k) = Multiplicative.ofAdd (dualValuesSnd p h2 i k) :=
    fun i => (hSr.2 P (isPGroup_multiplicative_zmod₁₀ p) _ _ (co_comm_rel p _ _)).exists
  choose t htl hta htb using ht
  let πT : (⊤ : Subgroup F) →* (⊤ : Subgroup Γ) := π.codRestrict ⊤ (fun _ => trivial)
  have hπT : Continuous πT := hQ.1.subtype_mk _
  choose f hf using fun j : Fin 3 => hQ.2.1 (threeSurfaceGenerators h2 a b j : Γ)
  have hfT : ∀ j, πT (f j) = threeSurfaceGenerators h2 a b j := fun j => Subtype.ext (hf j)
  refine ⟨fun i y => Multiplicative.toAdd (t i (πT ⟨y, trivial⟩)), fun j => (f j : F), fun i => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact ((htl i).comp_continuous hπT).comp _
  · intro y _ z _
    have : (⟨y * z, trivial⟩ : (⊤ : Subgroup F)) = ⟨y, trivial⟩ * ⟨z, trivial⟩ := rfl
    simp only [this, map_mul]; rfl
  · intro y hy
    have : πT ⟨y, trivial⟩ = 1 := Subtype.ext ((hQ.2.2 ⟨y, trivial⟩).2 hy)
    simp [this]
  · intro i j
    have e : (⟨(f j : F), trivial⟩ : (⊤ : Subgroup F)) = f j := rfl
    simp only [e, hfT]
    fin_cases i <;> fin_cases j <;> simp [threeSurfaceGenerators, hta, htb, dualValuesFst, dualValuesSnd]

theorem co_van (χ : F →* Multiplicative (ZMod p)) (L : F → ZMod p) (hL : ∀ y z, L (y * z) = L y + L z)
    (hW : ∀ y, χ y = 1 → L y = 0) {y0 : F} (hy0 : χ y0 ≠ 1) (hL0 : L y0 = 0) (f : F) : L f = 0 := by
  have h1 : L 1 = 0 := by have := hL 1 1; rw [mul_one] at this; linear_combination -this
  have hpow : ∀ k : ℕ, L (y0 ^ k) = 0 := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hL, ih, hL0, add_zero]
  set c := Multiplicative.toAdd (χ y0)
  have hc : c ≠ 0 := fun h => hy0 (by
    have : χ y0 = Multiplicative.ofAdd c := rfl
    rw [this, h]; rfl)
  set k := (Multiplicative.toAdd (χ f) * c⁻¹).val
  have hk : χ (f * (y0 ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one]
    show Multiplicative.toAdd (χ f) + -(k • c) = 0
    rw [← sub_eq_add_neg, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self]
  have := hL (f * (y0 ^ k)⁻¹) (y0 ^ k)
  rw [inv_mul_cancel_right, hW _ hk, hpow, add_zero] at this
  exact this

end

end
end AbsoluteGrothendieck.UniformWeights.Core
