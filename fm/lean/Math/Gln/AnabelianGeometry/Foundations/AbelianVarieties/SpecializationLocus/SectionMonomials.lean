import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingForward

noncomputable section

open Classical

namespace PadicSections.G.LocusGoodFunctions

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def Good (T : ThetaVarietyData K Ω) (m a : ℕ) (g : T.M → Ω) : Prop :=
  (a = 0 ∧ g = 1) ∨ (1 ≤ a ∧ g ∈ T.Sec (k0 K k Ω) (a * m ^ 2) 0)

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem good_mul (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m)
    {a b : ℕ} {g g' : T.M → Ω} (ha : Good (k := k) T m a g) (hb : Good (k := k) T m b g') :
    Good (k := k) T m (a + b) (g * g') := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨ha1, hga⟩
  · simpa using hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨hb1, hgb⟩
  · rw [add_zero, mul_one]; exact Or.inr ⟨ha1, hga⟩
  right
  refine ⟨by omega, ?_⟩
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  have := (hS0a p K k Ω hp hU h T hT _ (PadicSections.G.LocusZeroForward.closed_constants₂ hU)).2.1 (a * m ^ 2) (b * m ^ 2) 0 0 g g'
    (by nlinarith) (by nlinarith) h0 h0 hga hgb
  rw [add_zero, ← add_mul] at this
  exact this

theorem good_one {m : ℕ} : Good (k := k) T m 0 1 := Or.inl ⟨rfl, rfl⟩

theorem good_pow (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m)
    {g : T.M → Ω} (hg : g ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) (n : ℕ) : Good (k := k) T m n (g ^ n) := by
  induction n with
  | zero => simpa using good_one
  | succ n ih =>
    rw [pow_succ]
    exact good_mul hS0a hp hU hT hm ih (Or.inr ⟨le_refl 1, by simpa using hg⟩)

theorem good_prod (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m)
    {N : ℕ} {ψ : Fin N → T.M → Ω} (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) (e : Fin N → ℕ)
    (S : Finset (Fin N)) : Good (k := k) T m (∑ i ∈ S, e i) (∏ i ∈ S, ψ i ^ e i) := by
  induction S using Finset.induction_on with
  | empty => simpa using good_one
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact good_mul hS0a hp hU hT hm (good_pow hS0a hp hU hT hm (hψ a) _) ih

end PadicSections.G.LocusGoodFunctions
