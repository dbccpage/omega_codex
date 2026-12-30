import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem galois_apply_of_mem_kSet₂ {p : ℕ} (s : HE.GK K) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) :
    s c ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem frobenius_pow_apply_constant {p : ℕ} {q : ℕ} (ph : HE.GK K)
    (hph : ∀ c ∈ HE.kSet (K := K) p, ph c = c ^ q) :
    ∀ d : ℕ, ∀ c ∈ HE.kSet (K := K) p, (ph ^ d) c = c ^ (q ^ d)
  | 0 => fun c _ => by simp
  | d + 1 => fun c hc => by
    rw [pow_succ, AlgEquiv.mul_apply, hph c hc, map_pow,
      frobenius_pow_apply_constant ph hph d c hc, ← pow_mul, pow_succ]

theorem reciprocity_frobenius_reduction {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    {R : Type} [CommGroup R] (et : HE.GK K →* R) (ph : HE.GK K)
    (hph : ∀ c ∈ HE.kSet (K := K) p, ph c = c ^ Nat.card ka)
    {a : K} (ha : a ≠ 0) {D : B.HDiv ka K} (hD : B.IsDivOf ka K a D)
    (hgeo : ∀ g : B.HPlace ka K → HE.GK K,
      (∀ x ∈ D.support, (∀ c ∈ HE.kSet (K := K) p, g x c = c) ∧ IsFrobeniusOverPlace x (g x * ph ^ x.deg)) →
      ∏ x ∈ D.support, et (g x) ^ D x = 1) :
    ∏ x ∈ D.support, et (frX x) ^ D x = 1 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  let g : B.HPlace ka K → HE.GK K := fun x => frX x * (ph ^ x.deg)⁻¹
  have hgx : ∀ x, g x * ph ^ x.deg = frX x := fun x => by simp [g]
  have hg : ∀ x ∈ D.support, (∀ c ∈ HE.kSet (K := K) p, g x c = c) ∧ IsFrobeniusOverPlace x (g x * ph ^ x.deg) := by
    intro x _
    refine ⟨fun c hc => ?_, by rw [hgx]; exact isFrobeniusOverPlace_chosenFrobenius hp hK x⟩
    obtain ⟨w, hb, hw⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK x
    set c' := (ph ^ x.deg)⁻¹ c
    have hc' : c' ∈ HE.kSet (K := K) p := galois_apply_of_mem_kSet₂ _ hc
    have h1 : (ph ^ x.deg) c' = c := by simp [c']
    have hQ : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka ^ x.deg := by
      have h0 := PlaceBelowFiniteField.card_ne_zero_of_frob w _ hw
      rw [hb] at h0 ⊢
      exact card_residueField_eq_card_pow_deg₂ x h0
    show frX x ((ph ^ x.deg)⁻¹ c) = c
    rw [frobAt_apply_constant hp _ w hw c' hc', hQ, ← frobenius_pow_apply_constant ph hph x.deg c' hc', h1]
  have key := hgeo g hg
  have hsplit : ∀ x ∈ D.support, et (frX x) ^ D x = et (g x) ^ D x * et ph ^ ((x.deg : ℤ) * D x) := by
    intro x _
    rw [← hgx, map_mul, map_pow, mul_zpow, zpow_mul, zpow_natCast]
  have hzs : ∀ (b : R) (f : B.HPlace ka K → ℤ) (s : Finset (B.HPlace ka K)),
      ∏ x ∈ s, b ^ f x = b ^ (∑ x ∈ s, f x) := by
    intro b f s
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s hy ih => rw [Finset.prod_insert hy, Finset.sum_insert hy, ih, zpow_add]
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, key, one_mul, hzs]
  have h0 := deg_eq_zero_of_isDivOf₃ hK ha hD
  unfold B.HDiv.deg Finsupp.sum at h0
  rw [show (∑ x ∈ D.support, (x.deg : ℤ) * D x) = ∑ x ∈ D.support, D x * (x.deg : ℤ) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h0, zpow_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections
