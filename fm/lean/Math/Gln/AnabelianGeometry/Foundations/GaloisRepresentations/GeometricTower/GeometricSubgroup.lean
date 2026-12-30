import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields

theorem galois_apply_mem_constants₃ {p : ℕ} {K : Type} [Field K] (σ : HE.GK K) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : σ x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

def GeometricSubgroup₂ (p : ℕ) (K : Type) [Field K] : Subgroup (HE.GK K) where
  carrier := {g | ∀ x ∈ HE.kSet (K := K) p, g x = x}
  one_mem' := fun x _ => rfl
  mul_mem' := fun {a b} ha hb x hx => by
    rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  inv_mem' := fun {a} ha x hx => by
    have h := ha x hx
    rw [AlgEquiv.aut_inv]
    conv_lhs => rw [← h]
    exact a.symm_apply_apply x

theorem geometricSubgroup₂_mem {p : ℕ} {K : Type} [Field K] (g : HE.GK K) :
    g ∈ GeometricSubgroup₂ p K ↔ g ∈ HE.barPart p ⊤ := by
  constructor
  · intro h; exact ⟨Subgroup.mem_top g, h⟩
  · intro h; exact h.2

instance geometricSubgroup₂_normal (p : ℕ) (K : Type) [Field K] : (GeometricSubgroup₂ p K).Normal where
  conj_mem := fun n hn g x hx => by
    have h1 : g⁻¹ x ∈ HE.kSet (K := K) p := galois_apply_mem_constants₃ g⁻¹ hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hn _ h1, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

theorem geometricSubgroup₂_fix {p : ℕ} {K : Type} [Field K] {g : HE.GK K} (hg : g ∈ GeometricSubgroup₂ p K)
    (c : kk p K) : g (c : HE.Cl K) = c := by
  obtain ⟨c, hc⟩ := c
  show g c = c
  induction hc using Subfield.closure_induction with
  | mem x hx => exact hg x hx
  | one => exact map_one g
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | neg x _ hx => rw [map_neg, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

theorem pow_apply_constant_eq_pow_pow {K : Type} [Field K] {p : ℕ} (ph0 : HE.GK K) (q : ℕ)
    (h : ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ q) :
    ∀ (m : ℕ) (c : kk p K), (ph0 ^ m) (c : HE.Cl K) = (c : HE.Cl K) ^ (q ^ m) := by
  intro m
  induction m with
  | zero => intro c; simp
  | succ m ih =>
    intro c
    rw [pow_succ', AlgEquiv.mul_apply, ih c, map_pow, h c, ← pow_mul, pow_succ', mul_comm]

def OpenSubgroupHasFiniteIndex : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) → H.FiniteIndex

end G
end PadicSections
