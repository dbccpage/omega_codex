import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.DoubleCosetFinite
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open Polynomial

theorem indep_eig {V : Type*} [AddCommGroup V] [Module ℂ V] {ι P : Type*} (T : P → V →ₗ[ℂ] V)
    (lam : ι → P → ℂ) (s : Finset ι) :
    ∀ v : ι → V, (∀ τ ∈ s, ∀ p, T p (v τ) = lam τ p • v τ) →
      (∀ τ ∈ s, ∀ τ' ∈ s, τ ≠ τ' → ∃ p, lam τ p ≠ lam τ' p) → ∑ τ ∈ s, v τ = 0 → ∀ τ ∈ s, v τ = 0 := by
  induction s using Finset.induction_on with
  | empty => intro v _ _ _ τ hτ; simp at hτ
  | insert τ₀ s hτ₀ ih =>
    intro v heig hdist hsum
    rw [Finset.sum_insert hτ₀] at hsum
    have hs : ∀ τ ∈ s, v τ = 0 := by
      intro τ₁ hτ₁
      have hne : τ₁ ≠ τ₀ := fun h => hτ₀ (h ▸ hτ₁)
      obtain ⟨p, hp⟩ := hdist τ₁ (Finset.mem_insert_of_mem hτ₁) τ₀ (Finset.mem_insert_self _ _) hne
      let w : ι → V := fun τ => (lam τ p - lam τ₀ p) • v τ
      have hw : ∀ τ ∈ s, ∀ q, T q (w τ) = lam τ q • w τ := by
        intro τ hτ q
        simp only [w, map_smul, heig τ (Finset.mem_insert_of_mem hτ) q, smul_comm (lam τ q)]
      have hwd : ∀ τ ∈ s, ∀ τ' ∈ s, τ ≠ τ' → ∃ p, lam τ p ≠ lam τ' p := fun τ hτ τ' hτ' h =>
        hdist τ (Finset.mem_insert_of_mem hτ) τ' (Finset.mem_insert_of_mem hτ') h
      have hws : ∑ τ ∈ s, w τ = 0 := by
        have h1 : T p (v τ₀ + ∑ τ ∈ s, v τ) - lam τ₀ p • (v τ₀ + ∑ τ ∈ s, v τ) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_zero]
        rw [map_add, map_sum, heig τ₀ (Finset.mem_insert_self _ _) p, smul_add, Finset.smul_sum] at h1
        rw [← h1]
        simp only [w, sub_smul]
        rw [Finset.sum_sub_distrib]
        have h2 : ∀ τ ∈ s, T p (v τ) = lam τ p • v τ := fun τ hτ => heig τ (Finset.mem_insert_of_mem hτ) p
        rw [Finset.sum_congr rfl h2]
        abel
      have := ih w hw hwd hws τ₁ hτ₁
      simp only [w] at this
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hp)
    intro τ hτ
    rcases Finset.mem_insert.1 hτ with h | h
    · subst h
      rw [Finset.sum_eq_zero hs, add_zero] at hsum
      exact hsum
    · exact hs τ h

theorem eq_of_esymm {N : ℕ} (a b : Multiset ℂ) (ha : Multiset.card a = N) (hb : Multiset.card b = N)
    (h : ∀ j ≤ N, a.esymm j = b.esymm j) : a = b := by
  have hp : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    ext m
    by_cases hm : m ≤ N
    · rw [Multiset.prod_X_sub_C_coeff a (ha ▸ hm), Multiset.prod_X_sub_C_coeff b (hb ▸ hm), ha, hb,
        h (N - m) (Nat.sub_le _ _)]
    · push_neg at hm
      rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hb]; exact hm
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, ha]; exact hm
  rw [← roots_multiset_prod_X_sub_C a, hp, roots_multiset_prod_X_sub_C b]

section hk
variable {k : Type} [Field k] [NumberField k] {N : ℕ}

def heckeL (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : (RamanujanSelberg.G k N → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k N → ℂ) where
  toFun f := RamanujanSelberg.hecke w x f
  map_add' f g := by
    funext z
    show RamanujanSelberg.hecke w x (f + g) z = RamanujanSelberg.hecke w x f z + RamanujanSelberg.hecke w x g z
    unfold RamanujanSelberg.hecke
    have hO := ArtinGaloisProofs.ThetaSpectralExpansion.hkFin k w N x
    rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO,
      finsum_mem_eq_finite_toFinset_sum _ hO, ← Finset.sum_add_distrib]
    rfl
  map_smul' c f := by
    funext z
    show RamanujanSelberg.hecke w x (c • f) z = c * RamanujanSelberg.hecke w x f z
    unfold RamanujanSelberg.hecke
    have hO := ArtinGaloisProofs.ThetaSpectralExpansion.hkFin k w N x
    rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, Finset.mul_sum]
    rfl

theorem heckeL_apply (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (f : RamanujanSelberg.G k N → ℂ) :
    heckeL w x f = RamanujanSelberg.hecke w x f := rfl
end hk

end ArtinGaloisProofs.HeckeSpectralProjection
