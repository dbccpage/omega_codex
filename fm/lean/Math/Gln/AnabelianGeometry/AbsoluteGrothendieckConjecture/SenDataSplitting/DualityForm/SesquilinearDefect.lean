import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.W71.Du
open Matrix
noncomputable section

variable {S : Type} [CommRing S] {g n R : ℕ}

def boundaryKoszulVector (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (a b : ProPSurfaceGroupDuality.Gen g n → S) : ProPSurfaceGroupDuality.Gen g n → S :=
  (ProPSurfaceGroupDuality.bd u ⬝ᵥ a) • b - (ProPSurfaceGroupDuality.bd u ⬝ᵥ b) • a

def defectMatrix (E : S → S) (ι : S →+* S) (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (K : Matrix (ProPSurfaceGroupDuality.Gen g n) (ProPSurfaceGroupDuality.Gen g n) S) :
    Matrix (ProPSurfaceGroupDuality.Gen g n) (ProPSurfaceGroupDuality.Gen g n) S :=
  (ProPSurfaceGroupDuality.ChainToCochainMatrix u).map E + ProPSurfaceGroupDuality.ChainToCochainMatrix u - ProPSurfaceGroupDuality.ChainToCochainMatrix u * K - (K.map ι)ᵀ * ProPSurfaceGroupDuality.ChainToCochainMatrix u

section
variable (E : S → S) (hEa : ∀ a b, E (a + b) = E a + E b) (hEm : ∀ a b, E (a * b) = E a * b + a * E b)
include hEa

def derivationAddHom₂ : S →+ S where
  toFun := E
  map_zero' := by have := hEa 0 0; rw [add_zero] at this; exact left_eq_add.mp this
  map_add' := hEa

theorem derivation_finset_sum {ι' : Type} (s : Finset ι') (f : ι' → S) : E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) :=
  map_sum (derivationAddHom₂ E hEa) f s

include hEm
theorem derivation_dotProduct {m : Type} [Fintype m] (x y : m → S) : E (x ⬝ᵥ y) = (E ∘ x) ⬝ᵥ y + x ⬝ᵥ (E ∘ y) := by
  unfold dotProduct
  rw [derivation_finset_sum E hEa, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hEm _ _

theorem E_mulVec {m : Type} [Fintype m] (B : Matrix m m S) (y : m → S) :
    E ∘ (B *ᵥ y) = B.map E *ᵥ y + B *ᵥ (E ∘ y) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, mulVec]
  rw [derivation_dotProduct E hEa hEm]
  rfl
end

theorem dot_ι {m : Type} [Fintype m] (ι : S →+* S) (x y : m → S) : (ι ∘ x) ⬝ᵥ (ι ∘ y) = ι (x ⬝ᵥ y) := by
  simp [dotProduct, map_sum, map_mul]

theorem bf_defect_eq (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement) (E : S → S) (hEa : ∀ a b, E (a + b) = E a + E b)
    (hEm : ∀ a b, E (a * b) = E a * b + a * E b) (ι : S →+* S) (hιE : ∀ a, E (ι a) = ι (E a))
    (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1) (hιu : ∀ j, ι (u j) = ((u j)⁻¹ : Sˣ))
    (Dm : ProPSurfaceGroupDuality.Gen g n → Fin R → S) (T : Matrix (Fin R) (Fin R) S) (K : Matrix (ProPSurfaceGroupDuality.Gen g n) (ProPSurfaceGroupDuality.Gen g n) S)
    (hK : ∀ j r, E (Dm j r) + (T *ᵥ Dm j) r = ∑ l, K l j * Dm l r)
    (hker : ∀ h : ProPSurfaceGroupDuality.Gen g n → S, (∀ r, ∑ t, h t * Dm t r = 0) → ∃ f : S, ∀ t, h t = f * ProPSurfaceGroupDuality.rho u t)
    (h h' k k' : ProPSurfaceGroupDuality.Gen g n → S) (hh : ProPSurfaceGroupDuality.bd u ⬝ᵥ h = 0) (hh' : ProPSurfaceGroupDuality.bd u ⬝ᵥ h' = 0)
    (hk : ∀ r, E (∑ t, h t * Dm t r) + (T *ᵥ fun r => ∑ t, h t * Dm t r) r = ∑ t, k t * Dm t r)
    (hk' : ∀ r, E (∑ t, h' t * Dm t r) + (T *ᵥ fun r => ∑ t, h' t * Dm t r) r = ∑ t, k' t * Dm t r) :
    E (ProPSurfaceGroupDuality.bf u h (ι ∘ h')) + ProPSurfaceGroupDuality.bf u h (ι ∘ h') - ProPSurfaceGroupDuality.bf u k (ι ∘ h') - ProPSurfaceGroupDuality.bf u h (ι ∘ k') =
      (ι ∘ h') ⬝ᵥ (defectMatrix E ι u K *ᵥ h) := by
  obtain ⟨-, -, -, -, -, hρ1, hρ2, -⟩ := hF S g n u hrel
  have hρι : ProPSurfaceGroupDuality.rho u⁻¹ = ι ∘ ProPSurfaceGroupDuality.rho u := (hB.1 S S ι g n u u⁻¹ hrel hιu).1
  have hbdι : ∀ x : ProPSurfaceGroupDuality.Gen g n → S, ProPSurfaceGroupDuality.bd u⁻¹ ⬝ᵥ (ι ∘ x) = ι (ProPSurfaceGroupDuality.bd u ⬝ᵥ x) := by
    intro x
    rw [← dot_ι]
    congr 1
    funext j
    simp [ProPSurfaceGroupDuality.bd, hιu]
  have hlift : ∀ x : ProPSurfaceGroupDuality.Gen g n → S, ∀ r, E (∑ t, x t * Dm t r) + (T *ᵥ fun r => ∑ t, x t * Dm t r) r =
      ∑ l, (E (x l) + (K *ᵥ x) l) * Dm l r := by
    intro x r
    have A1 : E (∑ t, x t * Dm t r) = ∑ t, (E (x t) * Dm t r + x t * E (Dm t r)) := by
      rw [derivation_finset_sum E hEa]
      simp only [hEm]
    have A2 : (T *ᵥ fun r => ∑ t, x t * Dm t r) r = ∑ t, x t * (T *ᵥ Dm t) r := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    calc E (∑ t, x t * Dm t r) + (T *ᵥ fun r => ∑ t, x t * Dm t r) r
        = ∑ t, E (x t) * Dm t r + ∑ t, x t * ∑ l, K l t * Dm l r := by
          rw [A1, A2, Finset.sum_add_distrib, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_add, hK t r]
      _ = ∑ l, (E (x l) + (K *ᵥ x) l) * Dm l r := by
          simp only [add_mul, Finset.sum_add_distrib, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdiff : ∀ x y : ProPSurfaceGroupDuality.Gen g n → S,
      (∀ r, E (∑ t, x t * Dm t r) + (T *ᵥ fun r => ∑ t, x t * Dm t r) r = ∑ t, y t * Dm t r) →
      ∃ f : S, y = (E ∘ x + K *ᵥ x) + f • ProPSurfaceGroupDuality.rho u := by
    intro x y hy
    obtain ⟨f, hf⟩ := hker (y - (E ∘ x + K *ᵥ x)) fun r => by
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, sub_mul, Finset.sum_sub_distrib]
      rw [← hy r, hlift x r]
      exact sub_self _
    refine ⟨f, funext fun t => ?_⟩
    have := hf t
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this, Pi.add_apply]
    ring
  obtain ⟨f, rfl⟩ := hdiff h k hk
  obtain ⟨f', rfl⟩ := hdiff h' k' hk'
  have hιk : ι ∘ (E ∘ h' + K *ᵥ h' + f' • ProPSurfaceGroupDuality.rho u) = ι ∘ (E ∘ h') + (K.map ι) *ᵥ (ι ∘ h') +
      ι f' • ProPSurfaceGroupDuality.rho u⁻¹ := by
    funext t
    simp [hρι, mulVec, dotProduct, map_sum, map_mul]
  simp only [ProPSurfaceGroupDuality.bf]
  rw [hιk, derivation_dotProduct E hEa hEm, E_mulVec E hEa hEm]
  have hEι : E ∘ (ι ∘ h') = ι ∘ (E ∘ h') := by funext t; exact hιE _
  rw [hEι]
  have h1 : (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ ProPSurfaceGroupDuality.rho u) = 0 := by
    have := hρ1 (ι ∘ h')
    simp only [ProPSurfaceGroupDuality.bf] at this
    rw [this, hbdι, hh', map_zero]
  have h2 : ProPSurfaceGroupDuality.rho u⁻¹ ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) = 0 := by
    have := hρ2 h
    simp only [ProPSurfaceGroupDuality.bf] at this
    rw [this, hh, neg_zero]
  have ek : (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (E ∘ h + K *ᵥ h + f • ProPSurfaceGroupDuality.rho u)) =
      (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (E ∘ h)) + (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (K *ᵥ h)) +
        f * ((ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ ProPSurfaceGroupDuality.rho u)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have ek' : (ι ∘ (E ∘ h') + (K.map ι) *ᵥ (ι ∘ h') + ι f' • ProPSurfaceGroupDuality.rho u⁻¹) ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) =
      (ι ∘ (E ∘ h')) ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) + (ι ∘ h') ⬝ᵥ ((K.map ι)ᵀ *ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h)) +
        ι f' * (ProPSurfaceGroupDuality.rho u⁻¹ ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h)) := by
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_mulVec (ι ∘ h'),
      vecMul_transpose]
  have eM : (ι ∘ h') ⬝ᵥ (defectMatrix E ι u K *ᵥ h) = (ι ∘ h') ⬝ᵥ ((ProPSurfaceGroupDuality.ChainToCochainMatrix u).map E *ᵥ h) +
      (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) - (ι ∘ h') ⬝ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (K *ᵥ h)) -
        (ι ∘ h') ⬝ᵥ ((K.map ι)ᵀ *ᵥ (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h)) := by
    simp only [defectMatrix, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, mulVec_mulVec]
  rw [ek, ek', eM, h1, h2, dotProduct_add]
  ring

end
end AbsoluteGrothendieck.W71.Du
