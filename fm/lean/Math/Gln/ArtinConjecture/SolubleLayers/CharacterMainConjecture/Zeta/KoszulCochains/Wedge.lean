import Mathlib

namespace ArtinSoluble.C.Zeta.KoszulCochains
variable {G X M F Λ : Type} [AddCommGroup M] [CommRing F] [CommRing Λ] {m : ℕ}

def wedge (T : G → M →+ M) (E : (Fin m → G) → M →+ F) (g : Fin (m + 1) → G) : M →+ F :=
  .mk' (fun φ => ∑ i : Fin (m + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (T (g i) φ))
    (by simp [mul_add, Finset.sum_add_distrib])

theorem wedge_apply (T : G → M →+ M) (E : (Fin m → G) → M →+ F) (g φ) :
    wedge T E g φ = ∑ i : Fin (m + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (T (g i) φ) := rfl

theorem wedge_wedge {P Q P' Q' : G → M →+ M} (E : (Fin m → G) → M →+ F) (g φ)
    (h : ∀ a b, Q b (P a φ) + Q' b (P' a φ) = Q a (P b φ) + Q' a (P' b φ)) :
    wedge P (wedge Q E) g φ = -wedge P' (wedge Q' E) g φ := by
  simp only [eq_neg_iff_add_eq_zero, wedge_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← pow_add,
    ← mul_add, ← map_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p => (p.1.succAbove p.2, p.2.predAbove p.1)) (fun p => ?_)
    (fun p _ e => Fin.succAbove_ne _ _ (congrArg Prod.fst e)) (by simp)
    (by simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove])
  simp only [Function.comp_def, Fin.succAbove_succAbove_predAbove, Fin.succAbove_succAbove_succAbove_predAbove,
    Fin.neg_one_pow_succAbove_add_predAbove]
  rw [h]; ring

theorem alt_mem (B : AddSubgroup F) {f : Fin m → F} (h : ∀ i, f i ∈ B) : ∑ i : Fin m, (-1) ^ i.1 * f i ∈ B :=
  sum_mem fun i _ => by simpa using zsmul_mem (h i) ((-1) ^ i.1)

theorem wedge_cons {T : G → M →+ M} (E : (Fin m → G) → M →+ F) (g : G) {u : Fin m → G} {φ : M} (h : ∀ i, T (u i) φ = 0) :
    wedge T E (Fin.cons g u) φ = E u (T g φ) := by
  simp [wedge_apply, Fin.sum_univ_succ, h]

variable [CommGroup G] [MulAction G X]

def cup (y : G → X → Λ) (g : G) : (X → Λ) →+ X → Λ :=
  .mk' (fun φ z => y g z * φ (g • z)) fun _ _ => by ext; simp [mul_add]

theorem cup_apply (y : G → X → Λ) (g φ z) : cup y g φ z = y g z * φ (g • z) := rfl

def del (ψ : G → Λ) (g : G) : (X → Λ) →+ X → Λ := cup (fun g _ => ψ g) g - .id _

theorem del_apply (ψ : G → Λ) (g φ) (z : X) : del ψ g φ z = ψ g * φ (g • z) - φ z := rfl

theorem del_cup {y : G → X → Λ} {χ : G → Λ} (hy : ∀ a b, del χ a (y b) = del χ b (y a)) (ψ : G → Λ)
    (E : (Fin m → G) → (X → Λ) →+ F) (g φ) :
    wedge (del ψ) (wedge (cup fun g z => ψ g * y g z) E) g φ =
      -wedge (cup fun g z => ψ g * y g z) (wedge (del fun g => χ g * ψ g) E) g φ :=
  wedge_wedge _ _ _ fun a b => by
    ext z
    have := congrFun (hy a b) z
    simp only [Pi.add_apply, del_apply, cup_apply, smul_smul, mul_comm b a] at this ⊢
    linear_combination (-ψ a * ψ b * φ ((a * b) • z)) * this

end ArtinSoluble.C.Zeta.KoszulCochains
