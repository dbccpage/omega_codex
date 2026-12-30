import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SortingHomotopy.ConeHomotopy
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SortingHomotopyCoboundary
variable {Z : Type}

def Good {n k : ℕ} (T : Set (Fin n → Z)) (φ : Z → Z) (x : Fin k → Z) : Prop := ∃ σ ∈ T, ∀ i, φ (x i) ∈ Set.range σ

theorem good_inj {n k : ℕ} {T : Set (Fin n → Z)} {φ : Z → Z} {ty : Z → Fin n} (hty : ∀ σ ∈ T, ∀ i, ty (σ i) = i)
    {x : Fin k → Z} (hx : Good T φ x) : ∀ i j, ty (φ (x i)) = ty (φ (x j)) → φ (x i) = φ (x j) := by
  intro i j hij
  obtain ⟨σ, hσ, h⟩ := hx
  obtain ⟨a, ha⟩ := h i
  obtain ⟨b, hb⟩ := h j
  rw [← ha, ← hb, hty σ hσ, hty σ hσ] at hij
  rw [← ha, ← hb, hij]

theorem good_act {n k : ℕ} {G : Type} {act : G → Z → Z} {T : Set (Fin n → Z)} {φ : Z → Z}
    (hφ : ∀ g z, φ (act g z) = act g (φ z)) (hT : ∀ g, ∀ σ ∈ T, (fun i => act g (σ i)) ∈ T) (g : G)
    {x : Fin k → Z} (hx : Good T φ x) : Good T φ (fun i => act g (x i)) := by
  obtain ⟨σ, hσ, h⟩ := hx
  refine ⟨fun i => act g (σ i), hT g σ hσ, fun i => ?_⟩
  obtain ⟨a, ha⟩ := h i
  exact ⟨a, by simp only [hφ, ← ha]⟩

theorem core (Z G : Type) (act : G → Z → Z) (n : ℕ) (T : Set (Fin (n + 1) → Z)) (φ : Z → Z) (ty : Z → Fin (n + 1))
    (D : (Fin (n + 1) → Z) →₀ ℤ) (B : (Fin n → Z) →₀ ℤ)
    (hφ : ∀ g z, φ (act g z) = act g (φ z)) (hT : ∀ g, ∀ σ ∈ T, (fun i => act g (σ i)) ∈ T)
    (hty : ∀ σ ∈ T, ∀ i, ty (σ i) = i) (hinv : ∀ g, ∃ g', ∀ z, act g' (act g z) = z)
    (hD : ∀ σ' ∈ D.support, ∃ σ ∈ T, ∀ i, φ (σ' i) ∈ Set.range σ)
    (hB : ∀ τ ∈ B.support, ∃ σ ∈ T, ∀ i, φ (τ i) ∈ Set.range σ)
    (hDB : ∀ f : (Fin n → Z) → ℂ, (∀ g τ, f (fun i => act g (τ i)) = f τ) → ev D (dl f) = ev B f) :
    ∃ (a : (Fin (n + 1) → Z) →₀ ℤ) (P : (Fin (n + 2) → Z) →₀ ℤ) (R : (Fin (n + 1) → Z) →₀ ℤ),
      (∀ σ ∈ a.support, σ ∈ T) ∧
      (∀ τ ∈ P.support, ∃ σ ∈ D.support, ∀ i, τ i ∈ Set.range σ ∪ Set.range (φ ∘ σ)) ∧
      (∀ ρ ∈ R.support, ∃ τ ∈ B.support, ∀ i, ρ i ∈ Set.range τ ∪ Set.range (φ ∘ τ)) ∧
      ∀ f : (Fin (n + 1) → Z) → ℂ, (∀ g σ, f (fun i => act g (σ i)) = f σ) →
        ev D f = ev a f + ev P (dl f) + ev R f := by
  refine ⟨lift (fun σ' => psi ty (n + 1) (φ ∘ σ')) D, lift (fun σ' => SortingConeHomotopy ty φ (n + 1) σ') D,
    lift (fun τ => SortingConeHomotopy ty φ n τ) B, ?_, ?_, ?_, ?_⟩
  · refine carr_lift₂ _ _ fun σ' hσ' => ?_
    obtain ⟨σ, hσ, h⟩ := hD σ' hσ'
    refine carr_mono₂ ?_ (psi_top ty σ (hty σ hσ) (φ ∘ σ') fun j => ?_)
    · intro t ht; rw [ht]; exact hσ
    · obtain ⟨a, ha⟩ := h j; exact ⟨a, ha.symm⟩
  · exact carr_lift₂ _ _ fun σ' hσ' => carr_mono₂ (fun t ht => ⟨σ', hσ', ht⟩) (carr_Kc_range_union ty φ (n + 1) σ')
  · exact carr_lift₂ _ _ fun τ hτ => carr_mono₂ (fun t ht => ⟨τ, hτ, ht⟩) (carr_Kc_range_union ty φ n τ)
  · intro f hf
    set g : (Fin n → Z) → ℂ := fun τ => if Good T φ τ then ev (SortingConeHomotopy ty φ n τ) f else 0 with hg
    have hgi : ∀ g0 τ, g (fun i => act g0 (τ i)) = g τ := by
      intro g0 τ
      have hiff : Good T φ (fun i => act g0 (τ i)) ↔ Good T φ τ := by
        refine ⟨fun h => ?_, good_act hφ hT g0⟩
        obtain ⟨g', hg'⟩ := hinv g0
        have := good_act hφ hT g' h
        simpa only [hg'] using this
      simp only [hg, hiff]
      split_ifs with hgood
      · have hs : ∀ i, ty (act g0 (φ (τ i))) = ty (φ (τ i)) := by
          intro i
          obtain ⟨σ, hσ, h⟩ := hgood
          obtain ⟨a, ha⟩ := h i
          rw [← ha, hty σ hσ]
          exact hty _ (hT g0 σ hσ) a
        refine (ev_Kc_comp ty φ (act g0) (hφ g0) n τ hs f).trans ?_
        exact ev_congr _ _ _ fun t _ => hf g0 t
      · rfl
    have hB' : ev (lift (fun τ => SortingConeHomotopy ty φ n τ) B) f = ev B g := by
      rw [ev_lift]
      refine ev_congr _ _ _ fun τ hτ => ?_
      simp only [hg]; rw [if_pos (show Good T φ τ from hB τ hτ)]
    rw [hB', ← hDB g hgi, ev_lift, ev_lift, ← chainEval_add_fun, ← chainEval_add_fun]
    refine ev_congr _ _ _ fun σ' hσ' => ?_
    have hgood : Good T φ σ' := hD σ' hσ'
    rw [eq_ev_psi_add_ev_Kc_add_bK ty φ (n + 1) σ' (good_inj hty hgood) f]
    congr 1
    show (∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val * ev (SortingConeHomotopy ty φ n (σ' ∘ i.succAbove)) f) = dl g σ'
    unfold dl
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]; rw [if_pos]
    obtain ⟨σ, hσ, h⟩ := hgood
    exact ⟨σ, hσ, fun j => h _⟩

end ArtinGaloisProofs.SortingHomotopyCoboundary
