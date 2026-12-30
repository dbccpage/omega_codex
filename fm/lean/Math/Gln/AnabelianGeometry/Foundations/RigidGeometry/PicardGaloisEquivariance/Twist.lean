import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.UnitBall
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Tw
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem eq_of_laurentCoeff_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 fun j i => by simp [map_sub, h]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem laurentCoeff_one_eq_ite (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  have h := L.cs 1 j i
  rwa [map_one] at h

theorem laurentCoeff_pt (j : Fin (r + 1)) (z : S) :
    L.co (L.pt j z) = L.co 1 - (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) := by
  have hex : ∃ x, L.co x = (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) := by
    rw [L.rg]
    refine ⟨⟨‖z‖, fun j' i => norm_single_single_neg_one_le j z j' i⟩, fun j' => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atBot.2 ⟨-2, fun i hi => ?_⟩
    rw [Pi.single_apply]
    split_ifs with h
    · subst h
      rw [Pi.single_apply, if_neg (by omega)]
    · rfl
  have hof : L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z))) = (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) :=
    epsilon_spec hex
  unfold Lr.pt
  rw [map_sub, hof]

variable (σ : S ≃+* S)

theorem continuous_of_norm_map_eq₂ (hσ : ∀ z, ‖σ z‖ = ‖z‖) : Continuous σ := by
  have : Isometry σ := AddMonoidHomClass.isometry_of_norm σ hσ
  exact this.continuous

theorem exists_laurentCoeff_eq_map (hσ : ∀ z, ‖σ z‖ = ‖z‖) (x : K) : ∃ x', L.co x' = fun j i => σ (L.co x j i) := by
  have hx := (L.rg (L.co x)).1 ⟨x, rfl⟩
  refine (L.rg _).2 ?_
  obtain ⟨M, hM⟩ := hx.1
  refine ⟨⟨M, fun j i => by rw [hσ]; exact hM j i⟩, fun j => ?_⟩
  have h2 := ((continuous_of_norm_map_eq₂ σ hσ).tendsto 0).comp (hx.2 j)
  rw [map_zero] at h2
  exact h2

def CoeffTwist (x : K) : K := L.of fun j i => σ (L.co x j i)

theorem co_coeffTwist (hσ : ∀ z, ‖σ z‖ = ‖z‖) (x : K) : L.co (CoeffTwist L σ x) = fun j i => σ (L.co x j i) :=
  epsilon_spec (exists_laurentCoeff_eq_map L σ hσ x)

theorem coeffTwist_sub (hσ : ∀ z, ‖σ z‖ = ‖z‖) (x y : K) : CoeffTwist L σ (x - y) = CoeffTwist L σ x - CoeffTwist L σ y := by
  apply eq_of_laurentCoeff_eq L
  funext j i
  simp only [co_coeffTwist L σ hσ, map_sub, Pi.sub_apply]

theorem coeffTwist_one (hσ : ∀ z, ‖σ z‖ = ‖z‖) : CoeffTwist L σ 1 = 1 := by
  apply eq_of_laurentCoeff_eq L
  funext j i
  simp only [co_coeffTwist L σ hσ, laurentCoeff_one_eq_ite]
  split_ifs <;> simp

theorem coeffTwist_mul (hσ : ∀ z, ‖σ z‖ = ‖z‖) (x y : K) : CoeffTwist L σ (x * y) = CoeffTwist L σ x * CoeffTwist L σ y := by
  apply eq_of_laurentCoeff_eq L
  funext j n
  have h1 := L.mu (CoeffTwist L σ x) (CoeffTwist L σ y) j n
  have h2 := (L.mu x y j n).map σ (continuous_of_norm_map_eq₂ σ hσ)
  simp only [co_coeffTwist L σ hσ] at h1 ⊢
  have h3 : (⇑σ ∘ fun i => L.co x j i * L.co y j (n - i)) = fun i => σ (L.co x j i) * σ (L.co y j (n - i)) := by
    funext i; simp
  rw [h3] at h2
  exact h2.unique h1

theorem norm_coeffTwist (hσ : ∀ z, ‖σ z‖ = ‖z‖) (x : K) : ‖CoeffTwist L σ x‖ = ‖x‖ := by
  have key : ∀ ρ ≥ (0 : ℝ), ‖CoeffTwist L σ x‖ ≤ ρ ↔ ‖x‖ ≤ ρ := fun ρ hρ => by
    rw [L.nr _ _ hρ, L.nr _ _ hρ, co_coeffTwist L σ hσ]
    simp only [hσ]
  exact le_antisymm ((key _ (norm_nonneg _)).2 le_rfl) ((key _ (norm_nonneg _)).1 le_rfl)

theorem coeffTwist_pt (hσ : ∀ z, ‖σ z‖ = ‖z‖) (j : Fin (r + 1)) (z : S) : CoeffTwist L σ (L.pt j z) = L.pt j (σ z) := by
  apply eq_of_laurentCoeff_eq L
  funext j' i
  rw [co_coeffTwist L σ hσ, laurentCoeff_pt, laurentCoeff_pt]
  simp only [Pi.sub_apply, map_sub, laurentCoeff_one_eq_ite]
  congr 1
  · split_ifs <;> simp
  · rw [Pi.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · simp
end Tw
end PadicSections.G.LocalCurveModels
