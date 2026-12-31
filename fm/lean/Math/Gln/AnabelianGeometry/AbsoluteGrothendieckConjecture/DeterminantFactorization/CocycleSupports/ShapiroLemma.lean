import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CongruenceSubgroup
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pos_pow_mem_of_isOpen_inertia (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (s : padicInertiaSubgroup p) :
    ∃ k : ℕ, 0 < k ∧ s ^ k ∈ G := by
  have : Finite (padicInertiaSubgroup p ⧸ G) := Subgroup.quotient_finite_of_isOpen G hG
  have key : ∀ i j : ℕ, i < j → ((s ^ i : padicInertiaSubgroup p) : padicInertiaSubgroup p ⧸ G) = ((s ^ j : padicInertiaSubgroup p) : padicInertiaSubgroup p ⧸ G) →
      ∃ k : ℕ, 0 < k ∧ s ^ k ∈ G := fun i j hij e => by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have e2 := QuotientGroup.eq.1 e
    rwa [show j = i + (j - i) by omega, pow_add, inv_mul_cancel_left] at e2
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => ((s ^ k : padicInertiaSubgroup p) : padicInertiaSubgroup p ⧸ G))
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h e
  · exact key j i h e.symm

theorem shapiro_exists_coboundary_permutation_module {Γ X : Type} [Group Γ] (H G : Subgroup Γ) (hfin : ∀ s ∈ H, ∃ k : ℕ, 0 < k ∧ s ^ k ∈ G)
    (act : Γ → X → X) (hone : ∀ y, act 1 y = y)
    (hmul : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y, act (σ * τ) y = act σ (act τ y))
    (S : Set X) (hS : ∀ σ ∈ H, ∀ y ∈ S, act σ y ∈ S) (C : Γ → X → ℤ_[p])
    (hC : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y, C (σ * τ) y = C σ y + C τ (act σ⁻¹ y))
    (hvan : ∀ g ∈ G, ∀ y ∈ S, C g y = 0) :
    ∃ μ : X → ℤ_[p], ∀ σ ∈ H, ∀ y ∈ S, C σ y = μ (act σ⁻¹ y) - μ y := by
  classical
  have hinv : ∀ σ ∈ H, ∀ y, act σ⁻¹ (act σ y) = y := fun σ hσ y => by
    rw [← hmul _ (H.inv_mem hσ) _ hσ, inv_mul_cancel, hone]
  have hinv' : ∀ σ ∈ H, ∀ y, act σ (act σ⁻¹ y) = y := fun σ hσ y => by
    rw [← hmul _ hσ _ (H.inv_mem hσ), mul_inv_cancel, hone]
  let r : Setoid X :=
    { r := fun y y' => ∃ σ ∈ H, act σ y = y'
      iseqv := ⟨fun y => ⟨1, H.one_mem, hone y⟩,
        fun ⟨σ, hσ, e⟩ => ⟨σ⁻¹, H.inv_mem hσ, by rw [← e, hinv σ hσ]⟩,
        fun ⟨σ, hσ, e⟩ ⟨τ, hτ, e'⟩ => ⟨τ * σ, H.mul_mem hτ hσ, by rw [hmul _ hτ _ hσ, e, e']⟩⟩ }
  have hrep : ∀ y, ∃ τ ∈ H, act τ (Quotient.mk r y).out = y := fun y => Quotient.mk_out (s := r) y
  choose τ hτH hτ using hrep
  have hC1 : ∀ y, C 1 y = 0 := fun y => by
    have e := hC 1 H.one_mem 1 H.one_mem y
    rw [mul_one, inv_one, hone] at e
    simpa using e
  refine ⟨fun y => -C (τ y) y, fun σ hσ y hy => ?_⟩
  have hzy : Quotient.mk r (act σ⁻¹ y) = Quotient.mk r y :=
    Quotient.sound ⟨σ, hσ, hinv' σ hσ y⟩
  have hoz : act (τ (act σ⁻¹ y)) (Quotient.mk r y).out = act σ⁻¹ y := by
    have e := hτ (act σ⁻¹ y)
    rwa [hzy] at e
  have hoy := hτ y
  have hyo : act (τ y)⁻¹ y = (Quotient.mk r y).out := by
    have e := hinv _ (hτH y) (Quotient.mk r y).out
    rwa [hoy] at e
  have hoS : (Quotient.mk r y).out ∈ S := hyo ▸ hS _ (H.inv_mem (hτH y)) y hy
  set o := (Quotient.mk r y).out with ho
  set s := (τ y)⁻¹ * σ * τ (act σ⁻¹ y) with hs
  have hsH : s ∈ H := H.mul_mem (H.mul_mem (H.inv_mem (hτH y)) hσ) (hτH _)
  have hso : act s o = o := by
    rw [hs, hmul _ (H.mul_mem (H.inv_mem (hτH y)) hσ) _ (hτH _),
      hmul _ (H.inv_mem (hτH y)) _ hσ, hoz, hinv' σ hσ, hyo]
  have hso' : act s⁻¹ o = o := by
    have e := hinv _ hsH o
    rwa [hso] at e
  have hpow : ∀ k : ℕ, C (s ^ k) o = (k : ℤ_[p]) * C s o := fun k => by
    induction k with
    | zero => rw [pow_zero, hC1, Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [pow_succ', hC s hsH (s ^ k) (H.pow_mem hsH k) o, hso', ih]
      push_cast
      ring
  have hs0 : C s o = 0 := by
    obtain ⟨k, hk, hkG⟩ := hfin s hsH
    have e := hpow k
    rw [hvan _ hkG o hoS] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 hk.ne')
  have e1 := hC σ hσ (τ (act σ⁻¹ y)) (hτH _) y
  have e2 : σ * τ (act σ⁻¹ y) = τ y * s := by rw [hs]; group
  have e3 := hC (τ y) (hτH y) s hsH y
  rw [hyo, hs0, add_zero, ← e2, e1] at e3
  linear_combination e3

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
