import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.TameCharacter
set_option autoImplicit false
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.TameCharacterExistence₂
open ArtinSoluble ArtinSoluble.FrobeniusInertiaGalois₂

variable {P : Ideal AlgebraicIntegers₃} {l : ℕ}

lemma zpow_pow_swap (x : Qb) (j : ℤ) (m : ℕ) : (x ^ j) ^ m = (x ^ m) ^ j := by
  rw [← zpow_natCast, ← zpow_natCast x m, ← zpow_mul, ← zpow_mul, mul_comm]

theorem exists_tau (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {p : ℕ} (hp : p.Prime) (hpl : p ≠ l)
    (H : Subgroup G) (hH : H ≤ Ine P) (hcl : IsClosed (H : Set G)) :
    ∃ τ ∈ H, ∀ (a : ℕ) (u : Qb), u ^ p ^ a = l → ∀ g ∈ H, ∃ j : ℤ, g u / u = (τ u / u) ^ j := by
  have cop : ∀ a : ℕ, (p ^ a).Coprime l := fun a => ((Nat.coprime_primes hp hl).2 hpl).pow_left a
  obtain ⟨τ, hτ, hall⟩ := hcl.isCompact.inter_iInter_nonempty
    (fun i : {x : ℕ × Qb // x.2 ^ p ^ x.1 = l} =>
      {τ : G | ∀ g ∈ H, ∃ j : ℤ, g i.1.2 / i.1.2 = (τ i.1.2 / i.1.2) ^ j})
    (fun i => closed_of i.1.2 (fun x => ∀ g ∈ H, ∃ j : ℤ, g i.1.2 / i.1.2 = (x / i.1.2) ^ j))
    (fun S => by
      set A := S.sup (fun i => i.1.1)
      obtain ⟨U, hU⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) (pow_pos hp.pos A)
      obtain ⟨τ, hτ, hgen⟩ := level_gen hP hl h (cop A) hU H hH
      refine ⟨τ, hτ, Set.mem_iInter₂.2 fun i hi => ?_⟩
      intro g hg
      obtain ⟨j, hj⟩ := hgen g hg
      have ha : i.1.1 ≤ A := Finset.le_sup (f := fun i => i.1.1) hi
      set u0 := U ^ p ^ (A - i.1.1)
      have hu0 : u0 ^ p ^ i.1.1 = l := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel ha, hU]
      have key : ∀ k ∈ Ine P, k u0 / u0 = (k U / U) ^ p ^ (A - i.1.1) := fun k _ => by
        rw [div_pow, ← map_pow]
      refine ⟨j, ?_⟩
      rw [chi_root hP hl h (cop _) i.2 hu0 (hH hg), chi_root hP hl h (cop _) i.2 hu0 (hH hτ),
        key _ (hH hg), key _ (hH hτ), hj, zpow_pow_swap])
  exact ⟨τ, hτ, fun a u hu g hg => Set.mem_iInter.1 hall ⟨(a, u), hu⟩ g hg⟩

end ArtinGaloisProofs.TameCharacterExistence₂
