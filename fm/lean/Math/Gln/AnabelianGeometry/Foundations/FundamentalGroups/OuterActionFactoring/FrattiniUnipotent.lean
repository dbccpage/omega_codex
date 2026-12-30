import Mathlib

namespace PadicSections
namespace G

theorem character_iterate_prime_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    (a : G →* G) (J : Set G)
    (hcont : ∀ χ : G →* Multiplicative (ZMod l), IsOpen (χ.ker : Set G) →
      IsOpen ((χ.comp a).ker : Set G))
    (hJ : ∀ χ : G →* Multiplicative (ZMod l), IsOpen (χ.ker : Set G) → ∀ j ∈ J, χ (a j) = χ j)
    (hJ0 : ∀ χ : G →* Multiplicative (ZMod l), IsOpen (χ.ker : Set G) → (∀ j ∈ J, χ j = 1) →
      ∀ g, χ (a g) = χ g)
    (χ : G →* Multiplicative (ZMod l)) (hχ : IsOpen (χ.ker : Set G)) (g : G) :
    χ ((⇑a)^[l] g) = χ g := by
  let ψ : G →* Multiplicative (ZMod l) := χ.comp a / χ
  have hψ : ∀ x, ψ x = χ (a x) / χ x := fun x => rfl
  have hψo : IsOpen (ψ.ker : Set G) := by
    refine Subgroup.isOpen_mono (H₁ := (χ.comp a).ker ⊓ χ.ker) (fun x hx => ?_)
      (by rw [Subgroup.coe_inf]; exact (hcont χ hχ).inter hχ)
    rw [MonoidHom.mem_ker, hψ]
    have h1 : χ (a x) = 1 := (Subgroup.mem_inf.mp hx).1
    have h2 : χ x = 1 := (Subgroup.mem_inf.mp hx).2
    rw [h1, h2, div_one]
  have hψJ : ∀ j ∈ J, ψ j = 1 := fun j hj => by rw [hψ, hJ χ hχ j hj, div_self']
  have hψa : ∀ x, ψ (a x) = ψ x := hJ0 ψ hψo hψJ
  have hstep : ∀ x, χ (a x) = χ x * ψ x := fun x => by rw [hψ, mul_div_cancel]
  have hit : ∀ n : ℕ, ∀ x, χ ((⇑a)^[n] x) = χ x * ψ x ^ n ∧ ψ ((⇑a)^[n] x) = ψ x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := ih (a x)
      refine ⟨?_, ?_⟩
      · rw [h1, hstep, hψa, pow_succ, mul_assoc]; congr 1; exact mul_comm _ _
      · rw [h2, hψa]
  rw [(hit l g).1]
  have : ψ g ^ l = 1 := by
    change Multiplicative.ofAdd (l • Multiplicative.toAdd (ψ g)) = Multiplicative.ofAdd 0
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [this, mul_one]

end G
end PadicSections
