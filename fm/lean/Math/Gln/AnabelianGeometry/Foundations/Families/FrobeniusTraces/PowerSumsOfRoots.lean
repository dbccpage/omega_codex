import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G
namespace HR

open MulAction

theorem apply_zpow_perm_of_invariant {Z M : Type} (σ : Equiv.Perm Z) (f : Z → M) (hf : ∀ x, f (σ x) = f x) :
    ∀ (k : ℤ) (x : Z), f ((σ ^ k) x) = f x := by
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ k ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; exact hf x
  | pred k ih =>
    intro x
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have := hf (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x by simp] at this
    exact this.symm

theorem apply_eq_of_mem_orbit_zpowers {Z M : Type} (σ : Equiv.Perm Z) (f : Z → M) (hf : ∀ x, f (σ x) = f x) (x y : Z)
    (h : y ∈ orbit (Subgroup.zpowers σ) x) : f y = f x := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  exact apply_zpow_perm_of_invariant σ f hf k x

open Classical in
theorem sum_orbits_eq_sum_inv_card_orbit_smul {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : Z → M) (hf : ∀ x, f (σ x) = f x) :
    ∑ q : orbitRel.Quotient (Subgroup.zpowers σ) Z, f q.out =
      ∑ x, ((Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ)⁻¹) • f x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => (Quotient.mk _ x : orbitRel.Quotient (Subgroup.zpowers σ) Z))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  set x0 := q.out with hx0
  have hmem : ∀ x, (Quotient.mk _ x : orbitRel.Quotient (Subgroup.zpowers σ) Z) = q ↔
      x ∈ orbit (Subgroup.zpowers σ) x0 := by
    intro x
    rw [← Quotient.out_eq q, Quotient.eq, orbitRel_apply]
  have horb : ∀ x, x ∈ orbit (Subgroup.zpowers σ) x0 → orbit (Subgroup.zpowers σ) x = orbit (Subgroup.zpowers σ) x0 :=
    fun x hx => orbit_eq_iff.2 hx
  have key : ∀ x ∈ Finset.univ.filter (fun x => (Quotient.mk _ x : orbitRel.Quotient (Subgroup.zpowers σ) Z) = q),
      ((Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ)⁻¹) • f x =
        ((Fintype.card (orbit (Subgroup.zpowers σ) x0) : ℚ)⁻¹) • f x0 := by
    intro x hx
    rw [Finset.mem_filter, hmem] at hx
    have h1 := horb x hx.2
    rw [apply_eq_of_mem_orbit_zpowers σ f hf x0 x hx.2]
    congr 3
    exact Fintype.card_congr (CompatibilityTheory.Equiv.setCongr h1)
  rw [Finset.sum_congr rfl key, Finset.sum_const]
  have hc : (Finset.univ.filter (fun x => (Quotient.mk _ x : orbitRel.Quotient (Subgroup.zpowers σ) Z) = q)).card =
      Fintype.card (orbit (Subgroup.zpowers σ) x0) := by
    rw [← Set.toFinset_card]
    congr 1
    ext x
    simp [hmem]
  rw [hc, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀, one_smul]
  haveI : Nonempty (orbit (Subgroup.zpowers σ) x0) := ⟨⟨x0, mem_orbit_self x0⟩⟩
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem card_orbit_zpowers_eq_minimalPeriod {Z : Type} (σ : Equiv.Perm Z) (x : Z) [Fintype (orbit (Subgroup.zpowers σ) x)] :
    Fintype.card (orbit (Subgroup.zpowers σ) x) = Function.minimalPeriod σ x := by
  rw [← MulAction.minimalPeriod_eq_card]
  rfl

theorem sum_pow_nthRoots_eq (d j : ℕ) (hd : 0 < d) (γ : AlgebraicClosure ℚ) :
    ((Polynomial.nthRoots d γ).map (· ^ j)).sum =
      if d ∣ j then (d : AlgebraicClosure ℚ) * γ ^ (j / d) else 0 := by
  haveI : NeZero (d : ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) d
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq γ hd
  rw [hζ.nthRoots_eq hα, Multiset.map_map]
  have h1 : ((Multiset.range d).map ((fun x => x ^ j) ∘ fun k => ζ ^ k * α)).sum =
      α ^ j * ∑ k ∈ Finset.range d, (ζ ^ j) ^ k := by
    rw [Finset.mul_sum, Finset.sum_eq_multiset_sum, Finset.range_val]
    congr 1
    apply Multiset.map_congr rfl
    intro k _
    simp only [Function.comp]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k j, mul_comm]
  rw [h1]
  split_ifs with hdj
  · have : ζ ^ j = 1 := (hζ.pow_eq_one_iff_dvd j).2 hdj
    rw [this]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    obtain ⟨c, rfl⟩ := hdj
    rw [Nat.mul_div_cancel_left c hd, pow_mul, hα, mul_comm]
  · have hne : ζ ^ j ≠ 1 := fun h => hdj ((hζ.pow_eq_one_iff_dvd j).1 h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm j d, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div,
      mul_zero]

end HR
end G
end PadicSections
