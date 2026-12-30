import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace L
def c2 (η : WeightLattice n) : Multiplicative (WeightLattice n) →* ℚ := ⟨⟨fun s => 2 ^ (η ⬝ᵥ s.toAdd), by simp⟩, by simp [zpow_add₀]⟩
def eq2 (s : WeightLattice n) : WeightLaurentPolynomials n →+* ℚ := (AddMonoidAlgebra.lift ℤ ℚ (WeightLattice n) (c2 s)).toRingHom
theorem evalTwoPow_monomial (s η : WeightLattice n) : eq2 s (tm η) = 2 ^ (s ⬝ᵥ η) := by simp [eq2, tm, c2]
theorem eq2_inj {f : WeightLaurentPolynomials n} (h : ∀ s, eq2 s f = 0) : f = 0 := by
  have i : Function.Injective (c2 (n := n)) := fun a c e => funext fun i => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num) (by simpa [c2] using DFunLike.congr_fun e (.ofAdd (Pi.single i 1)))
  have := linearIndependent_iff'.1 ((linearIndependent_monoidHom _ ℚ).comp _ i) f.coeff.support (fun η => f.coeff η) (funext fun s => by
    have := h s.toAdd; rw [eq_sum_coeff_smul_monomial₂ f, map_sum] at this; simpa [evalTwoPow_monomial, c2, dotProduct_comm] using this)
  ext η; exact by_contra fun q => q (by exact_mod_cast this η (Finsupp.mem_support_iff.2 q))
theorem lattice_maximum_principle {C : WeightLattice n → WeightLaurentPolynomials n} (fi : (Set.range C).Finite) (h : ∀ a, (∑ i, (tm (e1 i) + tm (-e1 i))) * C a = ∑ i, (tm (e1 i) * C (a + e1 i) + tm (-e1 i) * C (a - e1 i))) (a c) : C a = C c :=
  sub_eq_zero.1 (eq2_inj fun s => by
    obtain ⟨_, ⟨z, rfl⟩, m⟩ := Set.exists_max_image _ (eq2 s) fi ⟨_, a, rfl⟩
    have := xn_ind (p := fun a => eq2 s (C (z + a)) = eq2 s (C z)) (by simp) fun a i q => by
      have e := congrArg (eq2 s) (h (z + a))
      have p : ∀ η a, 0 ≤ eq2 s (tm η) * (eq2 s (C z) - eq2 s (C a)) := fun η a => mul_nonneg (by rw [evalTwoPow_monomial]; positivity) (sub_nonneg.2 (m _ ⟨a, rfl⟩))
      have p' : ∀ {η a}, eq2 s (tm η) * (eq2 s (C z) - eq2 s (C a)) = 0 → eq2 s (C a) = eq2 s (C z) := fun x => (sub_eq_zero.1 ((mul_eq_zero.1 x).resolve_left (by rw [evalTwoPow_monomial]; positivity))).symm
      simp only [map_mul, map_sum, map_add, q, Finset.sum_mul] at e
      have := (add_eq_zero_iff_of_nonneg (p _ _) (p _ _)).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => add_nonneg (p (e1 i) (z + a + e1 i)) (p (-e1 i) (z + a - e1 i))).1 (by
        rw [← sub_eq_zero.2 e, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring) i (Finset.mem_univ i))
      exact ⟨add_assoc z a _ ▸ p' this.1, add_sub_assoc z a _ ▸ p' this.2⟩
    rw [map_sub, ← add_sub_cancel z a, this, ← add_sub_cancel z c, this, sub_self])
end L
end UnramifiedPlaces.BasedRingRigidity
