import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Polynomial

variable {n : ℕ} {R : Type} [CommRing R]

theorem of_orderPolyShift (t : Fin n → R) (η : Fin (n + 1) → R) (m : Mat n R) :
    Ot.of t (orderPolyShift t η m) = ∑ i, η i • (Ot.of t m - 1) ^ (i : ℕ) := by
  simp [orderPolyShift, map_sum, map_sub]

theorem aeval_sum (t : Fin n → R) (η : Fin (n + 1) → R) (m : Mat n R) (y : R[X]) :
    aeval (Ot.of t m) (∑ i : Fin (n + 1), C (η i) * (y - 1) ^ (i : ℕ)) =
      ∑ i, η i • (aeval (Ot.of t m) y - 1) ^ (i : ℕ) := by
  simp [map_sum, Algebra.smul_def]

theorem exists_basis {c : R[X]} (hc : c.Monic) (hn : c.natDegree = n + 1) (I : Ideal R) {f : R[X]}
    (hf : f.map (Ideal.Quotient.mk I) = 0) :
    ∃ η' : Fin (n + 1) → R, (∀ i, η' i ∈ I) ∧ c ∣ ∑ i : Fin (n + 1), C (η' i) * (X - 1) ^ (i : ℕ) - f := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨0, fun _ => I.zero_mem, by rw [Subsingleton.elim c 1]; exact one_dvd _⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (f %ₘ c).comp (X + 1) := ⟨_, rfl⟩
  have gI (i : ℕ) : g.coeff i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hg, map_comp, map_modByMonic _ hc, hf]
    simp
  have gd : g.natDegree < n + 1 := by
    refine lt_of_le_of_lt (hg ▸ natDegree_comp_le) ?_
    have : c ≠ 1 := fun e => by simp [e] at hn
    have := natDegree_modByMonic_lt f hc this
    have h1 : (X + 1 : R[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : R)
    rw [h1, mul_one]; omega
  refine ⟨fun i => g.coeff i, fun i => gI i, ?_⟩
  have e : ∑ i : Fin (n + 1), C (g.coeff i) * (X - 1) ^ (i : ℕ) = f %ₘ c := by
    have e1 : g.comp (X - 1) = f %ₘ c := by
      rw [hg, comp_assoc]; simp
    rw [← e1]
    conv_rhs => rw [as_sum_range' g (n + 1) gd, sum_comp]
    rw [Finset.sum_range fun i => (monomial i (g.coeff i)).comp (X - 1)]
    simp [monomial_comp]
  rw [e, modByMonic_eq_sub_mul_div f c]
  exact ⟨-(f /ₘ c), by ring⟩

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R}

theorem of_x_pow (h : IsFlagged S A P) (g : F.G) (d : ℕ) :
    Ot.of P.t (P.x (g ^ d)).y = Ot.of P.t (P.x g).y ^ d := by
  induction d with
  | zero => simp [h.one]
  | succ d ih => rw [pow_succ, h.mul, groupMul_y_eq_algebraMul, Ot.of_algebraMul, ih, pow_succ]

end ArtinAllFieldsProofs.YRes2
end
