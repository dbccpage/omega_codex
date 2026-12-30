import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.IdempotentTrace
set_option autoImplicit false
open scoped Matrix Classical
open ArtinGalois.Lift Polynomial ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection
variable {n : ℕ} {A : Type} [CommRing A]

def L (I : Ideal A) (Φ : A[X]) (m : ℕ) : Ideal A[X] := Ideal.map C (I ^ m) ⊔ Ideal.span {Φ}

theorem map_eq_zero_of_mem {I : Ideal A} {a : A[X]} (ha : a ∈ Ideal.map C I) :
    a.map (Ideal.Quotient.mk I) = 0 := by
  ext j
  rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_map_C_iff.mp ha) j

theorem mem_of_map_eq_zero {I : Ideal A} {a : A[X]} (ha : a.map (Ideal.Quotient.mk I) = 0) :
    a ∈ Ideal.map C I := by
  rw [Ideal.mem_map_C_iff]
  intro j
  have := congrArg (fun q => q.coeff j) ha
  simpa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this

theorem coeff_mod_mem {I : Ideal A} {Φ P : A[X]} (hΦ : Φ.Monic) {m : ℕ} (hP : P ∈ L I Φ m) (j : ℕ) :
    (P %ₘ Φ).coeff j ∈ I ^ m := by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hP
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : (b * Φ) %ₘ Φ = 0 := (modByMonic_eq_zero_iff_dvd hΦ).2 (dvd_mul_left Φ b)
  rw [add_modByMonic, h0, add_zero]
  have h1 : (a %ₘ Φ).map (Ideal.Quotient.mk (I ^ m)) = 0 := by
    rw [map_modByMonic _ hΦ, map_eq_zero_of_mem ha, zero_modByMonic]
  exact (Ideal.mem_map_C_iff.mp (mem_of_map_eq_zero h1)) j

theorem eval_mem {J : Ideal A} {Φ : A[X]} {M : Matrix (Fin n) (Fin n) A} (hΦ : aeval M Φ = 0) {m : ℕ} {P : A[X]}
    (hP : P ∈ L J Φ m) : EntriesInIdealPow J m (aeval M P) := by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hP
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [map_add, map_mul, hΦ, mul_zero, add_zero, aeval_eq_sum_range]
  intro i j
  rw [Matrix.sum_apply]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ ((Ideal.mem_map_C_iff.mp ha) k)

theorem L_pow (I : Ideal A) (Φ : A[X]) : ∀ m : ℕ, L I Φ 1 ^ m ≤ L I Φ m
  | 0 => by simp [L, Ideal.one_eq_top, Ideal.map_top]
  | m + 1 => by
    rw [pow_succ]
    refine (Ideal.mul_mono (L_pow I Φ m) le_rfl).trans ?_
    have h1 : Ideal.map C (I ^ m) * Ideal.map C (I ^ 1) ≤ Ideal.map (C : A →+* A[X]) (I ^ (m + 1)) := by
      rw [← Ideal.map_mul, ← pow_add]
    have h2 : ∀ K : Ideal A[X], K * Ideal.span {Φ} ≤ Ideal.span {Φ} := fun K => Ideal.mul_le_right
    have h3 : ∀ K : Ideal A[X], Ideal.span {Φ} * K ≤ Ideal.span {Φ} := fun K => Ideal.mul_le_left
    show (Ideal.map C (I ^ m) ⊔ Ideal.span {Φ}) * (Ideal.map C (I ^ 1) ⊔ Ideal.span {Φ}) ≤
      Ideal.map C (I ^ (m + 1)) ⊔ Ideal.span {Φ}
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le (h1.trans le_sup_left) ((h2 _).trans le_sup_right))
      (sup_le ((h3 _).trans le_sup_right) ((h3 _).trans le_sup_right))

end ArtinGaloisProofs.NewtonIdempotentProjection
