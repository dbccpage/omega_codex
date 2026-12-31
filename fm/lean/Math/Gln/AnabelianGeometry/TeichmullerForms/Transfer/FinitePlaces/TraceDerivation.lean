import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Different
open Module

variable {k A K W : Type} [CommRing k] [CommRing A] [Field K] [Field W] [Algebra k W] [Algebra K W]

theorem trace_mul_derivation {ι : Type} [Fintype ι] (D : Derivation k W W) (e : Basis ι K W) (b g : W)
    (β : ι → ι → K) (h : ∀ i j, D (algebraMap K W (e.repr (b * e i) j)) = algebraMap K W (β i j)) :
    Algebra.trace K W (g * D b) = ∑ i, ∑ j, β i j * e.repr (g * e j) i := by
  classical
  have h1 (i : ι) : g * D b * e i = ∑ j, β i j • (g * e j) +
      ∑ j, e.repr (b * e i) j • (g * D (e j)) - ∑ j, e.repr (g * D (e i)) j • (b * e j) := by
    have h2 := congrArg D (e.sum_repr (b * e i))
    simp only [← mul_smul_comm, ← Finset.mul_sum, e.sum_repr]
    simp only [map_sum, Algebra.smul_def, Derivation.leibniz, h, Finset.sum_add_distrib,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm (e _)] at h2 ⊢
    linear_combination (-g) * h2
  rw [Algebra.trace_eq_matrix_trace e, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h1, map_sub, map_add, map_sum, map_smul,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_sub_assoc, add_eq_left, sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [IsDomain A] [UniqueFactorizationMonoid A] [Algebra A K] [IsFractionRing A K] [Algebra A W]
  [IsScalarTower A K W] [FiniteDimensional K W] [Algebra.IsSeparable K W]

variable (K W) in
theorem exists_local_basis {π : A} (hπ : Prime π) : ∃ (ι : Type) (_ : Fintype ι) (e : Basis ι K W) (s : A),
    ¬ π ∣ s ∧ (∀ i, IsIntegral A (e i)) ∧
      ∀ b : W, IsIntegral A b → ∀ i, ∃ a, algebraMap A K s * e.repr b i = algebraMap A K a := by
  classical
  obtain ⟨ι, e₀, he₀⟩ := FiniteDimensional.exists_is_basis_integral A K W
  let e₁ := e₀.traceDual
  have hdet (e : ι → W) (he : ∀ i, IsIntegral A (e i)) : ∃ a, algebraMap A K a = e₁.det e := by
    rw [← IsIntegrallyClosed.isIntegral_iff, Basis.det_apply]
    refine IsIntegral.det fun i j => ?_
    rw [Basis.toMatrix_apply, Basis.traceDual_repr_apply]
    exact Algebra.isIntegral_trace ((he j).mul (he₀ i))
  have hfac (e : ι → W) (he : ∀ i, IsIntegral A (e i)) (h0 : e₁.det e ≠ 0) :
      ∃ (n : ℕ) (s : A), ¬ π ∣ s ∧ algebraMap A K (π ^ n * s) = e₁.det e := by
    obtain ⟨a, ha⟩ := hdet e he
    obtain ⟨n, s, hs, rfl⟩ := WfDvdMonoid.max_power_factor (a₀ := a)
      (by rintro rfl; exact h0 (by simp [← ha])) hπ.irreducible
    exact ⟨n, s, hs, ha⟩
  have hex : ∃ (n : ℕ) (e : ι → W) (s : A), (∀ i, IsIntegral A (e i)) ∧ ¬ π ∣ s ∧
      algebraMap A K (π ^ n * s) = e₁.det e := by
    obtain ⟨n, s, h⟩ := hfac e₀ he₀ (e₁.isUnit_det e₀).ne_zero
    exact ⟨n, e₀, s, he₀, h⟩
  obtain ⟨e, s, he, hs, hes⟩ := Nat.find_spec hex
  have hπ0 : algebraMap A K π ≠ 0 := by simpa using hπ.ne_zero
  have hs0 : algebraMap A K s ≠ 0 := by simpa using fun h : s = 0 => hs (h ▸ dvd_zero _)
  have h0 : e₁.det e ≠ 0 := by rw [← hes, map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hπ0) hs0
  obtain ⟨hli, hsp⟩ := e₁.is_basis_iff_det.2 h0.isUnit
  refine ⟨ι, inferInstance, .mk hli hsp.ge, s, hs, by simpa using he, fun b hb i => ?_⟩
  have hc : e₁.det e * (Basis.mk hli hsp.ge).repr b i = e₁.det (Function.update e i b) :=
    LinearMap.congr_fun (e₁.det_smul_mk_coord_eq_det_update hli hsp.ge i) b
  by_cases hb0 : (Basis.mk hli hsp.ge).repr b i = 0
  · exact ⟨0, by rw [hb0]; simp⟩
  have hu : ∀ j, IsIntegral A (Function.update e i b j) := fun j => by
    rw [Function.update_apply]; split_ifs; exacts [hb, he j]
  obtain ⟨n, s', h'⟩ := hfac _ hu (hc ▸ mul_ne_zero h0 hb0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex ⟨_, s', hu, h'⟩)
  refine ⟨π ^ m * s', mul_left_cancel₀ (pow_ne_zero (Nat.find hex) hπ0) ?_⟩
  rw [← hes, ← h'.2] at hc
  simp only [map_mul, map_pow] at hc ⊢
  linear_combination hc

theorem exists_eq_trace_mul_derivation (D : Derivation k W W)
    (hD : ∀ a, ∃ a', D (algebraMap A W a) = algebraMap A W a') {b g : W} (hb : IsIntegral A b)
    (hg : IsIntegral A g) : ∃ a, algebraMap A K a = Algebra.trace K W (g * D b) := by
  choose D' hD' using hD
  apply IsFractionRing.isInteger_of_isUnit_den
  by_contra hu
  obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu (nonZeroDivisors.coe_ne_zero _)
  obtain ⟨ι, _, e, s, hs, he, h⟩ := exists_local_basis K W hπ.prime
  have hs0 : algebraMap A K s ≠ 0 := by simpa using fun h : s = 0 => hs (h ▸ dvd_zero _)
  choose B hB using fun i => h _ (hb.mul (he i))
  choose G hG using fun i => h _ (hg.mul (he i))
  have h1 := trace_mul_derivation D e b g
    (fun i j => algebraMap A K (s * D' (B i j) - B i j * D' s) / algebraMap A K s ^ 2) fun i j => by
      rw [eq_div_of_mul_eq hs0 ((mul_comm _ _).trans (hB i j))]
      simp only [map_div₀, map_pow, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
        Derivation.leibniz_div, hD', smul_eq_mul]
      ring
  generalize Algebra.trace K W (g * D b) = u at h1 hπd
  obtain ⟨a, ha⟩ : ∃ a, algebraMap A K s ^ 3 * u = algebraMap A K a := by
    refine ⟨∑ i, ∑ j, (s * D' (B i j) - B i j * D' s) * G j i, ?_⟩
    simp only [h1, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul (algebraMap A K), ← hG]
    field_simp
  have h2 : s ^ 3 * IsFractionRing.num A u = a * IsFractionRing.den A u := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, ← ha, map_pow, mul_assoc, IsFractionRing.num_mul_den_eq_num_iff_eq.2 rfl]
  rcases hπ.prime.dvd_or_dvd (h2 ▸ hπd.mul_left a) with h3 | h3
  · exact hs (hπ.prime.dvd_of_dvd_pow h3)
  · exact hπ.not_isUnit (IsFractionRing.num_den_reduced A u h3 hπd)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Different
