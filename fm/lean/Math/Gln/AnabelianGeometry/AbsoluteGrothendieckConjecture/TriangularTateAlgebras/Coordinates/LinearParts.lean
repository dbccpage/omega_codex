import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.SubstitutionLeftInverse

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {R : Type} [CommRing R] {g : ℕ}

theorem co_cc_subst {σ τ : Type} [Fintype σ] {a : σ → MvPowerSeries τ R}
    (h0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero h0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, map_add, subst_C, constantCoeff_C,
    constantCoeff_subst_eq_zero hs h0 (by simp), add_zero]

def co_lin (Z : Fin g → MvPowerSeries (Fin g) R) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j => coeff (Finsupp.single j 1) (Z i)

def linearFamilyOfMatrix (N : Matrix (Fin g) (Fin g) R) : Fin g → MvPowerSeries (Fin g) R :=
  fun k => ∑ j : Fin g, C (N k j) * X j

theorem constantCoeff_linearFamilyOfMatrix (N : Matrix (Fin g) (Fin g) R) (k : Fin g) :
    constantCoeff (linearFamilyOfMatrix N k) = 0 := by
  simp [linearFamilyOfMatrix]

theorem co_deg_one {d : Fin g →₀ ℕ} (h : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by rintro rfl; simp at h
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have e := Finsupp.single_add_erase j d
  have h' := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at h'
  have hj' : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have h1 : d j = 1 := by omega
  have h0 : (d.erase j).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h0
  exact ⟨j, by rw [← e, h0, add_zero, h1]⟩

theorem co_split {A : MvPowerSeries (Fin g) R} (h0 : constantCoeff A = 0) :
    ((2 : ℕ) : ℕ∞) ≤ (A - ∑ k : Fin g, C (coeff (Finsupp.single k 1) A) * X k).order := by
  classical
  refine le_order (fun J hJ => ?_)
  have hJ' : J.degree < 2 := by exact_mod_cast hJ
  rw [map_sub, map_sum]
  simp_rw [coeff_C_mul, coeff_X]
  rcases (by omega : J.degree = 0 ∨ J.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    have hn : ∀ k : Fin g, ¬ ((0 : Fin g →₀ ℕ) = Finsupp.single k 1) := fun k hk => by
      have := congrArg Finsupp.degree hk
      simp at this
    simp [hn, h0]
  · obtain ⟨j, rfl⟩ := co_deg_one h
    simp [Finsupp.single_left_inj one_ne_zero]

theorem linearPart_linearFamilyOfMatrix (N : Matrix (Fin g) (Fin g) R) : co_lin (linearFamilyOfMatrix N) = N := by
  classical
  ext k j
  simp [co_lin, linearFamilyOfMatrix, map_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

theorem co_subst_Lsum {Z' : Fin g → MvPowerSeries (Fin g) R} (hs : HasSubst Z')
    (c : Fin g → R) : subst Z' (∑ k : Fin g, C (c k) * X k) = ∑ k : Fin g, C (c k) * Z' k := by
  rw [← coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_substAlgHom, subst_mul hs, subst_C, subst_X hs]

theorem co_lin_comp {Z' A : Fin g → MvPowerSeries (Fin g) R} (h' : ∀ i, constantCoeff (Z' i) = 0)
    (hA : ∀ i, constantCoeff (A i) = 0) :
    co_lin (fun i => subst Z' (A i)) = co_lin A * co_lin Z' := by
  have hs : HasSubst Z' := hasSubst_of_constantCoeff_zero h'
  ext i j
  have eS : subst Z' (A i) = subst Z' (A i - ∑ k : Fin g, C (coeff (Finsupp.single k 1) (A i)) * X k)
      + ∑ k : Fin g, C (coeff (Finsupp.single k 1) (A i)) * Z' k := by
    rw [← co_subst_Lsum hs, ← subst_add hs, sub_add_cancel]
  have hR := le_order_subst_of_le_order h' (co_split (hA i))
  have hd : (((Finsupp.single j 1 : Fin g →₀ ℕ).degree : ℕ) : ℕ∞) < ((2 : ℕ) : ℕ∞) := by
    rw [Finsupp.degree_single]; exact_mod_cast (by norm_num : 1 < 2)
  simp only [co_lin, Matrix.of_apply, Matrix.mul_apply]
  rw [eS, map_add, coeff_of_lt_order (lt_of_lt_of_le hd hR), zero_add, map_sum]
  simp_rw [coeff_C_mul]

theorem co_left {Z : Fin g → MvPowerSeries (Fin g) R} (h0 : ∀ i, constantCoeff (Z i) = 0)
    (hu : IsUnit (co_lin Z).det) : ∃ W : Fin g → MvPowerSeries (Fin g) R,
      (∀ i, constantCoeff (W i) = 0) ∧ ∀ i, subst Z (W i) = X i := by
  classical
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  have hL0 := constantCoeff_linearFamilyOfMatrix (co_lin Z)⁻¹
  have hLs : HasSubst (linearFamilyOfMatrix (co_lin Z)⁻¹) := hasSubst_of_constantCoeff_zero hL0
  have h0' : ∀ k, constantCoeff (subst Z (linearFamilyOfMatrix (co_lin Z)⁻¹ k)) = 0 := fun k => by
    rw [co_cc_subst h0, hL0]
  have hlin : co_lin (fun k => subst Z (linearFamilyOfMatrix (co_lin Z)⁻¹ k)) = 1 := by
    rw [co_lin_comp h0 hL0, linearPart_linearFamilyOfMatrix]
    exact Matrix.nonsing_inv_mul _ hu
  have h2 : ∀ k, ((2 : ℕ) : ℕ∞) ≤ (subst Z (linearFamilyOfMatrix (co_lin Z)⁻¹ k) - X k).order := by
    intro k
    have hk := co_split (h0' k)
    have hc : ∀ j, coeff (Finsupp.single j 1) (subst Z (linearFamilyOfMatrix (co_lin Z)⁻¹ k)) =
        (1 : Matrix (Fin g) (Fin g) R) k j := fun j => by rw [← hlin]; rfl
    simp only [hc, Matrix.one_apply] at hk
    simpa using hk
  obtain ⟨W', hW0, hW⟩ := exists_subst_eq_X h0' h2
  refine ⟨fun i => subst (linearFamilyOfMatrix (co_lin Z)⁻¹) (W' i), fun i => by rw [co_cc_subst hL0, hW0],
    fun i => ?_⟩
  rw [subst_comp_subst_apply hLs hs]
  exact hW i

end

end AbsoluteGrothendieck.UltrametricPolydiscs
