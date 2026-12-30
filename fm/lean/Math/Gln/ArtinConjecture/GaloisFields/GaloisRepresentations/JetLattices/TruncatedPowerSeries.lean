import Mathlib
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.BoundedAbstractLattice

variable {σ K O A : Type} [Fintype σ] [Field K] [CommRing O] [CommRing A] [Algebra O A]
  (Φ : MvPowerSeries σ K →+* A)

theorem cut_zero (k : ℕ) (hX : ∀ i, Φ (MvPowerSeries.X i) ^ k = 0) (s : Finset σ) :
    ∀ g : MvPowerSeries σ K, (∀ m : σ →₀ ℕ, (∀ i ∈ s, m i < k) → MvPowerSeries.coeff m g = 0) → Φ g = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = 0 := MvPowerSeries.ext fun m => by simpa using hg m (by simp)
    rw [this, map_zero]
  | insert i s hi ih =>
    intro g hg
    let g' : MvPowerSeries σ K := fun m => if m i < k then MvPowerSeries.coeff m g else 0
    have hg' : ∀ m, MvPowerSeries.coeff m g' = if m i < k then MvPowerSeries.coeff m g else 0 := fun m => rfl
    have hdvd : MvPowerSeries.X i ^ k ∣ g - g' := MvPowerSeries.X_pow_dvd_iff.2 fun m hm => by
      rw [map_sub, hg', if_pos hm, sub_self]
    obtain ⟨h, hh⟩ := hdvd
    have h1 : Φ (g - g') = 0 := by rw [hh, map_mul, map_pow, hX, zero_mul]
    have h2 : Φ g' = 0 := ih g' fun m hm => by
      rw [hg']
      split_ifs with h3
      · exact hg m fun j hj => by
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h3
          · exact hm j hj
      · rfl
    have : g = (g - g') + g' := by ring
    rw [this, map_add, h1, h2, add_zero]

theorem monomial_mem (B0 : Subalgebra O A) (hXB : ∀ i, Φ (MvPowerSeries.X i) ∈ B0) (a : K)
    (ha : Φ (MvPowerSeries.C a) ∈ B0) (m : σ →₀ ℕ) : Φ (MvPowerSeries.monomial m a) ∈ B0 := by
  classical
  induction m using Finsupp.induction with
  | zero => rwa [MvPowerSeries.monomial_zero_eq_C_apply]
  | single_add i n m _ _ ih =>
    have : MvPowerSeries.monomial (Finsupp.single i n + m) a =
        MvPowerSeries.X i ^ n * MvPowerSeries.monomial m a := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [this, map_mul, map_pow]
    exact B0.mul_mem (B0.pow_mem (hXB i) n) ih

theorem box_mem (k : ℕ) (hX : ∀ i, Φ (MvPowerSeries.X i) ^ k = 0) (B0 : Subalgebra O A)
    (hXB : ∀ i, Φ (MvPowerSeries.X i) ∈ B0) (f : MvPowerSeries σ K)
    (hC : ∀ m, Φ (MvPowerSeries.C (MvPowerSeries.coeff m f)) ∈ B0) : Φ f ∈ B0 := by
  classical
  let box : Finset (σ →₀ ℕ) := (Fintype.piFinset fun _ : σ => Finset.range k).image Finsupp.equivFunOnFinite.symm
  have hbox : ∀ m : σ →₀ ℕ, m ∈ box ↔ ∀ i, m i < k := fun m => by
    constructor
    · intro hm i
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
      simpa using (Fintype.mem_piFinset.1 hv) i
    · intro hm
      exact Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (hm i), by simp⟩
  let P : MvPowerSeries σ K := ∑ m ∈ box, MvPowerSeries.monomial m (MvPowerSeries.coeff m f)
  have hP : Φ (f - P) = 0 := cut_zero Φ k hX Finset.univ _ fun m hm => by
    have hm' : m ∈ box := (hbox m).2 fun i => hm i (Finset.mem_univ _)
    simp only [P, map_sub, map_sum, MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq box m, if_pos hm', sub_self]
  have : f = (f - P) + P := by ring
  rw [this, map_add, hP, zero_add]
  simp only [P, map_sum]
  exact B0.sum_mem fun m _ => monomial_mem Φ B0 hXB _ (hC m) m

end ArtinGaloisProofs.BoundedAbstractLattice
