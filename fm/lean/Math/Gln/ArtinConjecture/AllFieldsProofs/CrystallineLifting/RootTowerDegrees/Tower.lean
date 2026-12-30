import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CompatibleRootTower
open Polynomial IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem not_pow_p {N : ℕ} (hN : 1 < N) (b : ℚ_[p]) : b ^ N ≠ (p : ℚ_[p]) := by
  intro h
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : ((N : ℤ) * b.valuation) = 1 := by
    have h1 := congrArg Padic.valuation h
    rwa [Padic.valuation_pow, Padic.valuation_p] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hv with h1 | h1 <;> omega

theorem finrank_root {N : ℕ} (hN : N.Prime) (h2 : N ≠ 2) (π : ℕ → PadicAlgCl p) (h0 : π 0 = p)
    (hπ : ∀ j, π (j + 1) ^ N = π j) (j : ℕ) : Module.finrank ℚ_[p] ℚ_[p]⟮π j⟯ = N ^ j := by
  have hj : π j ^ N ^ j = (p : PadicAlgCl p) := by
    induction j with
    | zero => simp [h0]
    | succ j ih => rw [pow_succ', pow_mul, hπ, ih]
  have hirr : Irreducible (X ^ N ^ j - C (p : ℚ_[p])) :=
    X_pow_sub_C_irreducible_of_prime_pow hN h2 j (not_pow_p hN.one_lt)
  have hm : (X ^ N ^ j - C (p : ℚ_[p])).Monic := monic_X_pow_sub_C _ (pow_ne_zero _ hN.ne_zero)
  have he := minpoly.eq_of_irreducible_of_monic hirr (x := π j) (by simp [hj]) hm
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← he, natDegree_X_pow_sub_C]

theorem conj_or_deg {N : ℕ} (hN : 0 < N) (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (y : PadicAlgCl p) (hy : y ^ N ∈ L) :
    (∀ ζ : PadicAlgCl p, ζ ^ N = 1 → ∃ σ ∈ L.fixingSubgroup, σ y = ζ * y) ∨ (minpoly L y).natDegree < N := by
  by_cases hd : (minpoly L y).natDegree < N
  · exact Or.inr hd
  refine Or.inl fun ζ hζ => ?_
  let c : L := ⟨y ^ N, hy⟩
  have hm : (X ^ N - C c).Monic := monic_X_pow_sub_C _ hN.ne'
  have hev : ∀ z : PadicAlgCl p, z ^ N = y ^ N → aeval z (X ^ N - C c) = 0 := by
    intro z hz
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 hz
  have he : X ^ N - C c = minpoly L y := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    hm (minpoly.dvd L y (hev y rfl)) (by rw [natDegree_X_pow_sub_C]; omega)
  have hc : IsConjRoot L (ζ * y) y :=
    (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral y)).2 (by rw [← he]; exact hev _ (by rw [mul_pow, hζ, one_mul])) |>.symm
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 hc
  refine ⟨σ.restrictScalars ℚ_[p], ?_, by simpa using hσ⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact σ.commutes ⟨x, hx⟩

theorem exists_level {N : ℕ} (hN : N.Prime) (h2 : N ≠ 2) (π : ℕ → PadicAlgCl p) (h0 : π 0 = p) (hπ : ∀ j, π (j + 1) ^ N = π j)
    (E K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K] :
    ∃ j, 1 ≤ j ∧ ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → ∃ σ ∈ (E ⊔ (K ⊔ ℚ_[p]⟮π j⟯)).fixingSubgroup, σ (π (j + 1)) = ζ * π (j + 1) := by
  by_contra hno
  push Not at hno
  let L : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p) := fun j => E ⊔ (K ⊔ ℚ_[p]⟮π j⟯)
  have hfd : ∀ j, FiniteDimensional ℚ_[p] (L j) := fun j => by
    have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral (π j))
    dsimp only [L]; infer_instance
  have hmem : ∀ j, π j ∈ L j := fun j =>
    (le_sup_right.trans le_sup_right : ℚ_[p]⟮π j⟯ ≤ L j) (mem_adjoin_simple_self _ _)
  have hlow : ∀ j, N ^ j ≤ Module.finrank ℚ_[p] (L j) := fun j => by
    have := hfd j
    rw [← finrank_root hN h2 π h0 hπ j]
    exact IntermediateField.finrank_le_of_le_right (le_sup_right.trans le_sup_right)
  have hup : ∀ j, 1 ≤ j → Module.finrank ℚ_[p] (L (j + 1)) ≤ Module.finrank ℚ_[p] (L j) * (N - 1) := fun j hj => by
    have := hfd j
    have hint : IsIntegral (L j) (π (j + 1)) := Algebra.IsIntegral.isIntegral _
    have := IntermediateField.adjoin.finiteDimensional hint
    have hd : (minpoly (L j) (π (j + 1))).natDegree < N := by
      rcases conj_or_deg hN.pos (L j) (π (j + 1)) (by rw [hπ]; exact hmem j) with h | h
      · obtain ⟨ζ, hζ, h'⟩ := hno j hj
        obtain ⟨σ, hσ, hs⟩ := h ζ hζ
        exact absurd hs (h' σ hσ)
      · exact h
    let M := IntermediateField.adjoin (L j) {π (j + 1)}
    have : FiniteDimensional ℚ_[p] (M.restrictScalars ℚ_[p]) := FiniteDimensional.trans ℚ_[p] (L j) M
    have hjM : L j ≤ M.restrictScalars ℚ_[p] := fun x hx => M.algebraMap_mem ⟨x, hx⟩
    have hle : L (j + 1) ≤ M.restrictScalars ℚ_[p] := by
      refine sup_le (le_sup_left.trans hjM) (sup_le ((le_sup_left.trans le_sup_right).trans hjM) ?_)
      exact adjoin_simple_le_iff.2 (mem_adjoin_simple_self (L j) _)
    calc Module.finrank ℚ_[p] (L (j + 1)) ≤ Module.finrank ℚ_[p] (M.restrictScalars ℚ_[p]) :=
          IntermediateField.finrank_le_of_le_right hle
      _ = Module.finrank ℚ_[p] (L j) * Module.finrank (L j) M := (Module.finrank_mul_finrank ℚ_[p] (L j) M).symm
      _ ≤ _ := by rw [IntermediateField.adjoin.finrank hint]; exact Nat.mul_le_mul_left _ (by omega)
  have hit : ∀ i, Module.finrank ℚ_[p] (L (i + 1)) ≤ Module.finrank ℚ_[p] (L 1) * (N - 1) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc _ ≤ Module.finrank ℚ_[p] (L (i + 1)) * (N - 1) := hup (i + 1) (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]
  have h1 : (1 : ℝ) < (N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    have h3 := hN.two_le
    rw [one_lt_div (by exact_mod_cast (show 0 < N - 1 by omega))]
    exact_mod_cast (show N - 1 < N by omega)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (Module.finrank ℚ_[p] (L 1) : ℝ) h1
  rw [div_pow, lt_div_iff₀ (pow_pos (by have := hN.two_le; exact_mod_cast (show 0 < N - 1 by omega)) _)] at hi
  have h4 : Module.finrank ℚ_[p] (L 1) * (N - 1) ^ i < N ^ i := by exact_mod_cast hi
  exact absurd (((Nat.pow_le_pow_right hN.pos (Nat.le_succ i)).trans (hlow (i + 1))).trans (hit i)) h4.not_ge

end ArtinAllFieldsProofs.CompatibleRootTower
