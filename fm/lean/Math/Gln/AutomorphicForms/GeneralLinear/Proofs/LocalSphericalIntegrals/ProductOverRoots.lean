import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open Complex Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRootProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SpinorDefinitions

theorem prod_roots_eq_prod_lt_mul_prod_diag {n : ℕ} (d : Bool) (F : Fin n × Fin n → ℂ) :
    ∏ α : RadicalRoot d n, F α.1 = (∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p) *
      (if d = true then ∏ i, F (i, i) else 1) := by
  rw [← Finset.prod_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∨ (p.1 = p.2 ∧ d = true)) (by simp) F]
  rw [Finset.filter_or, Finset.prod_union]
  · congr 1
    split_ifs with h
    · simp only [h, and_true]
      symm
      refine Finset.prod_nbij (fun i => (i, i)) (by simp) ?_ ?_ (by simp)
      · intro a _ c _ h; simpa using h
      · rintro ⟨x, y⟩ h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
        exact ⟨x, by simp, by simp [h]⟩
    · simp [h]
  · rw [Finset.disjoint_filter]
    rintro p _ h1 ⟨h2, _⟩
    exact absurd h2 (ne_of_lt h1)

theorem prodAlt {n : ℕ} (b : Fin n → ℂ) (g : ℂ → ℂ) :
    ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g (b p.1 * b p.2) =
      ((exteriorSquareParameters (univ.val.map b)).map g).prod := by
  unfold exteriorSquareParameters
  rw [Multiset.powersetCard_map, ← Finset.map_val_val_powersetCard]
  simp only [Multiset.map_map]
  change _ = ∏ s ∈ Finset.powersetCard 2 univ, g (∏ i ∈ s, b i)
  refine Finset.prod_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt h)]
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    simp only [mem_filter, mem_univ, true_and] at h h'
    simp only at e
    have e1 : x ∈ ({x', y'} : Finset (Fin n)) := e ▸ (by simp)
    have e2 : y ∈ ({x', y'} : Finset (Fin n)) := e ▸ (by simp)
    have e3 : x' ∈ ({x, y} : Finset (Fin n)) := e ▸ (by simp)
    have e4 : y' ∈ ({x, y} : Finset (Fin n)) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at e1 e2 e3 e4
    ext <;> simp only <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hs.2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), by simp [h], rfl⟩
    · exact ⟨(y, x), by simp [h], Finset.pair_comm _ _⟩
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [Finset.prod_pair (ne_of_lt h)]

theorem prod_roots_eq_multiset_prod_map {n : ℕ} (d : Bool) (b : Fin n → ℂ) (g : ℂ → ℂ) :
    ∏ α : RadicalRoot d n, g (b α.1.1 * b α.1.2) = ((rr d (univ.val.map b)).map g).prod := by
  rw [prod_roots_eq_prod_lt_mul_prod_diag d fun p => g (b p.1 * b p.2), prodAlt]
  unfold rr sym2
  cases d
  · simp
  · simp only [if_true, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    rw [mul_comm]
    congr 1
    simp [Finset.prod, pow_two]

theorem cardLt (n : ℕ) (c : ℂ) :
    ∏ _p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), c = c ^ n.choose 2 := by
  have := prodAlt (fun _ : Fin n => (0 : ℂ)) (fun _ => c)
  rw [this]
  simp [exteriorSquareParameters, Multiset.map_const', Multiset.card_powersetCard]

theorem rootProducts_map_mul (d : Bool) (a : Multiset ℂ) (c : ℂ) : rr d (a.map (· * c)) = (rr d a).map (· * c ^ 2) := by
  have h : exteriorSquareParameters (a.map (· * c)) = (exteriorSquareParameters a).map (· * c ^ 2) := by
    unfold exteriorSquareParameters
    rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun s hs => ?_
    rw [Multiset.mem_powersetCard] at hs
    simp [Multiset.prod_map_mul, Multiset.map_const', hs.2]
    left; ring
  unfold rr sym2
  cases d
  · simpa using h
  · simp only [if_true, h, Multiset.map_add, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ => ?_
    simp [mul_pow]

theorem cFunction_map_mul (d : Bool) (q : ℝ) (a : Multiset ℂ) (c : ℂ) : eulerPolynomialQuotient d q (a.map (· * c)) 1 = eulerPolynomialQuotient d q a (c ^ 2) := by
  unfold eulerPolynomialQuotient eulerFactorPolynomial
  rw [rootProducts_map_mul, Multiset.map_map, Multiset.map_map]
  congr 2
  · refine Multiset.map_congr rfl fun s _ => ?_
    simp only [Function.comp]; ring
  · refine Multiset.map_congr rfl fun s _ => ?_
    simp only [Function.comp]; ring

theorem cFunction_eq_prod_roots {n : ℕ} (d : Bool) (q : ℝ) (b : Fin n → ℂ) :
    eulerPolynomialQuotient d q (univ.val.map b) 1 = ∏ α : RadicalRoot d n, ((1 - b α.1.1 * b α.1.2 / q) / (1 - b α.1.1 * b α.1.2)) := by
  unfold eulerPolynomialQuotient eulerFactorPolynomial
  rw [Finset.prod_div_distrib, prod_roots_eq_multiset_prod_map d b fun z => 1 - z / q, prod_roots_eq_multiset_prod_map d b fun z => 1 - z]
  congr 2
  · refine Multiset.map_congr rfl fun s _ => ?_
    ring
  · refine Multiset.map_congr rfl fun s _ => ?_
    ring

end GeneralLinearForms.Proofs₂.SphericalRootProduct
