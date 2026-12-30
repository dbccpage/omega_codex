import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver l3_ev l1_ne)
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {V : Subgroup X.F} {W C : ValuationSubring X.E} {a ψ : X.E}
theorem x3_k1 (hC : IsPlaceTrivialOnConstants X.k C) {e : X.F → X.k} {v0 : X.k} (mv : ∀ γ ∈ V, γ • ψ = ψ + algebraMap _ _ (e γ)) (z : ∀ γ ∈ V, X.HasValueAtPlace₈ (γ • C) ψ v0) : X.IsFixedBySubgroup₆ V ψ := fun γ m => by
  have a1 : X.HasValueAtPlace₈ (γ • C) (γ • ψ) v0 := (ev_smul_smul_iff γ).2 (by simpa using z 1 V.one_mem)
  rw [mv γ m] at a1
  have a2 := (l3_ev (place_smul_of_place₂ X hC γ) (z γ m) (ev_algebraMap_self (γ • C) (e γ))).1
  have : e γ = 0 := by simpa using value_at_place_unique (place_smul_of_place₂ X hC γ) a1 a2
  rw [mv γ m, this, map_zero, add_zero]
theorem valuation_le_zpow_neg_of_mul_pow_mem {s : X.E} (g : X.IsParameterAtPlace W s) {n : ℕ} (h : ψ * s ^ n ∈ W) (s' : X.E) (g' : X.IsParameterAtPlace W s') : W.valuation ψ ≤ W.valuation s' ^ (-(n : ℤ)) := by
  rw [le_antisymm (g.2.2.2 _ g'.2.2.1) (g'.2.2.2 _ g.2.2.1), zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ (pow_pos (zero_lt_iff.2 (l1_ne g)) n), ← map_pow, ← map_mul]
  exact (W.valuation_le_one_iff _).2 h
section
variable (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (tor : ∀ n (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a)
  (st : ∀ (W : ValuationSubring X.E) (γ : X.F), IsPlaceTrivialOnConstants X.k W → γ • W = W → γ = 1) (ix : ∃ q1 q2 q3 : X.F ⧸ V, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) (hC : IsPlaceTrivialOnConstants X.k C)
  {n : ℕ} {T : Fin n → ValuationSubring X.E} (ds : PlacesInDistinctOrbits X V T) (nc : ∀ j (γ : X.F), γ • C ≠ T j) (o : ∀ W, PlaceCondition X V T W → ψ ∈ W)
include pa tor st ix hC ds nc o
theorem x3_k2 {d : Fin n → ℤ} (f : X.IsFixedBySubgroup₆ V ψ) (z : ∀ γ : X.F, (γ • C).valuation ψ < 1) (b : ∀ i s, X.IsParameterAtPlace (T i) s → (T i).valuation ψ ≤ (T i).valuation s ^ d i) (sum : -2 ≤ ∑ i, d i) : ψ = 0 := by
  obtain ⟨q1, q2, q3, n12, n13, n23⟩ := ix
  have sep : ∀ q q' : X.F ⧸ V, q ≠ q' → ∀ γ ∈ V, γ • q.out⁻¹ • C ≠ q'.out⁻¹ • C := fun q q' ne γ m e => ne (by
    have t : q'.out * γ * q.out⁻¹ = 1 := st C _ hC (by rw [mul_smul, mul_smul, e, smul_inv_smul])
    have u : γ = q'.out⁻¹ * q.out := by
      rw [mul_inv_eq_one] at t
      rw [← t]; group
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
    simpa [u] using V.inv_mem m)
  have oc : ∀ g : X.F, PlaceCondition X V T (g • C) := fun g => ⟨place_smul_of_place₂ X hC _, fun j γ m e => nc j (γ⁻¹ * g) (by rw [mul_smul, ← e, inv_smul_smul])⟩
  have d3 := distinct_orbits_vecCons ds (oc q3.out⁻¹)
  have d2 := distinct_orbits_vecCons d3 (off_orbits_vecCons_iff.2 ⟨sep q3 q2 n23.symm, oc q2.out⁻¹⟩)
  have d1 := distinct_orbits_vecCons d2 (off_orbits_vecCons_iff.2 ⟨sep q2 q1 n12.symm, off_orbits_vecCons_iff.2 ⟨sep q3 q1 n13.symm, oc q1.out⁻¹⟩⟩)
  refine x3_z pa tor (d := Matrix.vecCons 1 (Matrix.vecCons 1 (Matrix.vecCons 1 d))) d1 f ?_ (fun W q => o W (off_orbits_vecCons_iff.1 (off_orbits_vecCons_iff.1 (off_orbits_vecCons_iff.1 q).2).2).2) ?_
  · have u : ∀ (g : X.F) s, X.IsParameterAtPlace (g • C) s → (g • C).valuation ψ ≤ (g • C).valuation s ^ (1 : ℤ) := fun g s h => by rw [zpow_one]; exact h.2.2.2 _ (z g)
    exact Fin.forall_fin_succ.2 ⟨u _, Fin.forall_fin_succ.2 ⟨u _, Fin.forall_fin_succ.2 ⟨u _, b⟩⟩⟩
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linarith
theorem x3_cst {e : X.F → X.k} {v0 : X.k} (mv : ∀ γ ∈ V, γ • ψ = ψ + algebraMap _ _ (e γ)) (ev : ∀ γ : X.F, X.HasValueAtPlace₈ (γ • C) ψ v0) {k : Fin n → ℕ} (b : ∀ i, ∃ s, X.IsParameterAtPlace (T i) s ∧ ψ * s ^ k i ∈ T i)
    (sum : ∑ i, k i ≤ 2) : ψ = algebraMap _ _ v0 := by
  have f := x3_k1 hC mv fun γ _ => ev γ
  refine sub_eq_zero.1 (x3_k2 pa tor st ix hC ds nc (d := fun i => -(k i : ℤ)) (fun W q => sub_mem (o W q) (place_algebraMap_mem q.1 v0)) (fun γ m => by rw [smul_sub, f γ m, smul_algebraMap]) ev (fun i s' g' => ?_) ?_)
  · obtain ⟨s, g, h⟩ := b i
    refine valuation_le_zpow_neg_of_mul_pow_mem g ?_ s' g'
    rw [sub_mul]
    exact sub_mem h (mul_mem (place_algebraMap_mem g.1 v0) (pow_mem ((ValuationSubring.valuation_le_one_iff _ _).1 g.2.2.1.le) _))
  · rw [Finset.sum_neg_distrib, ← Nat.cast_sum]
    omega
end
theorem exists_expansion_coeff_eq_value_difference {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (h : ∀ i j (γ δ : X.F), ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, IsDualToPair X V (γ • S i) (δ • S j) m) (γ : X.F) :
    ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ S W → ∃ f : PowerSeries X.k, (∀ N, (m / X.d s - Polynomial.aeval s (PowerSeries.trunc N f)) / s ^ N ∈ W) ∧
      ∀ n φ c a b, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ (γ • S 0) φ a → X.HasValueAtPlace₈ (S 0) φ b → a - b = PowerSeries.coeff n f := by
  obtain ⟨m, ⟨m1, m2⟩, du⟩ := h 0 0 γ 1
  rw [one_smul] at m2 du
  have oo : ∀ W, PlaceCondition X ⊤ S W → PlaceCondition X V ![γ • S 0, S 0] W := fun W o => ⟨o.1, Fin.forall_fin_two.2 ⟨fun δ _ e => o.2 0 (δ * γ) trivial (by rw [mul_smul]; exact e), fun δ _ e => o.2 0 δ trivial e⟩⟩
  exact ⟨m, ⟨m1, fun W o => m2 W (oo W o)⟩, fun W s g o => du W s g (oo W o)⟩
theorem x3_val {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (P : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) (hS : IsPlaceTrivialOnConstants X.k (S 0))
    (h : ∀ i j (γ δ : X.F), ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, IsDualToPair X V (γ • S i) (δ • S j) m) {W1 W2 : ValuationSubring X.E} {s1 s2 φ1 φ2 : X.E} {e1 e2 : X.F → X.k} {n1 n2 : ℕ}
    (o1 : PlaceCondition X ⊤ S W1) (o2 : PlaceCondition X ⊤ S W2) (g1 : X.IsParameterAtPlace W1 s1) (g2 : X.IsParameterAtPlace W2 s2) (po1 : X.HasPolarPartOnOrbit V W1 (s1⁻¹ ^ (n1 + 1)) φ1 e1) (po2 : X.HasPolarPartOnOrbit V W2 (s2⁻¹ ^ (n2 + 1)) φ2 e2) (α β : X.k)
    (rel : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ f1 f2 : PowerSeries X.k, (∀ N, (m / X.d s1 - Polynomial.aeval s1 (PowerSeries.trunc N f1)) / s1 ^ N ∈ W1) →
      (∀ N, (m / X.d s2 - Polynomial.aeval s2 (PowerSeries.trunc N f2)) / s2 ^ N ∈ W2) → α * PowerSeries.coeff n1 f1 + β * PowerSeries.coeff n2 f2 = 0) :
    (∃ v0, ∀ γ : X.F, X.HasValueAtPlace₈ (γ • S 0) (algebraMap _ _ α * φ1 + algebraMap _ _ β * φ2) v0) ∧
      ∀ γ ∈ V, γ • (algebraMap _ _ α * φ1 + algebraMap _ _ β * φ2) = algebraMap _ _ α * φ1 + algebraMap _ _ β * φ2 + algebraMap _ _ (α * e1 γ + β * e2 γ) := by
  have cu : ∀ γ : X.F, IsPlaceTrivialOnConstants X.k (γ • S 0) := place_smul_of_place₂ X hS
  have rg : ∀ {W : ValuationSubring X.E} {t φ : X.E} {e : X.F → X.k}, PlaceCondition X ⊤ S W → X.HasPolarPartOnOrbit V W t φ e → ∀ γ : X.F, φ ∈ γ • S 0 := fun o po γ =>
    (po.1 _ (cu γ)).2 fun δ _ e => o.2 0 (δ⁻¹ * γ) trivial (by rw [mul_smul, e, inv_smul_smul])
  choose v1 h1 using fun γ => P _ (cu γ) _ (rg o1 po1 γ)
  choose v2 h2 using fun γ => P _ (cu γ) _ (rg o2 po2 γ)
  refine ⟨⟨α * v1 1 + β * v2 1, fun γ => ?_⟩, fun γ m => ?_⟩
  · obtain ⟨m, mL, D⟩ := exists_expansion_coeff_eq_value_difference h γ
    obtain ⟨f1, a1, b1⟩ := D W1 s1 g1 o1
    obtain ⟨f2, a2, b2⟩ := D W2 s2 g2 o2
    have k := rel m mL f1 f2 a1 a2
    rw [← b1 n1 φ1 e1 _ _ po1 (h1 γ) (by simpa using h1 1), ← b2 n2 φ2 e2 _ _ po2 (h2 γ) (by simpa using h2 1)] at k
    have := (l3_ev (cu γ) (l3_ev (cu γ) (ev_algebraMap_self _ α) (h1 γ)).2.1 (l3_ev (cu γ) (ev_algebraMap_self _ β) (h2 γ)).2.1).1
    rwa [show α * v1 γ + β * v2 γ = α * v1 1 + β * v2 1 by linear_combination k] at this
  · rw [smul_add, smul_mul', smul_mul', smul_algebraMap, smul_algebraMap, po1.2 γ m, po2.2 γ m, map_add, map_mul, map_mul]
    ring
end ProPGrothendieck.CurveTowers.W
