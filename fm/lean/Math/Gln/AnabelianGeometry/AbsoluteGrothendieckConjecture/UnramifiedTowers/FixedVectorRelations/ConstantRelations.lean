import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Eigenfunctions

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {r : ℕ}

theorem smul_eq_C_smul_vec {n : ℕ} (c : CC) (v : Fin n → PowerSeries CC) : c • v = (C c : PowerSeries CC) • v := by
  funext i
  simp [smul_eq_C_mul]

theorem derivative_relation_of_fixed (T : Matrix (Fin r) (Fin r) (PowerSeries CC)) {ι : Type} (b : ι → Fin r → PowerSeries CC)
    (hb : ∀ k, ThetaConnection T (b k) = b k) (s : Finset ι) (f : ι → PowerSeries CC) (e : ∑ i ∈ s, f i • b i = 0) :
    ∑ i ∈ s, derivative (R := CC) (f i) • b i = 0 := by
  have h1 := congrArg (ThetaConnection T) e
  rw [thetaOperator_sum, thetaOperator_zero] at h1
  funext j
  have h2 := congrFun h1 j
  have h3 := congrFun e j
  simp only [Finset.sum_apply, thetaOperator_smul₂, hb, Pi.zero_apply, Finset.sum_add_distrib, Pi.smul_apply,
    smul_eq_mul] at h2 h3 ⊢
  rw [h3, add_zero] at h2
  simp only [mul_assoc, ← Finset.mul_sum] at h2
  exact (mul_eq_zero.mp h2).resolve_left X_ne_zero

theorem independent_over_series_of_constants (T : Matrix (Fin r) (Fin r) (PowerSeries CC)) {ι : Type} (b : ι → Fin r → PowerSeries CC)
    (hb : ∀ k, ThetaConnection T (b k) = b k) (hi : LinearIndependent CC b) (s : Finset ι) :
    ∀ f : ι → PowerSeries CC, ∑ i ∈ s, f i • b i = 0 → ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f _ i hi; simp at hi
  | insert a s ha ih =>
    intro f e
    have e' := derivative_relation_of_fixed T b hb _ f e
    rw [Finset.sum_insert ha] at e e'
    have ha0 : f a = 0 := by
      by_contra hne
      have h1 : ∑ i ∈ s, (derivative (R := CC) (f i) * f a - f i * derivative (R := CC) (f a)) • b i = 0 := by
        have : ∑ i ∈ s, (derivative (R := CC) (f i) * f a - f i * derivative (R := CC) (f a)) • b i =
            f a • (derivative (R := CC) (f a) • b a + ∑ i ∈ s, derivative (R := CC) (f i) • b i) -
              derivative (R := CC) (f a) • (f a • b a + ∑ i ∈ s, f i • b i) := by
          simp only [smul_add, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib, mul_comm]
          abel
        rw [this, e, e', smul_zero, smul_zero, sub_zero]
      have h2 : ∀ i, ∃ c : CC, i ∈ s → f i = C c * f a := fun i => by
        by_cases hs : i ∈ s
        · obtain ⟨c, hc⟩ := eigenfunction_of_derivative_eq 0 (f i) (f a) hne (by rw [ih _ h1 i hs]; simp)
          exact ⟨c, fun _ => by rw [hc, expSeries_zero₅, mul_one]⟩
        · exact ⟨0, fun h => absurd h hs⟩
      choose c hc using h2
      have h3 : f a • (b a + ∑ i ∈ s, c i • b i) = 0 := by
        rw [← e, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hs => ?_
        rw [hc i hs, smul_eq_C_smul_vec, smul_smul, mul_comm]
      have h4 := (smul_eq_zero.mp h3).resolve_left hne
      have h5 := linearIndependent_iff'.mp hi (insert a s) (Function.update c a 1) (by
        rw [Finset.sum_insert ha, Function.update_self, one_smul, ← h4]
        congr 1
        exact Finset.sum_congr rfl fun i hs => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hs ha)]) a (Finset.mem_insert_self a s)
      simp at h5
    rw [ha0, zero_smul, zero_add] at e
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact ha0
    · exact ih f e i hs

theorem relation_mem_of_constant_relations (T : Matrix (Fin r) (Fin r) (PowerSeries CC)) {ι : Type} [Fintype ι] {n : ℕ}
    (v : ι → Fin r → PowerSeries CC) (hv : ∀ k, ThetaConnection T (v k) = v k) (w : ι → Fin n → PowerSeries CC)
    (N : Submodule (PowerSeries CC) (Fin n → PowerSeries CC))
    (hN : ∀ c : ι → CC, ∑ i, c i • v i = 0 → ∑ i, c i • w i ∈ N)
    (f : ι → PowerSeries CC) (e : ∑ i, f i • v i = 0) : ∑ i, f i • w i ∈ N := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' CC v
  have : Fintype κ := Fintype.ofInjective a ha
  have h1 : ∀ i, ∃ c : κ → CC, ∑ k, c k • v (a k) = v i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun CC).mp (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using h1
  have h2 : ∀ i, w i - ∑ k, c i k • w (a k) ∈ N := fun i => by
    have h3 : ∀ {m : ℕ} (u : ι → Fin m → PowerSeries CC),
        ∑ j, (Pi.single i 1 - ∑ k, c i k • Pi.single (a k) 1 : ι → CC) j • u j = u i - ∑ k, c i k • u (a k) := by
      intro m u
      rw [← Fintype.linearCombination_apply CC]
      simp only [map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul]
    rw [← h3 w]
    exact hN _ (by rw [h3 v, hc, sub_self])
  have h4 : ∀ {m : ℕ} (u : κ → Fin m → PowerSeries CC),
      ∑ k, (∑ i, f i * C (c i k)) • u k = ∑ i, f i • ∑ k, c i k • u k := by
    intro m u
    simp only [Finset.sum_smul, Finset.smul_sum, smul_eq_C_smul_vec, smul_smul]
    exact Finset.sum_comm
  have h5 := independent_over_series_of_constants T (v ∘ a) (fun k => hv (a k)) hli Finset.univ (fun k => ∑ i, f i * C (c i k)) (by
    rw [h4]
    simpa only [Function.comp, hc] using e)
  have h6 : ∑ i, f i • w i = ∑ i, f i • (w i - ∑ k, c i k • w (a k)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← h4 fun k => w (a k), Finset.sum_eq_zero (f := fun k => (∑ i, f i * C (c i k)) • w (a k))
      fun k hk => by rw [h5 k hk, zero_smul], sub_zero]
  rw [h6]
  exact N.sum_mem fun i _ => N.smul_mem _ (h2 i)

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
