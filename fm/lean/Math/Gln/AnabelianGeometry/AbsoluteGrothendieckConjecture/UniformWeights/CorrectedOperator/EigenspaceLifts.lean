import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.Boundary

namespace AbsoluteGrothendieck.UniformWeights.CorrectedOperator
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries Finsupp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem lb_B_cyc (hC : IsLeafEigenComplex L) {g : PS m CC} {w : ℤ} (hg : WeightedEulerOperator L.w g = (w : CC) • g) {x : Fin R → PS m CC}
    (hx : lb_D L x = g) : lb_B (k1_A L) w x ∈ lb_Z L := by
  rw [lb_Z_mem, lb_B_apply, map_sub, lb_D_A L hC, lb_D_smul, hx, hg, sub_self]

theorem lb_B_J {j : ℕ} (w : ℤ) {x : Fin R → PS m CC} (hx : ∀ r, x r ∈ k1_J m CC j) (r : Fin R) :
    lb_B (k1_A L) w x r ∈ k1_J m CC j := by
  rw [lb_B_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul]
  exact sub_mem (k1_A_J L hx r) (Ideal.mul_mem_left _ _ (hx r))

theorem lb_lift [CharZero CC] (hC : IsLeafEigenComplex L) (hZ : IsSemisimpleOnCycleJets L) {g : PS m CC} {w : ℤ} (hg : WeightedEulerOperator L.w g = (w : CC) • g)
    {y : Fin R → PS m CC} (hy : lb_D L y = g) :
    ∃ v : Fin R → PS m CC, lb_D L v = g ∧ ∀ j, lb_B (k1_A L) w (lb_B (k1_A L) w v) ∈ k1_S L j := by
  have hρ := lb_St L hC
  have step : ∀ (j : ℕ) (x : {x // lb_D L x = g ∧ lb_B (k1_A L) w (lb_B (k1_A L) w x) ∈ k1_S L j}),
      ∃ x' : {x // lb_D L x = g ∧ lb_B (k1_A L) w (lb_B (k1_A L) w x) ∈ k1_S L (j + 1)},
        ∀ r, x'.1 r - x.1 r ∈ k1_J m CC j := by
    intro j x
    obtain ⟨s, hs⟩ := exists_aeval_mem_of_isSemisimpleOnCycleJets L hZ (j + 1)
    have hn := lb_B_cyc L hC hg x.2.1
    obtain ⟨z, hz, ⟨q, hq⟩, hz2⟩ := lb_step (k1_A L) (k1_S L j) (k1_S L (j + 1)) (lb_Z L) (k1_A_S L hρ _)
      (k1_A_S L hρ _) (lb_Z_A L hC) s w hn x.2.2 (hs _ hn)
    refine ⟨⟨x.1 - z + ∑ l, q l • L.ρ l, ?_, ?_⟩, fun r => ?_⟩
    · rw [map_add, map_sub, lb_D_ρ L hC, (lb_Z_mem L).mp hz, x.2.1, sub_zero, add_zero]
    · rw [map_add, map_add]
      exact add_mem hz2 (lb_B_mem _ _ (k1_A_S L hρ _) w (lb_B_mem _ _ (k1_A_S L hρ _) w (k1_S_ρ L _ q)))
    · have := neg_mem (hq r)
      simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
      convert this using 1
      ring
  choose nx hnx using step
  let sq : ∀ j : ℕ, {x // lb_D L x = g ∧ lb_B (k1_A L) w (lb_B (k1_A L) w x) ∈ k1_S L j} := fun j =>
    Nat.rec (motive := fun j => {x // lb_D L x = g ∧ lb_B (k1_A L) w (lb_B (k1_A L) w x) ∈ k1_S L j})
      ⟨y, hy, k1_S_J L fun r I hI => absurd hI (Nat.not_lt_zero _)⟩ nx j
  have hs : ∀ j r, (sq (j + 1)).1 r - (sq j).1 r ∈ k1_J m CC j := fun j r => hnx j (sq j) r
  choose v hv using fun r => k1_J_lim (fun j => (sq j).1 r) (fun j => hs j r)
  have h1 : ∀ j r, (v - (sq j).1) r ∈ k1_J m CC j := fun j r => hv r j
  refine ⟨v, sub_eq_zero.mp (k1_J_all fun j => ?_), fun j => ?_⟩
  · have := lb_D_J L (h1 j)
    rwa [map_sub, (sq j).2.1] at this
  · have := add_mem (k1_S_J L (lb_B_J L w (lb_B_J L w (h1 j)))) (sq j).2.2
    rwa [← map_add, ← map_add, sub_add_cancel] at this

theorem euler_X_eq_weight_smul (i : Fin (m + 1)) : WeightedEulerOperator L.w (X i : PS m CC) = ((L.w i : ℤ) : CC) • (X i : PS m CC) := by
  rw [X_def, seriesEuler_monomial]
  congr 2
  rw [Finset.sum_eq_single i] <;> simp +contextual [Finsupp.single_apply, eq_comm]

theorem lb_B_X (i : Fin (m + 1)) (a : ℤ) (x : Fin R → PS m CC) :
    lb_B (k1_A L) (a + L.w i) ((X i : PS m CC) • x) = (X i : PS m CC) • lb_B (k1_A L) a x := by
  rw [lb_B_apply, lb_B_apply, k1_A_smul, euler_X_eq_weight_smul, smul_sub, Int.cast_add, add_smul, smul_assoc,
    smul_comm (X i : PS m CC) (a : CC) x]
  abel

theorem lb_indep (hC : IsLeafEigenComplex L) {r : Fin R} (hr : L.d r ≠ 0) {q : Fin f → PS m CC}
    (hq : ∑ k, q k • L.ρ k = 0) (k : Fin f) : q k = 0 := by
  obtain ⟨u, hu⟩ := hC.2.2.2 r k
  have h1 : ∑ i, u i * (∑ l, q l • L.ρ l) i = q k * L.d r := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hu]
    simp
  rw [hq] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right hr

end
end AbsoluteGrothendieck.UniformWeights.CorrectedOperator
