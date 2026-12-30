import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.WedgeProduct

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h h' R R' f f' : ℕ}

omit [IsUltrametricDist CC] in
theorem sh_shift (L : LeafModule₂ p CC 0 h' R f) (hw : L.w 0 = 1) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (q : Fin h → ℤ_[p])
    (x : CC) (k : ℕ) (φ : Fin R → LeafSeriesFractionField 0 CC) :
    L.pol ((Polynomial.X - Polynomial.C x) ^ k) (sh_e β q • φ) =
      sh_e β q • L.pol ((Polynomial.X - Polynomial.C (x - β 0 q)) ^ k) φ := by
  rw [connectionPolynomial_pow, connectionPolynomial_pow]
  refine (Function.Semiconj.iterate_right (f := fun φ : Fin R → LeafSeriesFractionField 0 CC => sh_e β q • φ) (fun ψ => ?_) k φ).symm
  have hs : sK 0 CC ≠ 0 := sK_ne
  simp only [pol_X_sub_C, LeafModule₂.na, sh_e]
  rw [rowTheta_expSeries_smul L]
  funext i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hw, Int.cast_one, one_mul, map_one, add_zero, map_mul, map_sub,
    ← fractionCoord_eq_X_zero, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

omit [IsUltrametricDist CC] [CharZero CC] in
theorem exists_polynomial_growth_bound (Γ : Finset CC) {μ : ℝ} (hμ : 0 ≤ μ) (P : Polynomial CC) : ∃ B, PLe Γ μ P B := by
  refine ⟨∑ γ ∈ Γ, ∑ k ∈ (Polynomial.taylor γ P).support, ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k,
    fun γ hγ k => le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ k ∈ (Polynomial.taylor γ P).support,
      ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k) (fun _ _ => by positivity) hγ)⟩
  by_cases hk : k ∈ (Polynomial.taylor γ P).support
  · exact Finset.single_le_sum (f := fun k => ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k)
      (fun _ _ => by positivity) hk
  · rw [Polynomial.notMem_support_iff.1 hk, norm_zero, zero_mul]; positivity

omit [IsUltrametricDist CC] [CharZero CC] in
theorem sh_Bd_ex (L : LeafModule₂ p CC 0 h' R f) {r : Fin 1 → ℝ} (hr : 0 ≤ r 0) {φ : Fin R → LeafSeriesFractionField 0 CC}
    (hφ : ∀ i j, ∃ K, NLe L.β r (sh_w L.dK i j φ) K) : ∃ K, L.Bd r φ K := by
  choose K hK using hφ
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : Fin R × Fin R => K x.1 x.2).bddAbove
  exact ⟨B, fun i j => NLe_mono hr (hK i j) (hB ⟨(i, j), rfl⟩)⟩

omit [IsUltrametricDist CC] in
theorem sh_gr (L : LeafModule₂ p CC 0 h' R f) (hL : leafCompatibility L) {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ}
    {Q : Finset (Fin h → ℤ_[p])} (hC : localisationDirectSumComponents β L.β r Q) (hr : 0 ≤ r 0) {μ : ℝ} (hμ : 0 ≤ μ) {Γ : Finset CC}
    (hA : L.Acts r Γ μ) {φ : Fin R → LeafSeriesFractionField 0 CC} {u : (Fin h → ℤ_[p]) → Fin R → LeafSeriesFractionField 0 CC}
    (hu : ∀ q ∈ Q, u q ∈ L.W1 ∧ ∀ i j, ∃ K, NLe L.β r (sh_w L.dK i j (u q)) K)
    (hφ : φ - ∑ q ∈ Q, sh_e β q • u q ∈ L.W0) {x : CC} {K : ℝ}
    (hK : ∀ (k : ℕ) i j, NLe β r (sh_w L.dK i j (L.pol ((Polynomial.X - Polynomial.C x) ^ k) φ)) (K * μ ^ k)) :
    ∀ q ∈ Q, u q ∈ L.GrowthSpace r μ (x - β 0 q) := by
  intro q hq
  refine ⟨(hu q hq).1, K, fun k i j => ?_⟩
  obtain ⟨K0, hA⟩ := hA
  have h0 := pol_W0 hL ((Polynomial.X - Polynomial.C x) ^ k) _ hφ
  rw [pol_sub_right, pol_sum_right] at h0
  simp only [sh_shift L hL.w0] at h0
  obtain ⟨t, ht, et⟩ := hC.dec _ _ (hK k i j)
  have e := hC.uni t (fun q => sh_w L.dK i j (L.pol ((Polynomial.X - Polynomial.C (x - β 0 q)) ^ k) (u q)))
    (fun q hq => ⟨_, ht q hq⟩) (fun q hq => by
      obtain ⟨B, hB⟩ := exists_polynomial_growth_bound Γ hμ ((Polynomial.X - Polynomial.C (x - β 0 q)) ^ k)
      obtain ⟨K1, h1⟩ := sh_Bd_ex L hr (hu q hq).2
      exact ⟨_, hA _ B _ K1 hB (hu q hq).1 h1 i j⟩) (by rw [← et]; exact sh_w_sum L Q _ _ h0 i j) q hq
  have := ht q hq
  rw [e] at this
  exact this

omit [IsUltrametricDist CC] [CharZero CC] in
theorem sh_res_pol (L : LeafModule₂ p CC 0 h R f) (L' : LeafModule₂ p CC 0 h' R' f') (A : Matrix (Fin R') (Fin R) (LeafSeriesFractionField 0 CC))
    (hA : ∀ ψ, L'.LeafThetaConnection (A *ᵥ ψ) = A *ᵥ L.LeafThetaConnection ψ) (x : CC) (k : ℕ) (ψ : Fin R → LeafSeriesFractionField 0 CC) :
    L'.pol ((Polynomial.X - Polynomial.C x) ^ k) (A *ᵥ ψ) = A *ᵥ L.pol ((Polynomial.X - Polynomial.C x) ^ k) ψ := by
  rw [connectionPolynomial_pow, connectionPolynomial_pow]
  refine (Function.Semiconj.iterate_right (f := fun φ : Fin R → LeafSeriesFractionField 0 CC => A *ᵥ φ) (fun ψ => ?_) k ψ).symm
  simp only [pol_X_sub_C, LeafModule₂.na, hA, mulVec_sub, mulVec_smul]

omit [IsUltrametricDist CC] [CharZero CC] in
theorem sh_res_Th (L : LeafModule₂ p CC 0 h R f) (L' : LeafModule₂ p CC 0 h' R' f') (hw : L'.w = L.w) (J : Fin R' → Fin R → PS 0 CC)
    (hJ : ∀ l r, ∑ k, J k r * L'.T k l = WeightedEulerOperator L.w (J l r) + ∑ k, L.T r k * J l k) (ψ : Fin R → LeafSeriesFractionField 0 CC) :
    L'.LeafThetaConnection ((of fun l r => (ik (J l r) : LeafSeriesFractionField 0 CC)) *ᵥ ψ) = (of fun l r => (ik (J l r) : LeafSeriesFractionField 0 CC)) *ᵥ L.LeafThetaConnection ψ := by
  funext l
  have e : ∀ r, ∑ k, (ik (J k r) : LeafSeriesFractionField 0 CC) * ik (L'.T k l) = ik (WeightedEulerOperator L.w (J l r)) + ∑ k, ik (L.T r k) * ik (J l k) :=
    fun r => by simpa only [map_sum, map_mul, map_add] using congrArg (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC) (hJ l r)
  have e1 : ∑ k, (∑ r, (ik (J k r) : LeafSeriesFractionField 0 CC) * ψ r) * ik (L'.T k l) =
      ∑ r, ψ r * ∑ k, (ik (J k r) : LeafSeriesFractionField 0 CC) * ik (L'.T k l) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ k, (ik (J l k) : LeafSeriesFractionField 0 CC) * ∑ r, ψ r * ik (L.T r k) =
      ∑ r, ψ r * ∑ k, (ik (L.T r k) : LeafSeriesFractionField 0 CC) * ik (J l k) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [rowTheta_apply, mulVec, dotProduct, of_apply, fractionEuler_sum, fractionEuler_mul, fractionEuler_toFraction, hw, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_comm (ψ _) (ik (WeightedEulerOperator L.w _))]
  ring

omit [CharZero CC] in
theorem normBound_finset_sum {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ} (hr : ∀ i, 0 ≤ r i) {ι : Type}
    (s : Finset ι) (F : ι → LeafSeriesFractionField 0 CC) {K : ℝ} (hF : ∀ x ∈ s, NLe β r (F x) K) : NLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun x => NLe β r x K) (fun _ _ h1 h2 => by simpa using NLe_add hr h1 h2)
    NLe_zero hF

theorem sh_w_le {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (A : Matrix (Fin R') (Fin R) (LeafSeriesFractionField 0 CC))
    (hA : ∀ i j, NLe β r (A i j) 1) {d ψ : Fin R → LeafSeriesFractionField 0 CC} {K : ℝ} (hψ : ∀ i j, NLe β r (sh_w d i j ψ) K)
    (i j : Fin R') : NLe β r (sh_w (A *ᵥ d) i j (A *ᵥ ψ)) K := by
  rw [sh_w_mat]
  exact normBound_finset_sum hr _ _ fun l _ => normBound_finset_sum hr _ _ fun k _ => by
    simpa using NLe_mul hr hβ (NLe_mul hr hβ (hA i l) (hA j k)) (hψ l k)

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
