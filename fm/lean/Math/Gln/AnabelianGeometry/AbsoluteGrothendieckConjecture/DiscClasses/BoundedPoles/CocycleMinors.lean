import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.CommutationRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}
  {μ : ℝ} {Γ : Finset CC} {ψ φ : Fin R → LeafSeriesFractionField m CC} {i : ℕ} {a : ℤ}

structure leafPolynomialLimitHypotheses (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC)
    (μ : ℝ) (Γ : Finset CC) : Prop where
  S : StD L r hh U
  neg : ∀ j : Fin m, L.w j.succ ≤ 0
  w0 : ∀ ψ, ψ ∈ L.W0 ↔ ∀ i j, mn L ψ i j = 0
  w01 : L.W0 ≤ L.W1
  th : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1
  minorTheta : ∀ ψ i j, mn L (L.LeafThetaConnection ψ) i j = EulerDerivationFractionField L.w (mn L ψ i j) -
      ∑ l, (ik (L.T l i) * mn L ψ l j + ik (L.T l j) * mn L ψ i l)
  bd : ∃ C : ℝ, 0 ≤ C ∧ (∀ x K, NLe L.β r x K → NLe L.β r (EulerDerivationFractionField L.w x) (C * K)) ∧
      ∀ ψ K, (L.Bd r ψ K → L.Bd r (L.na ψ) (C * K) ∧ ∀ j, NLe L.β r (nr L hh ψ j) (C * K)) ∧
        ((∀ j, NLe L.β r (ψ j) K) → L.Bd r ψ (C * K) ∧ ∀ j, NLe L.β r (pj L U ψ j) (C * K))
  np : ∀ ψ, ψ - nr L hh ψ ∈ L.W0 ∧ pj L U ψ ∈ L.W1 ∧ (ψ ∈ L.W1 → pj L U ψ = ψ) ∧
      pj L U ψ = ∑ j, ψ j • pj L U (Pi.single j 1)
  mo : ∀ ψ, (∃ K, L.Bd r ψ K) ↔ ∃ a, MinorsMemPowerMulHolomorphic L r ψ a
  act : L.Acts r Γ μ
  n3 : ∀ (i : ℕ) (x : LeafSeriesFractionField m CC), (∀ ε : ℝ, 0 < ε → NormLeModIdealPower L.β r i x ε) → MemLocalizedIdealPower L.β r x i
  n4 : ∀ (i : ℕ) (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC), (∀ N, MemPowerMulHolomorphicModIdeal L.β r (x N) a i) →
      CauchyCondition (fun ε N N' => NLe L.β r (x N - x N') ε) → ∃ y, MemPowerMulHolomorphic L.β r y a ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower L.β r i (x N - y) ε

theorem cocycleMinor_add (ψ φ : Fin R → LeafSeriesFractionField m CC) (j l : Fin R) : mn L (ψ + φ) j l = mn L ψ j l + mn L φ j l := by
  simp only [mn, Pi.add_apply]; ring
theorem cocycleMinor_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) (j l : Fin R) : mn L (ψ - φ) j l = mn L ψ j l - mn L φ j l := by
  simp only [mn, Pi.sub_apply]; ring
theorem cocycleMinor_smul (c : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) (j l : Fin R) : mn L (c • ψ) j l = c * mn L ψ j l := by
  simp only [mn, Pi.smul_apply, smul_eq_mul]; ring
theorem normalRepresentative_sub_apply (ψ φ : Fin R → LeafSeriesFractionField m CC) (j : Fin R) : nr L hh (ψ - φ) j = nr L hh ψ j - nr L hh φ j := by
  simp only [nr, cocycleMinor_sub, mul_sub, Finset.sum_sub_distrib]
theorem pj_map_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) : pj L U (ψ - φ) = pj L U ψ - pj L U φ := by
  funext j
  simp only [pj, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring

theorem localizedMinors_add (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : IsCocycleWithLocalizedMinors L r ψ) (hφ : IsCocycleWithLocalizedMinors L r φ) : IsCocycleWithLocalizedMinors L r (ψ + φ) := by
  obtain ⟨h1, K, h2⟩ := hψ; obtain ⟨h3, K', h4⟩ := hφ
  exact ⟨add_mem h1 h3, _, classNormLe_add L (additiveBoundedGenericRadii_radius_nonneg H.S.rg) h2 h4⟩
theorem localizedMinors_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) {c : LeafSeriesFractionField m CC} (hc : MemLocalizationAwayS L.β r c) (hψ : IsCocycleWithLocalizedMinors L r ψ) : IsCocycleWithLocalizedMinors L r (c • ψ) := by
  obtain ⟨h1, K, h2⟩ := hψ; obtain ⟨K', hc⟩ := hc
  exact ⟨L.W1.smul_mem _ h1, _, classNormLe_smul L (additiveBoundedGenericRadii_radius_nonneg H.S.rg) (fun _ _ => expSeries_mul_expSeries _ _) H.S.rg.add hc h2⟩
theorem localizedMinors_nabla (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : IsCocycleWithLocalizedMinors L r ψ) : IsCocycleWithLocalizedMinors L r (L.na ψ) := by
  obtain ⟨h1, K, h2⟩ := hψ
  obtain ⟨C, -, -, hC⟩ := H.bd
  exact ⟨nabla_mem_of_theta_stable L _ H.th h1, _, ((hC ψ K).1 h2).1⟩
theorem localizedMinors_polynomial (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (P : Polynomial CC) (hψ : IsCocycleWithLocalizedMinors L r ψ) : IsCocycleWithLocalizedMinors L r (L.pol P ψ) :=
  boundedPoles_pol_closed L (IsCocycleWithLocalizedMinors L r) (fun _ _ => localizedMinors_add H) (fun c _ => localizedMinors_smul H (memLocalization_ik_of_holomorphic (C_mem_holomorphic H.S.rg c)))
    (fun _ => localizedMinors_nabla H) P ψ hψ

theorem exists_bound_connectionPolynomial_apply (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : IsCocycleWithLocalizedMinors L r ψ) : ∃ D : ℝ, 0 < D ∧ ∀ (P : Polynomial CC) (ε : ℝ), 0 < ε →
    PLe Γ μ P ε → L.Bd r (L.pol P ψ) (D * ε) := by
  obtain ⟨h1, K, h2⟩ := hψ
  obtain ⟨K0, hK⟩ := H.act
  refine ⟨|K0 * K| + 1, by positivity, fun P ε hε hP => classNormLe_mono L (additiveBoundedGenericRadii_radius_nonneg H.S.rg 0) (hK P ε ψ K hP h1 h2) ?_⟩
  nlinarith [le_abs_self (K0 * K)]

theorem cauchy_nr_polynomial (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : IsCocycleWithLocalizedMinors L r ψ) {P : ℕ → Polynomial CC}
    (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε) (j : Fin R) :
    CauchyCondition fun ε N N' => NLe L.β r (nr L hh (L.pol (P N) ψ) j - nr L hh (L.pol (P N') ψ) j) ε := fun ε hε => by
  obtain ⟨D, hD, hd⟩ := exists_bound_connectionPolynomial_apply H hψ
  obtain ⟨C, hC0, -, hC⟩ := H.bd
  have h0 : 0 < ε / ((C + 1) * D) := by positivity
  obtain ⟨N0, hN⟩ := hP _ h0
  refine ⟨N0, fun N N' h1 h2 => ?_⟩
  beta_reduce
  rw [← normalRepresentative_sub_apply, ← connectionPolynomial_sub₂]
  refine NLe_mono (additiveBoundedGenericRadii_radius_nonneg H.S.rg 0) (((hC _ _).1 (hd _ _ h0 (hN N N' h1 h2))).2 j) ?_
  rw [show C * (D * (ε / ((C + 1) * D))) = ε - ε / (C + 1) by field_simp; ring]
  exact sub_le_self _ (by positivity)

theorem sub_proj_sub_proj_normalRepresentative_mem_W0 (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : ψ ∈ L.W1) (y : Fin R → LeafSeriesFractionField m CC) :
    ψ - pj L U y - pj L U (nr L hh ψ - y) ∈ L.W0 := by
  have h1 : nr L hh ψ ∈ L.W1 := by simpa using sub_mem hψ (H.w01 (H.np ψ).1)
  rw [pj_map_sub, (H.np _).2.2.1 h1]
  simpa using (H.np ψ).1

theorem memPowerMulHolomorphic_inv_s (hR : Rg L.β r) : MemPowerMulHolomorphic L.β r (sK m CC)⁻¹ (-1) := ⟨1, one_mem_holomorphic hR, by simp⟩

theorem memPowerMulHolomorphicModIdeal_normalRepresentative (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : ∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) a i) (j : Fin R) :
    MemPowerMulHolomorphicModIdeal L.β r (nr L hh ψ j) (a - 1) i := by
  have := memPowerMulHolomorphicModIdeal_mul_left H.S.rg (memPowerMulHolomorphic_inv_s H.S.rg) (memPowerMulHolomorphicModIdeal_sum H.S.rg Finset.univ _ fun l _ =>
    memPowerMulHolomorphicModIdeal_mul_left H.S.rg (HO_ik_zero_of_holomorphic (H.S.coeffHolomorphic l)) (hψ j l))
  rwa [zero_add, neg_add_eq_sub] at this

theorem MO_pj_of_HO (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hψ : ∀ j, MemPowerMulHolomorphic L.β r (ψ j) a) : MinorsMemPowerMulHolomorphic L r (pj L U ψ) (a - 1) := by
  have hR := H.S.rg
  have h1 : ∀ j, MemPowerMulHolomorphic L.β r (pj L U ψ j) (a - 1) := fun j => by
    refine memPowerMulHolomorphic_sub hR (memPowerMulHolomorphic_of_le hR (hψ j) (by omega)) ?_
    have := memPowerMulHolomorphic_mul hR (memPowerMulHolomorphic_inv_s hR) (memPowerMulHolomorphic_sum hR Finset.univ _ fun k _ => memPowerMulHolomorphic_mul hR
      (memPowerMulHolomorphic_sum hR Finset.univ _ fun l _ => memPowerMulHolomorphic_mul hR (hψ l) (HO_ik_zero_of_holomorphic (H.S.holρ k l))) (HO_ik_zero_of_holomorphic (H.S.holU k j)))
    rwa [add_zero, add_zero, neg_add_eq_sub] at this
  intro j l
  have := memPowerMulHolomorphic_sub hR (memPowerMulHolomorphic_mul hR (h1 j) (HO_ik_zero_of_holomorphic (H.S.hold l))) (memPowerMulHolomorphic_mul hR (h1 l) (HO_ik_zero_of_holomorphic (H.S.hold j)))
  rwa [add_zero] at this

theorem Nul_nr (H : leafPolynomialLimitHypotheses L r hh U μ Γ) {χ : ℕ → Fin R → LeafSeriesFractionField m CC}
    (hχ : ∀ j l, isNullModIdeal L.β r i fun N => mn L (χ N) j l) (j : Fin R) : isNullModIdeal L.β r i fun N => nr L hh (χ N) j :=
  isNullModIdeal_const_mul H.S.rg (inv_s_memLocalization H.S.rg) (isNullModIdeal_sum H.S.rg Finset.univ (fun l N => ik (hh l) * mn L (χ N) j l)
    fun l _ => isNullModIdeal_const_mul H.S.rg (memLocalization_ik_of_holomorphic (H.S.coeffHolomorphic l)) (hχ j l))

theorem nullSequence_minor_pj (H : leafPolynomialLimitHypotheses L r hh U μ Γ) {χ : ℕ → Fin R → LeafSeriesFractionField m CC}
    (hχ : ∀ j, isNullModIdeal L.β r i fun N => χ N j) (j l : Fin R) : isNullModIdeal L.β r i fun N => mn L (pj L U (χ N)) j l := by
  have hR := H.S.rg
  have h1 : ∀ j, isNullModIdeal L.β r i fun N => pj L U (χ N) j := fun j => by
    have := isNullModIdeal_sub hR (hχ j) (isNullModIdeal_const_mul hR (inv_s_memLocalization hR) (isNullModIdeal_sum hR Finset.univ _ fun k _ =>
      isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.holU k j)) (isNullModIdeal_sum hR Finset.univ _ fun l _ =>
        isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.holρ k l)) (hχ l))))
    simpa only [pj, mul_comm] using this
  have := isNullModIdeal_sub hR (isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.hold l)) (h1 j)) (isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.hold j)) (h1 l))
  simpa only [mn, LeafModule₂.dK, mul_comm] using this

theorem nullSequence_minor_nabla (H : leafPolynomialLimitHypotheses L r hh U μ Γ) {χ : ℕ → Fin R → LeafSeriesFractionField m CC}
    (hχ : ∀ j l, isNullModIdeal L.β r i fun N => mn L (χ N) j l) (j l : Fin R) :
    isNullModIdeal L.β r i fun N => mn L (L.na (χ N)) j l := by
  have hR := H.S.rg
  obtain ⟨C, hC0, hC, -⟩ := H.bd
  simp only [LeafModule₂.na, cocycleMinor_smul, H.minorTheta]
  exact isNullModIdeal_const_mul hR (inv_s_memLocalization hR) (isNullModIdeal_sub hR (nullSequence_euler hR L.w hC0 hC (hχ j l))
    (isNullModIdeal_sum hR Finset.univ _ fun k _ => isNullModIdeal_add hR (isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.holT k j)) (hχ k l))
      (isNullModIdeal_const_mul hR (memLocalization_ik_of_holomorphic (H.S.holT k l)) (hχ j k))))

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
