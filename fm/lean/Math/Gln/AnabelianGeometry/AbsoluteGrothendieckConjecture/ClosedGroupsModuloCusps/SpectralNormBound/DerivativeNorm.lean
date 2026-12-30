import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinatesAndNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.OneVariableSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem bd_star (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r) :
    ∃ β' : Fin 2 → (Fin h → ℤ_[p]) → CC, Lin io β' ∧ β' 0 = β 0 ∧ GenericAtAllScales β' r ∧ ∀ i x, ∃ a, β i x = β' i a := by
  by_cases h1 : β 1 = 0
  · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    obtain ⟨a0, ⟨t0, ht0⟩, -⟩ := hG 0 0
    obtain ⟨a1, ⟨t1, ht1⟩, -⟩ := hG 0 1
    simp only [pr, zpow_zero, one_mul] at a0 a1 ht0 ht1
    have e0 : t0 ≠ 0 := norm_pos_iff.1 (ht0 ▸ a0)
    have e1 : t1 ≠ 0 := norm_pos_iff.1 (ht1 ▸ a1)
    refine ⟨![β 0, fun a => t0 / t1 * β 0 a], ⟨hio, Fin.forall_fin_two.2 ⟨⟨h0, hl 0⟩, fun e => h0 ?_, fun a => ?_⟩⟩,
      rfl, fun t => Fin.forall_fin_two.2 ⟨hG t 0, (hG t 1).1, (hG t 1).2.1, fun a => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun x => ⟨x, rfl⟩, fun x => ⟨0, ?_⟩⟩⟩
    · funext a
      have := congrFun e a
      simpa [e0, e1] using this
    · show t0 / t1 * β 0 a = ∑ l, _ * (t0 / t1 * β 0 _)
      rw [hl 0 a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    · have := (hG t 0).2.2 a
      show (p : ℝ) ^ t * r 1 * ‖t0 / t1 * β 0 a‖ ≠ _
      rw [norm_mul, norm_div, ht0, ht1, show (p : ℝ) ^ t * r 1 * (r 0 / r 1 * ‖β 0 a‖) =
        (p : ℝ) ^ t * r 0 * ‖β 0 a‖ by field_simp]
      exact this
    · show β 1 x = t0 / t1 * β 0 0
      rw [h1, additiveForm_apply_zero (beta_add_of_lin io hl)]; simp
  · exact ⟨β, ⟨hio, Fin.forall_fin_two.2 ⟨⟨h0, hl 0⟩, h1, hl 1⟩⟩, rfl, hG, fun i x => ⟨x, rfl⟩⟩

theorem exists_norm_common_to_sublattices (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r) (t : ℤ) :
    ∃ ν, IsMultiplicativeSpectralNorm β (pr p t r) ν ∧ ∀ u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p], IsMultiplicativeSpectralNorm (fun i a => β i (u a)) (pr p t r) ν := by
  obtain ⟨β', hL, -, hG', hb⟩ := bd_star hio hl h0 hG
  obtain ⟨Q⟩ := productCoordinatesExist_holds₂ p CC io 1 h β' hL
  exact ⟨Q.nu _, isMultiplicativeSpectralNorm_nu_sublattice Q hL (hG' t) hb, fun u => isMultiplicativeSpectralNorm_nu_sublattice Q hL (hG' t) fun i x => hb i _⟩

theorem exists_level_pderiv_norm_bound (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r) {B : ℝ}
    (hB : ∀ a, ‖β 0 a‖ ≤ B) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ ν, IsMultiplicativeSpectralNorm β (pr p n r) ν →
      ∀ f ∈ CharacterSumFunctions β Set.univ (pr p n r), pderiv (R := CC) 0 f ∈ CharacterSumFunctions β Set.univ (pr p n r) →
        ν (pderiv (R := CC) 0 f) ≤ 2 * p * B * ν f := by
  obtain ⟨β', hL, e0, hG', hb⟩ := bd_star hio hl h0 hG
  obtain ⟨Q⟩ := productCoordinatesExist_holds₂ p CC io 1 h β' hL
  obtain ⟨r0, hr0⟩ := Q.ρ_one 0 (1 / 2) (by norm_num)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have a0 : 0 < r 0 := by simpa [pr] using (hG 0 0).1
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (r0 / r 0) hp
  refine ⟨n0, fun n hn ν hν f hf hf' => ?_⟩
  have hr : ∀ i, 0 ≤ pr p n r i := fun i => (hG n i).1.le
  have hN := isMultiplicativeSpectralNorm_nu_sublattice Q hL (hG' n) hb
  have hu := multiplicativeSpectralNorm_unique hr (beta_add_of_lin io hl) hN hν
  rw [hu f hf, hu _ hf']
  have hρ : 1 / 2 ≤ Q.ρ 0 (pr p n r 0) := hr0 _ (hG' n 0) (by
    rw [div_lt_iff₀ a0] at hn0
    simp only [pr, zpow_natCast]
    exact hn0.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp.le hn) a0.le))
  have hρ0 : ∀ i, 0 ≤ Q.ρ i (pr p n r i) := fun i => (nu_rho_pos Q (hG' n) i).le
  have hfl : f ∈ HolomorphicFunctions β' (pr p n r) := hf.elim fun K hK => ⟨K, HLe_of_DLe_sublattice hr hb hK⟩
  have e : sb Q.l (pderiv (R := CC) 0 f) = pderiv (R := CC) 0 (sb Q.l f) * inV 0 (Q.dd 0) := by
    rw [pderiv_coordSubst Q.l_zero, mul_assoc, ← inVariable_mul₂, mul_comm _ (Q.dd 0), Q.invDerivMul, ← map_one PowerSeries.C,
      inVariable_C, map_one, mul_one]
  have h1 := Le_pderiv hρ0 0 (nu_rho_pos Q (hG' n) 0) (nu_Le_gauss (nu_restr Q (hG' n) hfl))
  have h2 : HasGaussNormLe (fun i => Q.ρ i (pr p n r i)) (inV 0 (Q.dd 0)) (p * B) :=
    CoordinateChange₂.Le_inVariable_of_boundedOnClosedDisc (CoordinateChange₂.boundedOnClosedDisc_of_coeff_le (hρ0 0) (Q.ρ_pos 0 _ (hG' n 0)).2.1 fun k =>
      (Q.invDerivLe 0 k).trans (Q.l_big 0 B (e0 ▸ hB)))
  have h3 := nu_gauss_le hρ0 (gaussLe_mul hρ0 h1 h2)
  rw [← e] at h3
  refine h3.trans ?_
  have h4 : 0 ≤ Q.nu (pr p n r) f := nu_nonneg Q f
  have h5 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  change Q.nu (pr p n r) f / Q.ρ 0 (pr p n r 0) * (p * B) ≤ _
  have h6 : Q.nu (pr p n r) f / Q.ρ 0 (pr p n r 0) ≤ 2 * Q.nu (pr p n r) f := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ 2 * Q.nu (pr p n r) f * (p * B) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

omit [CompleteSpace CC] [IsAlgClosed CC] in
theorem pderiv_mem_holomorphic_plane (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 < r i) {f : PS 1 CC}
    (hf : f ∈ CharacterSumFunctions β Set.univ r) : pderiv (R := CC) 0 f ∈ CharacterSumFunctions β Set.univ r := by
  obtain ⟨K, T, g, -, rfl, hg⟩ := hf
  have hr' := fun i => (hr i).le
  rw [map_sum]
  refine (characterSumSubring₂ hr' hβ ⊤).sum_mem fun a ha => ?_
  rw [Derivation.leibniz, br, pderiv_expSeries, smul_eq_mul, smul_eq_mul]
  refine (characterSumSubring₂ hr' hβ ⊤).add_mem ⟨_, DLe_bracket_mul (Set.mem_univ a) (Le_pderiv hr' 0 (hr 0) (hg a ha))⟩ ?_
  rw [mul_left_comm, mul_comm (g a)]
  exact (characterSumSubring₂ hr' hβ ⊤).mul_mem (C_mem_characterSumFunctions₂ (additiveForm_apply_zero hβ) (Set.mem_univ _) _)
    ⟨_, DLe_bracket_mul (Set.mem_univ a) (hg a ha)⟩

omit [CompleteSpace CC] [IsAlgClosed CC] [IsUltrametricDist CC] [CharZero CC] in
theorem euler_one_zero_eq_X_mul_pderiv (f : PS 1 CC) : WeightedEulerOperator ![1, 0] f = X 0 * pderiv (R := CC) 0 f := by
  classical
  ext I
  rw [coeff_seriesEuler, X_def, coeff_monomial_mul]
  split_ifs with hI
  · rw [coeff_pderiv, tsub_add_cancel_of_le hI]
    have : 1 ≤ I 0 := by simpa using hI 0
    simp [Fin.sum_univ_two, Nat.cast_sub this, mul_comm]
  · have : I 0 = 0 := by
      by_contra hh
      exact hI (Finsupp.single_le_iff.2 (by omega))
    simp [Fin.sum_univ_two, this]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
