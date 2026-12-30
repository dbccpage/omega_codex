import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.EigenvectorExpansion.DiscProjectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.EigenvectorExpansion.ExponentialSeriesInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGenerationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter
  Topology Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] [CompleteSpace CC] {m h k k' : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem exists_eq_sum_holomorphic_smul (G : Rg β r) {μ K : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K) (hom : μ * r 0 < expConvergenceRadius p)
    (A : Matrix (Fin k) (Fin k) (PS m CC)) (L : Matrix (Fin k') (Fin k) (PS m CC)) (γ : CC)
    {u : ℕ → Fin k → PS m CC} (hu : ∀ j i, X 0 * u (j + 1) i = shiftedEulerConnection A γ (u j) i) (hL : ∀ j, L *ᵥ u j = 0)
    (hb : ∀ j i, HLe β r (u j i) (K * μ ^ j)) {q : ℕ} {e : Fin q → Fin k → PS m CC} {C0 : ℝ} (hC : 0 ≤ C0)
    (he : ∀ w : Fin k → PS m CC, L *ᵥ w = 0 → shiftedEulerConnection A γ w = 0 → ∀ K : ℝ, 0 ≤ K → (∀ i, HLe β r (w i) K) →
      ∃ a : Fin q → PS m CC, (∀ j, HLe β r (a j) (C0 * K)) ∧ w = ∑ j, a j • e j) :
    ∃ a : Fin q → PS m CC, (∀ j, a j ∈ HolomorphicFunctions β r) ∧ u 0 = ∑ j, a j • e j := by
  have hKj : ∀ j, 0 ≤ K * μ ^ j := fun j => mul_nonneg hK (pow_pos hμ j).le
  choose w hw hws using fun j i => exists_holomorphic_hasSum_exp_series G hμ (hKj j) hom (-1 : CC) (by simp) (fun n => u (j + n) i)
    fun n => by rw [mul_assoc, ← pow_add]; exact hb _ i
  have hv : ∀ j, HasSum (fun n : ℕ => (C ((-1) ^ n / (n.factorial : CC)) * X 0 ^ n : PS m CC) • u (j + n)) (w j) :=
    fun j => Pi.hasSum.mpr fun i => by simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hws j i
  choose a ha hae using fun j => he (w j) (mulVec_eq_zero_of_hasSum_smul L (u := fun n => u (j + n)) (fun n => hL _) (hv j))
    (shiftedEulerConnection_eq_zero_of_hasSum A γ (u := fun n => u (j + n)) (fun n i => hu (j + n) i) (hv j)) _ (hKj j) (hw j)
  choose b hb1 hb2 using fun l => exists_holomorphic_hasSum_exp_series G hμ (mul_nonneg hC hK) hom (1 : CC) norm_one (fun j => a j l)
    fun j => by rw [mul_assoc]; exact ha j l
  refine ⟨b, fun l => ⟨_, hb1 l⟩, funext fun i => ?_⟩
  have h1 := hasSum_exp_series_inversion (y := fun n => u n i) (w := fun j => w j i) fun j => hws j i
  have h2 := hasSum_sum (s := Finset.univ) fun l _ => (hb2 l).mul_right (e l i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine h1.unique (h2.congr_fun fun j => ?_)
  rw [hae j]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def polynomialCombination (v : ℕ → Fin k → PS m CC) : Polynomial CC →ₗ[CC] (Fin k → PS m CC) :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton CC _ (v j)

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem V_mon (v : ℕ → Fin k → PS m CC) (n : ℕ) (c : CC) :
    polynomialCombination v (Polynomial.monomial n c) = (C c : PS m CC) • v n := by
  rw [polynomialCombination, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  funext i
  simp [smul_eq_C_mul]

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem polynomialCombination_apply (v : ℕ → Fin k → PS m CC) (P : Polynomial CC) (i : Fin k) :
    polynomialCombination v P i = P.sum fun j a => C a * v j i := by
  simp [polynomialCombination, Polynomial.lsum_apply, Polynomial.sum, Finset.sum_apply, smul_eq_C_mul]

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem mulVec_polynomialCombination_eq_zero (L : Matrix (Fin k') (Fin k) (PS m CC)) {v : ℕ → Fin k → PS m CC} (hL : ∀ j, L *ᵥ v j = 0)
    (P : Polynomial CC) : L *ᵥ polynomialCombination v P = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, mulVec_add, hP, hQ, add_zero]
  | monomial n c => rw [V_mon, mulVec_smul, hL, smul_zero]

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem X_mul_polynomialCombination_X_sub_C_mul (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ : CC) {v : ℕ → Fin k → PS m CC}
    (hv : ∀ j i, X 0 * v (j + 1) i = WeightedEulerOperator (Fin.cons 1 0) (v j i) + (A *ᵥ v j) i) (P : Polynomial CC) (i : Fin k) :
    X 0 * polynomialCombination v ((Polynomial.X - Polynomial.C γ) * P) i = shiftedEulerConnection A γ (polynomialCombination v P) i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, mul_add, hP, hQ]
  | monomial n c =>
    rw [sub_mul, Polynomial.X_mul_monomial, Polynomial.C_mul_monomial, map_sub, V_mon, V_mon, V_mon]
    simp only [shiftedEulerConnection_apply, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, seriesEuler_C_mul, map_mul]
    linear_combination C c * hv n i
end

theorem eigenvectorExpansionOfFiniteGeneration_holds (p : ℕ) [Fact p.Prime] : EigenvectorExpansionOfFiniteGeneration p := by
  classical
  intro hFg CC _ _ _ _ _ io m h k k' β r r1 μ K Γ A L v hm hLin hG hG1 hrr hμ hom _ _ hv hL hP
  have G := BoundedConnection.rg_of_lin_of_gen hLin hG
  have G1 := BoundedConnection.rg_of_lin_of_gen hLin hG1
  obtain ⟨Γ0, hsub, hF, hnear⟩ := exists_separated_subset_covering hμ Γ
  have hK : 0 < max K 1 := lt_max_of_lt_right one_pos
  obtain ⟨e, u, hu, hsum⟩ := exists_disc_components_tendsto_sum_eq G1 hμ hF hK (polynomialCombination v) fun P B hB hPB i => by
    rw [polynomialCombination_apply]
    refine HLe_mono (hP P B hB ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).mpr fun γ hγ => ?_) i)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    obtain ⟨γ', h1, h2⟩ := hnear γ hγ
    exact discGaussNorm_le_of_norm_sub_le hμ _ _ h2 P hB (hPB γ' h1)
  choose q ε C0 hC hε hgen using fun γ => hFg CC io m h k k' β r γ A L _ hm hLin hG rfl
  have key : ∀ γ : Γ0, ∃ a : Fin (q γ) → PS m CC, (∀ j, a j ∈ HolomorphicFunctions β r) ∧ u γ 0 = ∑ j, a j • ε γ j := fun γ => by
    refine exists_eq_sum_holomorphic_smul G hμ hK.le hom A L γ (fun j i => ?_) (fun j => ?_)
      (fun j i => HLe_mono_r (additiveBoundedGenericRadii_forall_nonneg G) hrr ((hu γ γ.2 j).2 i)) (hC γ) fun w h1 h2 K' hK' hw =>
      hgen γ w ⟨fun i => ⟨_, hw i⟩, h1, fun i => sub_eq_zero.mp (congrFun h2 i)⟩ K' hK' hw
    · have h1 := (tendsto_pi_nhds.mp (hu γ γ.2 (j + 1)).1 i).const_mul (X 0)
      have h2 := tendsto_pi_nhds.mp (((continuous_shiftedEulerConnection A γ).tendsto _).comp (hu γ γ.2 j).1) i
      refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
      rw [pow_succ', mul_assoc, X_mul_polynomialCombination_X_sub_C_mul A γ hv]
      rfl
    · have h2 := ((continuous_mulVec_series L).tendsto _).comp (hu γ γ.2 j).1
      simp only [Function.comp_def, mulVec_polynomialCombination_eq_zero L hL] at h2
      exact tendsto_nhds_unique h2 tendsto_const_nhds
  choose a ha hae using key
  let φ := (Fintype.equivFin (Σ γ : Γ0, Fin (q γ))).symm
  refine ⟨_, fun j => ε (φ j).1 (φ j).2, fun j => (φ j).1, fun j => a (φ j).1 (φ j).2,
    fun j => ⟨hsub (φ j).1.2, ha _ _, hε _ _⟩, ?_⟩
  rw [φ.sum_comp fun x => a x.1 x.2 • ε x.1 x.2, Fintype.sum_sigma]
  simp only [← hae]
  rw [Finset.sum_coe_sort Γ0 fun γ => u γ 0, ← hsum, ← Polynomial.monomial_zero_one, V_mon, map_one, one_smul]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
