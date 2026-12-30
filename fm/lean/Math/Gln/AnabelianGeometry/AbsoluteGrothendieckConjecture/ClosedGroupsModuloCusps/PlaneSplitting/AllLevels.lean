import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.PlaneData

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
open AbsoluteGrothendieck.L0 (onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField)
open AbsoluteGrothendieck.TransportRankOne (res iA)
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}

theorem secondVariableConstantCoeff_bracket (a : Fin h → ℤ_[p]) : lg0 (br β a : PS 1 CC) = es (β 0 a) := by
  rw [← secondVariableCoeff_zero, br, secondVariableCoeff_exp]; simp

theorem es_sub_one_ne_zero {y : CC} (hy : y ≠ 0) : es y - 1 ≠ 0 := fun h0 => hy (by
  simpa [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one] using
    congrArg (PowerSeries.coeff 1) h0)

omit [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] in
theorem dominated_scaled_radius (hd : Dom p β r) (t : ℤ) : Dom p β (pr p t r) := fun a => by
  simp only [pr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd a) (by positivity)
end

variable {p : ℕ} [Fact p.Prime] {h R n : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin 1 → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]} {g : ℕ} {G : GaussField₂ p g}
  {β : Fin 2 → (Fin h → ℤ_[p]) → G.CC}

theorem exists_wedge_eigenvalue_near_pair_sum (hLn : GaussLineGradedMatrixExists p) (H : IsCuspSplittingData p n act N U T δ ρ lam) (hT : H.dat.Tan G.io β ![1, 0])
    {c : Fin g → Fin h → ℂ_[p]} (c0 : c ≠ 0) (cw : ∀ k, WtF p act 1 (c k))
    (ci : LinearIndependent ℂ_[p] fun k : {k : Fin g // c k ≠ 0} => c k)
    (hβ : ∀ a, β 0 a = ∑ k, G.θ k * G.io (form (c k) a)) (h0 : ∀ f, lg0 (onL G.io β f) = onS G.io (β 0) f)
    {k : Fin R} (hk : β 0 (δ k) ≠ 0) : ∃ x : Fin R → G.CC, ∀ (r : Fin 2 → ℝ) (y : G.CC)
      (ε : Fin R → Fin R → PS 1 G.CC), Gen β r → ε ≠ 0 → (∀ i j, ε i j ∈ CharacterSumFunctions β Set.univ r) →
      lgK (fun i => br β (δ i) - 1) (fun i => onL G.io β (zA p (ρ 0 i))) ε →
      (∀ i j, WeightedEulerOperator ![1, 0] (ε i j) + lgA (T.map (onL G.io β)) (onL G.io β (OpenSubgroupModule.lg p lam) - 2) ε i j =
        MvPowerSeries.C y * MvPowerSeries.X 0 * ε i j) →
      ∃ i j a, r 0 * ‖y - (x i + x j) - β 0 a‖ ≤ expConvergenceRadius p := by
  have lin : DiscClassDeformation.Lin G.io β := fun i => (hT.2.2 i).2.1
  obtain ⟨T', -, g1, g2, -, -, x, w, -, hE, -⟩ :=
    hLn h R 1 n act N U T δ ρ lam H g G c (β 0) 1 c0 cw ci (funext hβ) torsion_exists_one_pow_prime_pow_eq_one
  have hres : ∀ f, res p G.io (β 0) 1 f = lg0 (onL G.io β f) := fun f => by rw [h0, res, shift_one_eq_id, id]
  have e1 : T.map (res p G.io (β 0) 1) = (T.map (onL G.io β)).map lg0 := by ext1 i j; exact hres _
  have e2 : dL G.io (β 0) 1 δ = fun i => lg0 (br β (δ i) - 1) := by
    funext i
    rw [dL, hres, iA_eq_zA, onL_th G.io β lin, map_sub, map_one]; rfl
  have e3 : cuspVectorOnLine G.io (β 0) 1 ρ 0 = fun i => lg0 (onL G.io β (zA p (ρ 0 i))) := by
    funext i
    rw [cuspVectorOnLine, hres, iA_eq_zA]
  rw [e1] at g1 g2
  rw [e2] at g2
  refine ⟨x, fun r y ε hG => exists_wedge_eigenvalue_near_of_leading_term hT.1 lin hG ?_ ?_ (fun v hv => ?_) ?_ hE.2.1 hE.1.2.2.1⟩
  · have : ∑ j, G.io (lam j) * β 0 (Pi.single j 1) = 0 := by
      have h1 : ∀ l, β 0 (Pi.single l 1) = ∑ j, G.io (N l j) * β 0 (Pi.single j 1) := fun l => by
        have := ((hT.2.2 0).2.2 l).symm
        simp only [Matrix.cons_val_zero, Int.cast_one, one_mul] at this
        exact this
      rw [Finset.sum_congr rfl fun l _ => by rw [h1 l, Finset.mul_sum], Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrArg G.io (congrFun H.lam_N j)
      simp only [vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at this
      simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
    rw [OpenSubgroupModule.lg, leafRestriction_sum_log, Fin.sum_univ_two, this]
    simp [lg0, ConstantClassPlane.Rho.twoVariableSeriesEquivPlane_spec.2.2.2, ConstantClassPlane.restrictYZero]
  · intro hz
    obtain ⟨u, hu⟩ := exists_sum_mul_cusp_eq_bracket_sub_one H lin k
    have := congrArg lg0 hu
    simp only [map_sum, map_mul, congrFun hz _, Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_sub, map_one,
      secondVariableConstantCoeff_bracket] at this
    exact es_sub_one_ne_zero hk this.symm
  · obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 v hv)
    exact ⟨e 0, by rw [← he, ← e3]; simp⟩
  · exact g1 _ ⟨1, one_ne_zero, by rw [one_smul, ← e3]; exact Submodule.subset_span ⟨0, rfl⟩⟩

theorem eigenvector_families_all_levels_of_ne_zero (hS : SkewMatrixWedgeFactorization p) (hP : Pole_Cut p) (hA : PlaneSmallPolynomialBound p) (hE : HolomorphicEigenvectorExpansion p) (hD : Diag_Cut p)
    (hLn : GaussLineGradedMatrixExists p) (H : IsCuspSplittingData p n act N U T δ ρ lam) {e : ℕ} {c : Fin g → Fin h → ℂ_[p]} {b : Fin e → Fin h → ℂ_[p]}
    {υ : Fin e → G.CC} (c0 : c ≠ 0) (cw : ∀ k, WtF p act 1 (c k)) (bw : ∀ l, WtF p act 0 (b l))
    (ci : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b))
    (hβ : ∀ a, β 0 a = ∑ k, G.θ k * G.io (form (c k) a)) (hγ : ∀ a, β 1 a = ∑ l, υ l * G.io (form (b l) a))
    (γ0 : β 1 ≠ 0) (low : ∃ c0 : ℝ, 0 < c0 ∧ ∀ a, c0 * ‖a‖ ≤ ‖β 0 a‖)
    (h0 : ∀ f, lg0 (onL G.io β f) = onS G.io (β 0) f)
    (hρ : ∀ i, WeightedEulerOperator ![1, 0] (onL G.io β (zA p (ρ 0 i))) + ∑ l, onL G.io β (T i l) * onL G.io β (zA p (ρ 0 l)) =
      onL G.io β (zA p (ρ 0 i))) (hc : ∀ i, MvPowerSeries.constantCoeff (ρ 0 i) = 0)
    (hne : ∑ i, β 0 (δ i) * MvPowerSeries.coeff (Finsupp.single 1 1) (onL G.io β (zA p (ρ 0 i))) ≠ 0)
    {r : Fin 2 → ℝ} (hG : GenericAtAllScales β r) (hd : Dom p β r) (x : G.CC) :
    ∃ XX : Finset G.CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv (β 0) y y' → y = y') ∧ (∀ y ∈ XX, Eqv (β 0) x y → y = x) ∧
      ∀ m : ℕ, Fam p β (pr p m r) (T.map (onL G.io β) + Matrix.diagonal fun _ => onL G.io β (OpenSubgroupModule.lg p lam))
        (fun i => br β (δ i) - 1) (fun i => onL G.io β (zA p (ρ 0 i)))
        (fun r0 l0 i => onL G.io β (zA p (kos p δ r0 l0 i))) XX := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  replace hk := left_ne_zero_of_mul hk
  have β0 : β 0 ≠ 0 := fun hz => hk (by rw [hz]; rfl)
  have t0 := sum_forms_of_same_weight N 1 G.θ c (fun k => H.sen 1 _ (cw k)) _ hβ
  have t1 := sum_forms_of_same_weight N 0 υ b (fun k => H.sen 0 _ (bw k)) _ hγ
  have hT : H.dat.Tan G.io β ![1, 0] := ⟨G.io_norm, rfl, Fin.forall_fin_two.2 ⟨⟨β0, t0⟩, ⟨γ0, t1⟩⟩⟩
  have lin : DiscClassDeformation.Lin G.io β := fun i => (hT.2.2 i).2.1
  have add := beta_add_of_lin G.io lin
  have ind : LinearIndependent G.CC β := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have h1 : ∀ a, t 0 * β 0 a + t 1 * β 1 a = 0 := fun a => by simpa using congrFun ht a
    have h2 : ∀ l, t 0 * β 0 (Pi.single l 1) = 0 := fun l => by
      have : ∑ j, G.io (N l j) * (t 0 * β 0 (Pi.single j 1) + t 1 * β 1 (Pi.single j 1)) = 0 := by simp [h1]
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (G.io _), ← Finset.mul_sum, t0.2, t1.2] at this
      simpa using this
    have h3 : t 0 = 0 := by
      by_contra hn
      exact hk (by rw [t0.1]; exact Finset.sum_eq_zero fun l _ => by rw [(mul_eq_zero.1 (h2 l)).resolve_left hn, mul_zero])
    obtain ⟨a, ha⟩ := Function.ne_iff.1 γ0
    exact Fin.forall_fin_two.2 ⟨h3, (mul_eq_zero.1 (by simpa [h3] using h1 a)).resolve_right ha⟩
  obtain ⟨x0, hx⟩ := exists_wedge_eigenvalue_near_pair_sum hLn H hT c0 cw (ci.comp Sum.inl Sum.inl_injective) hβ h0 hk
  obtain ⟨XX, x1, x2, x3⟩ := exists_finset_eqv_representatives (add 0) (Finset.univ.image fun q : Fin R × Fin R => x0 q.1 + x0 q.2) x
  replace x3 : ∀ i j, ∃ y ∈ XX, Eqv (β 0) y (x0 i + x0 j) :=
    fun i j => x3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  refine ⟨XX, x1, x2, fun m => ?_⟩
  have G0 := hG m
  have G1 := hG (m + 1)
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have om : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p)
  have hpr : ∀ i, pr p (m + 1) r i = p * pr p m r i := fun i => by
    simp only [pr]; rw [zpow_add_one₀ (by positivity)]; ring
  have hle : ∀ i, pr p m r i ≤ pr p (m + 1) r i := fun i => by
    rw [hpr]; exact le_mul_of_one_le_left (G0 i).1.le p1.le
  have r0 := (G1 0).1
  obtain ⟨Γ, r1, a1, a2, a3, a4⟩ := hA h R n act N U T δ ρ lam H g e G c b υ β c0 cw bw ci hβ hγ γ0 low
    (expConvergenceRadius p / (2 * pr p (m + 1) r 0)) (max (pr p (m + 1) r 0) (pr p (m + 1) r 1)) (by positivity)
  have mem : ∀ f : padicIntMvPowerSeries p h, onL G.io β (zA p f) ∈ CharacterSumFunctions β Set.univ (pr p (m + 1) r) :=
    fun f => leafRestriction_mem_characterSumFunctions hT.1 lin (fun i => (G1 i).1) (zA_mem_H f)
  refine eigenvector_family_at_one_level hT.1 lin (m0_Gen_nn G0) hle (fun i => (x3 i i).imp fun _ hy => hy.1) hρ
    (fun y ε e0 e1 e2 e3 => ?_) (fun ε e1 e2 => ?_) fun r0 l0 => plane_data_of_polynomial_bound hE hD hP H hT G1 a2 (dominated_scaled_radius hd _) a3
      (Fin.forall_fin_two.2 ⟨(le_max_left _ _).trans (a1 0), (le_max_right _ _).trans (a1 1)⟩) (by positivity)
      (by field_simp; linarith) hρ r0 l0 (a4 r0 l0)
  · obtain ⟨i, j, a, ha⟩ := hx _ y ε G1 e0 e1 e2 e3
    obtain ⟨y0, hy, a', ha'⟩ := x3 i j
    refine ⟨y0, hy, a' + a, ?_⟩
    rw [hpr, ha', mul_assoc] at ha
    rw [add, show y - y0 - (β 0 a' + β 0 a) = y - (y0 + β 0 a') - β 0 a by ring]
    by_contra hn
    nlinarith
  · refine hS G.CC G.io h R β _ δ _ ε ⟨hT.1, fun i => ⟨(hT.2.2 i).1, lin i⟩⟩ ind G1 (dominated_scaled_radius hd _) H.δ_span
      (fun i => mem _) (sum_br_sub_one_mul_onL_eq_zero lin (H.d_ρ 0)) (fun k => ?_) (fun i => ?_) hne
      (fun i j => ⟨e1 i j, eq_neg_of_add_eq_zero_left (e2.1 i j)⟩) e2.2.1 e2.2.2
    · obtain ⟨u, hu⟩ := exists_sum_mul_cusp_eq_bracket_sub_one H lin k
      exact ⟨_, fun i => mem _, hu⟩
    · rw [onL_constantCoeff, MvPowerSeries.constantCoeff_map, hc, map_zero, map_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
