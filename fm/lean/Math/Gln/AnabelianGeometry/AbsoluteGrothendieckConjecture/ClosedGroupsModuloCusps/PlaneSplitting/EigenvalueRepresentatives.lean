import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.WedgeEigenvectors

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}

omit [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] in
theorem exists_finset_eqv_representatives {b : (Fin h → ℤ_[p]) → CC} (hb : ∀ a a', b (a + a') = b a + b a') (X0 : Finset CC) (x : CC) :
    ∃ XX : Finset CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv b y y' → y = y') ∧ (∀ y ∈ XX, Eqv b x y → y = x) ∧
      ∀ y ∈ X0, ∃ y' ∈ XX, Eqv b y' y := by
  classical
  have b0 : b 0 = 0 := by simpa using hb 0 0
  have bn : ∀ a, b (-a) = -b a := fun a => by
    have := hb a (-a)
    rw [add_neg_cancel, b0] at this
    linear_combination -this
  let S : Setoid CC := ⟨Eqv b, fun y => ⟨0, by simp [b0]⟩, fun ⟨a, ha⟩ => ⟨-a, by rw [ha, bn]; ring⟩,
    fun ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨a + a', by rw [ha', ha, hb]; ring⟩⟩
  let ρ : Quotient S → CC := fun c => if c = Quotient.mk S x then x else c.out
  have hρ : ∀ c, Quotient.mk S (ρ c) = c := fun c => by
    simp only [ρ]
    split_ifs with hc
    exacts [hc.symm, c.out_eq]
  refine ⟨X0.image fun y => ρ (Quotient.mk S y), ?_, ?_, fun y hy => ⟨_, Finset.mem_image_of_mem _ hy, ?_⟩⟩
  · intro y hy y' hy' he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hy'
    have := Quotient.sound (s := S) he
    rw [hρ, hρ] at this
    rw [this]
  · intro y hy he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    have := Quotient.sound (s := S) he
    rw [hρ] at this
    simp only [ρ, if_pos this.symm]
  · exact Quotient.exact (s := S) (hρ _)

theorem eigenvector_family_with_representatives (hio : ∀ a, ‖io a‖ = ‖a‖) (lin : DiscClassDeformation.Lin io β) (hr : ∀ i, 0 ≤ r i)
    {T : Matrix (Fin R) (Fin R) (PS 1 CC)} {d ρ : Fin R → PS 1 CC} {η : Fin R → Fin R → Fin R → PS 1 CC}
    {XX : Finset CC} {ι : Type} [Fintype ι] (w : ι → Fin R → PS 1 CC) (xs : ι → CC)
    (hw : ∀ j, (∃ y ∈ XX, ∃ a, r 0 * ‖xs j - y - β 0 a‖ < expConvergenceRadius p) ∧ (∀ i, w j i ∈ CharacterSumFunctions β Set.univ r) ∧
      ∑ i, d i * w j i = 0 ∧ wg ρ (fun i => WeightedEulerOperator ![1, 0] (w j i) + (T *ᵥ w j) i -
        (1 + MvPowerSeries.C (xs j) * MvPowerSeries.X 0) * w j i) = 0)
    (hf : ∀ r0 l0 : Fin R, ∃ f : ι → PS 1 CC, (∀ j, f j ∈ CharacterSumFunctions β Set.univ r) ∧
      wg ρ ((MvPowerSeries.X 0 : PS 1 CC) • η r0 l0 - ∑ j, f j • w j) = 0) : Fam p β r T d ρ η XX := by
  have hβ := beta_add_of_lin io lin
  have hL := W71.Fn.fn_padic io hio
  have bn : ∀ i a, β i (-a) = -β i a := fun i a => by
    have := hβ i a (-a)
    rw [add_neg_cancel, additiveForm_apply_zero hβ] at this
    linear_combination -this
  choose y hy a ha using fun j => (hw j).1
  have e := (Fintype.equivFin ι).symm
  let v : ι → Fin 2 → CC := fun j => ![xs j - y j, β 1 (a j)]
  have mul : ∀ {f g : PS 1 CC}, f ∈ CharacterSumFunctions β Set.univ r → g ∈ CharacterSumFunctions β Set.univ r → f * g ∈ CharacterSumFunctions β Set.univ r :=
    fun hf hg => mul_mem_characterSumFunctions hr hβ (fun _ _ _ _ => Set.mem_univ _) hf hg
  have mem : ∀ (c : CC) (a : Fin h → ℤ_[p]), r 0 * ‖c - β 0 a‖ < expConvergenceRadius p →
      (ex ![c, β 1 a] : PS 1 CC) ∈ CharacterSumFunctions β Set.univ r := fun c a hc => by
    have : (ex ![c, β 1 a] : PS 1 CC) = br β a * ex ![c - β 0 a, 0] := by
      rw [br, ← expSeries_add]; congr 1; funext i; fin_cases i <;> simp
    rw [this]
    refine character_mul_mem_characterSumFunctions (Set.mem_univ _) (gaussLe_expSeries_one hL hr fun i => ?_)
    fin_cases i
    · exact hc
    · simpa using (show 0 < expConvergenceRadius p from AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p))
  have m1 : ∀ j, (ex (v j) : PS 1 CC) ∈ CharacterSumFunctions β Set.univ r := fun j => mem _ _ (ha j)
  have m2 : ∀ j, (ex (-v j) : PS 1 CC) ∈ CharacterSumFunctions β Set.univ r := fun j => by
    have := mem (-(xs j - y j)) (-a j) (by
      rw [bn, ← norm_neg, show -(-(xs j - y j) - -β 0 (a j)) = xs j - y j - β 0 (a j) by ring]; exact ha j)
    convert this using 2
    funext i; fin_cases i <;> simp [v, bn]
  have inv : ∀ j, (ex (v j) : PS 1 CC) * ex (-v j) = 1 := fun j => by rw [← expSeries_add, add_neg_cancel, expSeries_zero₂]
  refine ⟨_, fun j => (ex (-v (e j)) : PS 1 CC) • w (e j), fun j => y (e j),
    fun j => ⟨hy _, fun i => mul (m2 _) ((hw _).2.1 i), ?_, ?_⟩, fun r0 l0 => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (d _), ← Finset.mul_sum, (hw _).2.2.1, mul_zero]
  · funext q
    have h1 := congrFun (hw (e j)).2.2.2 q
    have h2 : WeightedEulerOperator ![1, 0] (ex (-v (e j)) : PS 1 CC) = -((MvPowerSeries.C (xs (e j)) - MvPowerSeries.C (y (e j))) *
        MvPowerSeries.X 0) * ex (-v (e j)) := by
      rw [euler_exponential]; congr 1
      simp [v, Fin.sum_univ_succ]
    simp only [wg, Pi.zero_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, seriesEuler_mul, h2] at h1 ⊢
    linear_combination ex (-v (e j)) * h1
  · obtain ⟨f, f1, f2⟩ := hf r0 l0
    refine ⟨fun j => f (e j) * ex (v (e j)), fun j => mul (f1 _) (m1 _), ?_⟩
    rw [← f2, ← e.sum_comp]
    simp only [smul_smul, mul_assoc, inv, mul_one]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
