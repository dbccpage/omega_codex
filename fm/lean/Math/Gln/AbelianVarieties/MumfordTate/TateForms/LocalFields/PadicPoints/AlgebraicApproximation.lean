import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.NumberFieldValues
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.AlgebraicDensity

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

theorem norm_eval_sub_constantCoeff_le {w : Fin n → ℂ_[p]} (hw : ∀ i, ‖w i‖ < 1) {F} (hF : F ∈ IntS p n) :
    ‖evS w F - MvPowerSeries.constantCoeff F‖ ≤ ‖w‖ := by
  classical
  rw [evS, ((polynomialGrowth_of_mem_integralSeries hF).summable hw).tsum_eq_add_tsum_ite 0]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg w) fun d => ?_
  split_ifs with hd
  · simp
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by by_contra! h; exact hd (Finsupp.ext h)
  rw [norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have a1 : ‖w j ^ d j‖ ≤ ‖w‖ := by
    rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (hw j).le hj).trans (norm_le_pi_norm w j)
  have a2 : ∏ i ∈ Finset.univ.erase j, ‖w i ^ d i‖ ≤ 1 := by
    rw [← norm_prod]
    exact Finset.prod_induction _ (‖·‖ ≤ 1) (fun a b ha hb => by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb) (by simp)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i).le
  exact (mul_le_of_le_one_left (by positivity) (hF d)).trans ((mul_le_of_le_one_right (norm_nonneg _) a2).trans a1)

theorem isClosed_of_finiteDimensional_padic [FiniteDimensional ℚ_[p] k] : IsClosed (k : Set ℂ_[p]) := by
  haveI : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule k.toSubalgebra) := ‹FiniteDimensional ℚ_[p] k›
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule k.toSubalgebra)

theorem exists_algebraic_approximation_coeff (h : Std Φ K l) (X : Tow Φ K N) (B : X.Frame t s) [FiniteDimensional ℚ_[p] k] {io φ} (c : ExtendsOnConstants X io φ) (i : ∀ f, PadicSubfieldElementCondition k (φ f)) (h0 : φ B.h ≠ 0)
    {U : Type} [Finite U] {T : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p]} (hT : ExtendsTaylorMap X io φ T) (b : ∀ u β, MvPowerSeries.coeff β (T (.X u)) ∈ k)
    (E : Set (MvPolynomial U (TowerCoordinateSubring X) × (Fin n →₀ ℕ))) (hE : E.Finite) {ε : ℝ} (e : 0 < ε) :
    ∃ (L : IntermediateField ℚ ℂ_[p]) (φ' : X.S →+* ℂ_[p]) (T' : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p]), FiniteDimensional ℚ L ∧ (∀ x ∈ L, x ∈ k) ∧
      (∀ r, io r ∈ L) ∧ ExtendsTaylorMap X io φ' T' ∧ (∀ f β, MvPowerSeries.coeff β (T' f) ∈ L) ∧ ∀ y ∈ E, ‖MvPowerSeries.coeff y.2 (T' y.1 - T y.1)‖ ≤ ε := by

  classical
  have hφ : ∀ f, ‖φ f‖ ≤ 1 := fun f => (i f).2
  have ex : ∀ (m : ℕ) (j : Fin n), ∃ y ∈ k, IsAlgebraic ℚ y ∧ ‖y - φ (X.y j)‖ < 1 / ((m : ℝ) + 2) :=
    fun m j => exists_isAlgebraic_norm_sub_lt₅ (i (X.y j)).1 (by positivity)
  choose x xk xa xn using ex
  have x1 : ∀ m j, ‖x m j - φ (X.y j)‖ < 1 := fun m j => (xn m j).trans_le (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  choose ψ ψ1 ψ2 ψ3 ψ4 using fun m => X.exists_ringHom_residueDisc_point φ h hφ (x m) (x1 m)
  have near : ∀ m f, ‖ψ m f - φ f‖ ≤ 1 / ((m : ℝ) + 2) := by
    intro m f
    have e : ψ m f = evS (fun j => x m j - φ (X.y j)) (X.tay h.fam φ f) := (ψ1 m f).1
    have := norm_eval_sub_constantCoeff_le (w := fun j => x m j - φ (X.y j)) (x1 m) (X.tay_int φ h hφ f)
    rw [Tow.tay_const] at this
    rw [e]
    exact this.trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (xn m j).le)
  have hε : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun m => by positivity) (fun m => one_div_le_one_div_of_le (by positivity) (by linarith))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have tψ : ∀ f, Filter.Tendsto (fun m => ψ m f) Filter.atTop (nhds (φ f)) := fun f =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun m => norm_nonneg _) (fun m => near m f) hε)
  have ψk : ∀ m f, ψ m f ∈ k := fun m f => by
    rw [(ψ1 m f).1, Tow.taylorSumAt]
    exact tsum_mem isClosed_of_finiteDimensional_padic fun β => mul_mem (div_mem (i _).1 (natCast_mem _ _))
      (prod_mem fun j _ => pow_mem (sub_mem (xk m j) (i _).1) _)
  have cψ : ∀ m, ExtendsOnConstants X io (ψ m) := fun m f r e => by
    have hf : f = ⟨cst Φ r, by rw [show cst Φ (r : ℂ) = fun _ => (r : ℂ) from rfl, ← e]; exact f.2⟩ := Subtype.ext e
    rw [hf, ψ3 m]
    exact c _ r rfl
  have ex2 : ∀ (m : ℕ) (u : U) (β : Fin n →₀ ℕ), ∃ y ∈ k, IsAlgebraic ℚ y ∧
      ‖y - MvPowerSeries.coeff β (T (MvPolynomial.X u))‖ < 1 / ((m : ℝ) + 2) :=
    fun m u β => exists_isAlgebraic_norm_sub_lt₅ (b u β) (by positivity)
  choose a ak aa an using ex2
  let Sm : ℕ → Finset (Fin n →₀ ℕ) := fun m => Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => m)
  let W : ℕ → U → MvPowerSeries (Fin n) ℂ_[p] := fun m u β => if β ∈ Sm m then a m u β else 0
  have Wc : ∀ m u β, MvPowerSeries.coeff β (W m u) = if β ∈ Sm m then a m u β else 0 := fun _ _ _ => rfl
  have hS : ∀ β, ∀ᶠ m in Filter.atTop, β ∈ Sm m := fun β => by
    refine Filter.eventually_atTop.2 ⟨∑ j, β j, fun m hm => ?_⟩
    refine Finset.mem_Icc.2 ⟨zero_le, (Finsupp.le_iff _ _).2 fun j _ => ?_⟩
    show β j ≤ m
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (β j)) (Finset.mem_univ j)).trans hm
  have tW : ∀ u β, Filter.Tendsto (fun m => MvPowerSeries.coeff β (W m u)) Filter.atTop
      (nhds (MvPowerSeries.coeff β (T (MvPolynomial.X u)))) := fun u β => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun m => norm_nonneg _) ?_ hε)
    filter_upwards [hS β] with m hm
    rw [Wc, if_pos hm]; exact (an m u β).le
  choose T' hT' hTX using fun m => exists_extendsTaylorMap_X_eq h X (cψ m) (W m)
  have tT : ∀ f β, Filter.Tendsto (fun m => MvPowerSeries.coeff β (T' m f)) Filter.atTop
      (nhds (MvPowerSeries.coeff β (T f))) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      intro β
      obtain ⟨cc, hc, hm⟩ := sk_clear h X a.2
      obtain ⟨g, hg⟩ : ∃ g : X.S, g.1 = (cc : BaseFunction Φ) * a.1 := ⟨⟨_, hm⟩, rfl⟩
      have key : ∀ (ξ : X.S →+* ℂ_[p]) (S : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p]), ExtendsTaylorMap X io ξ S →
          MvPowerSeries.coeff β (S (.C a)) = (cc : ℂ_[p])⁻¹ * (ξ (X.D β g) / (∏ j, (β j).factorial : ℕ)) := by
        intro ξ S hS
        have e1 : S (.C ((cc : TowerCoordinateSubring X) * a)) = X.residueDiscTaylorSeries ξ g := (hS ((cc : TowerCoordinateSubring X) * a)).1 g (by rw [hg]; simp)
        simp only [map_mul, map_natCast] at e1
        have e2 := congrArg (MvPowerSeries.coeff β) e1
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Tow.coeff_residueDiscTaylorSeries] at e2
        rw [← e2, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hc), one_mul]
      rw [key φ T hT, Filter.tendsto_congr fun m => key (ψ m) (T' m) (hT' m)]
      exact ((tψ _).div_const _).const_mul _
    | add f f' hf hf' =>
      intro β
      simp only [map_add]
      exact (hf β).add (hf' β)
    | mul_X f u hf =>
      intro β
      simp only [map_mul, hTX, MvPowerSeries.coeff_mul]
      exact tendsto_finset_sum _ fun d _ => (hf d.1).mul (tW u d.2)
  have ev1 : ∀ᶠ m in Filter.atTop, ∀ y ∈ E, ‖MvPowerSeries.coeff y.2 (T' m y.1 - T y.1)‖ ≤ ε := by
    refine (Filter.eventually_all_finite hE).2 fun y _ => ?_
    have := tendsto_iff_norm_sub_tendsto_zero.1 (tT y.1 y.2)
    filter_upwards [this.eventually (Iic_mem_nhds e)] with m hm
    rw [map_sub]; exact hm
  have ev2 : ∀ᶠ m in Filter.atTop, ψ m B.h ≠ 0 := (tψ B.h).eventually (eventually_ne_nhds h0)
  obtain ⟨m, h1, h2⟩ := (ev1.and ev2).exists
  let A : Set ℂ_[p] := ⋃ u, Set.range fun β => MvPowerSeries.coeff β (W m u)
  have Asub : A ⊆ insert 0 (⋃ u, (a m u) '' (Sm m : Set (Fin n →₀ ℕ))) := by
    intro z hz
    simp only [A, Set.mem_iUnion, Set.mem_range] at hz
    obtain ⟨u, β, rfl⟩ := hz
    rw [Wc]
    split_ifs with hb
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨u, β, hb, rfl⟩)
    · exact Set.mem_insert _ _
  have Afin : A.Finite :=
    ((Set.finite_iUnion fun u => (Sm m).finite_toSet.image (a m u)).insert 0).subset Asub
  have Aint : ∀ z ∈ A, IsIntegral ℚ z ∧ z ∈ k := fun z hz => by
    rcases Asub hz with rfl | hz
    · exact ⟨isIntegral_zero, zero_mem _⟩
    · obtain ⟨u, β, -, rfl⟩ : ∃ u, ∃ β ∈ (Sm m : Set (Fin n →₀ ℕ)), a m u β = z := by
        simpa only [Set.mem_iUnion, Set.mem_image] using hz
      exact ⟨(aa m u β).isIntegral, ak m u β⟩
  haveI : Finite A := Afin.to_subtype
  haveI h3 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (ψ m))) :=
    finiteDimensional_adjoin_range_of_algebraic h X B (ψ m) h2 fun j => by rw [ψ2]; exact xa m j
  haveI h4 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ A) :=
    IntermediateField.finiteDimensional_adjoin fun z hz => (Aint z hz).1
  let L := IntermediateField.adjoin ℚ (Set.range (ψ m)) ⊔ IntermediateField.adjoin ℚ A
  have L1 : ∀ f, ψ m f ∈ L := fun f =>
    (le_sup_left : IntermediateField.adjoin ℚ (Set.range (ψ m)) ≤ L) (IntermediateField.subset_adjoin ℚ _ ⟨f, rfl⟩)
  have L2 : ∀ z ∈ A, z ∈ L := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ A ≤ L) (IntermediateField.subset_adjoin ℚ _ hz)
  have Lk : L ≤ k.restrictScalars ℚ := sup_le
    (IntermediateField.adjoin_le_iff.2 fun z hz => by
      obtain ⟨f, rfl⟩ := hz
      exact (IntermediateField.mem_restrictScalars ℚ).2 (ψk m f))
    (IntermediateField.adjoin_le_iff.2 fun z hz => (IntermediateField.mem_restrictScalars ℚ).2 (Aint z hz).2)
  have ioL : ∀ r, io r ∈ L := fun r => by
    obtain ⟨cc, hc, hm⟩ := sk_clear h X (const_mem_baseChange_towerRing X r.2)
    have e : ψ m ⟨_, hm⟩ = io ((cc : K) * r) := cψ m _ _ (by funext τ; simp [cst])
    rw [map_mul, map_natCast] at e
    have : io r = ψ m ⟨_, hm⟩ / cc := by rw [e, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hc)]
    rw [this]
    exact div_mem (L1 _) (natCast_mem _ _)
  refine ⟨L, ψ m, T' m, inferInstance, fun z hz => (IntermediateField.mem_restrictScalars ℚ).1 (Lk hz), ioL, hT' m,
    fun f β => coeff_mem_intermediateField_of_coeff_X_mem h X (hT' m) L L1 (fun u β => ?_) f β, h1⟩
  rw [hTX m u]
  exact L2 _ (Set.mem_iUnion.2 ⟨u, β, rfl⟩)
end MumfordTateTateForms.LU
