import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.SymplecticTransition
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.TaylorSums
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections

open Complex Matrix Filter Topology MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
  {io : ℂ →+* ℂ_[p]} {z w s : Fin n → ℂ} {x : Fin n → ℂ_[p]}

abbrev fa (p : ℕ) [Fact p.Prime] (d : Fin n →₀ ℕ) : ℂ_[p] := (∏ i, (d i).factorial : ℕ)
theorem multiFactorial_ne_zero (d : Fin n →₀ ℕ) : fa p d ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
theorem bin (ξ t : Fin n → ℂ_[p]) (c : Fin n →₀ ℕ) : (fa p c)⁻¹ * ∏ i, (ξ + t) i ^ c i =
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal c, ((fa p a.1)⁻¹ * ∏ i, ξ i ^ a.1 i) * ((fa p a.2)⁻¹ * ∏ i, t i ^ a.2 i) := by
  simpa only [Amb.dp, Algebra.smul_def, map_inv₀, map_natCast] using
    N.dp_add (Y := (⟨ℂ_[p], ⟨⊤, fun _ => ⊤, fun _ => ⊤, 0, 0, 0, 0, 0, 0⟩⟩ : Amb p 0 0 Unit)) ξ t c
theorem taylor {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : HasPolynomialGrowthCoeff f) {t : Fin n → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : ∃ b : MvPowerSeries (Fin n) ℂ_[p], HasPolynomialGrowthCoeff b ∧
    (∀ β, coeff β b = ∑' d, fa p (β + d) * coeff (β + d) f / (fa p β * fa p d) * ∏ i, t i ^ d i) ∧ ∀ ξ, (∀ i, ‖ξ i‖ < 1) → sm ξ b = sm (ξ + t) f := by
  obtain ⟨B, k, hB⟩ := hf
  have B0 := growth_const_nonneg_of_coeff_le hB
  obtain ⟨r, r0, r1, hr⟩ := exists_radius_lt_one_norm_le ht
  have bd : ∀ β d, ‖fa p (β + d) * coeff (β + d) f / (fa p β * fa p d) * ∏ i, t i ^ d i‖ ≤ B * (β.degree + 2) ^ k * ((d.degree + 2) ^ k * r ^ d.degree) := fun β d => by
    have e : fa p (β + d) = (∏ i, (β i + d i).choose (d i) : ℕ) * (fa p β * fa p d) := by
      simp only [← Nat.cast_mul, ← Finset.prod_mul_distrib, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
      rfl
    rw [e, mul_right_comm, mul_div_cancel_right₀ _ (mul_ne_zero (multiFactorial_ne_zero _) (multiFactorial_ne_zero _)), norm_mul, norm_mul, ← mul_assoc, mul_assoc B, ← mul_pow]
    refine mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((hB _).trans ?_))
      (norm_prod_pow_le_pow_degree r0 hr d) (norm_nonneg _) (by positivity)
    rw [map_add]; push_cast
    have a : (0 : ℝ) ≤ β.degree := Nat.cast_nonneg _
    have b : (0 : ℝ) ≤ d.degree := Nat.cast_nonneg _
    gcongr
    nlinarith [mul_nonneg a b]
  have td := fun {r : ℝ} r0 r1 => (tendsto_add_two_pow_mul_pow_zero k (r := r) r0 r1).comp (tendsto_finsupp_degree_cofinite_atTop₂ (n := n))
  obtain ⟨M, hM⟩ := (tendsto_add_two_pow_mul_pow_zero k r0 r1).bddAbove_range
  have M0 : 0 ≤ M := le_trans (by positivity) (hM ⟨0, rfl⟩)
  refine ⟨fun β => ∑' d, fa p (β + d) * coeff (β + d) f / (fa p β * fa p d) * ∏ i, t i ^ d i, ⟨B * M, k, fun β => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun d => (bd β d).trans ?_⟩, fun _ => rfl, fun ξ hξ => ?_⟩
  · rw [mul_right_comm B M]; gcongr; exact hM ⟨_, rfl⟩
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ := exists_radius_lt_one_norm_le hξ
  have S : Summable fun a : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      fa p (a.1 + a.2) * coeff (a.1 + a.2) f / (fa p a.1 * fa p a.2) * (∏ i, t i ^ a.2 i) * ∏ i, ξ i ^ a.1 i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => ?_)
      (mul_zero B ▸ (tendsto_mul_cofinite_nhds_zero (td ρ0 ρ1) (td r0 r1)).const_mul B))
    rw [norm_mul]
    refine (mul_le_mul (bd _ _) (norm_prod_pow_le_pow_degree ρ0 hρ _) (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [Function.comp]; ring
  unfold sm
  refine (tsum_congr fun β => tsum_mul_right.symm).trans (S.tsum_prod.symm.trans (HasSum.tsum_eq ?_).symm)
  have h1 := S.hasSum
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff] at h1
  refine h1.sigma fun c => ?_
  convert hasSum_fintype _
  rw [(inv_mul_eq_iff_eq_mul₀ (multiFactorial_ne_zero c)).1 (bin ξ t c), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
  simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, Finset.HasAntidiagonal.mem_antidiagonal.1 ha]
  ring
theorem slow_of (h : ∀ i j, HasPolynomialGrowthCoeff ((Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j).map io)) : ∃ C, Φ.Slow io C z := by
  choose B k hB using h
  choose m hm using fun i j => pow_unbounded_of_one_lt (B i j) (one_lt_two (α := ℝ))
  obtain ⟨C, hC⟩ := (Set.finite_range fun a : _ × _ => m a.1 a.2 + k a.1 a.2).bddAbove
  refine ⟨C, fun d i j => (hB i j d).trans (le_trans ?_ (pow_le_pow_right₀ (one_le_degree_add_two d) (hC ⟨(i, j), rfl⟩)))⟩
  rw [pow_add]
  gcongr
  exact (hm i j).le.trans (pow_le_pow_left₀ zero_le_two (by simp) _)

theorem frameMatrix_isSymplectic (hF : Φ.Fam l) (leg : ∀ y ∈ Φ.T, AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per y)) (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) :
    IsSymplecticMatrix (Jm Φ io z x) := by
  obtain ⟨C, hC⟩ := hg.2.2.2
  let J : Mx g (Φ.SlowGrowthSubring io z) := of fun i j => ⟨_, hF.period_frame_mem_admissible hz hC i j⟩
  have e : Jm Φ io z x = J.map (Raw.valHom hx) := rfl
  rw [IsSymplecticMatrix, e, ← Z.map_standardSymplectic (Raw.valHom hx), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  have v : ∀ F, Raw.valHom hx F = Φ.val io z x F.1 := fun _ => rfl
  rw [map_apply, map_apply, v, v, Raw.val_eq, Raw.val_eq]
  refine congrArg _ (congrArg _ (hF.ser_congr hz fun τ hτ => ?_))
  let φ := (Pi.evalRingHom (fun _ => ℂ) τ).comp (Φ.SlowGrowthSubring io z).subtype
  change ((Jᵀ * StandardAlternatingMatrix₂ _ g * J).map φ) i j = (StandardAlternatingMatrix₂ _ g).map φ i j
  have a := (leg τ hτ).trans (leg z hz).symm
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_right_inj AH.two_mul_pi_mul_I_ne_zero₂] at a
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Z.map_standardSymplectic, show J.map φ = Φ.per τ * (Φ.per z)⁻¹ from rfl, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (StandardAlternatingMatrix₂ ℂ g), ← Matrix.mul_assoc (Φ.per τ)ᵀ, ← Matrix.mul_assoc (Φ.per τ)ᵀ, a, mul_nonsing_inv_cancel_right _ _ (hF.per_unit hz),
    ← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ (hF.per_unit hz), transpose_one, Matrix.one_mul]

variable (h : LG.Std Φ K l) (leg : ∀ y ∈ Φ.T, AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per y))
include h
theorem frameMatrix_self (hw : w ∈ Φ.T) : Jm Φ io w (io ∘ Φ.y w) = 1 := by
  ext i j
  simp [Jm, val_self h hw, mul_nonsing_inv _ (h.fam.per_unit hw), Matrix.one_apply, apply_ite io]
include leg
theorem tr_good (hw : w ∈ Φ.T) (hg : Φ.Good io w) {γ : Mx g ℤ_[l]} (t : Tr Φ io z w γ) :
    Φ.Good io z ∧ ∀ x, Φ.Near io w x → Jm Φ io z x * Jm Φ io w (io ∘ Φ.y z) = Jm Φ io w x := by
  have hF := h.fam
  haveI := h.fin
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ee (1 / (16 * l))}) := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.of_pow (n := 16 * l) (Nat.mul_pos (by norm_num) (Fact.out : l.Prime).pos) (by
      have := exp_one_div_pow_eq_one (N := 16 * l) (mul_ne_zero (by norm_num) (Fact.out : l.Prime).ne_zero)
      push_cast at this
      rw [this]; exact isIntegral_one))
  have h' : LG.Std Φ (K ⊔ IntermediateField.adjoin ℚ {ee (1 / (16 * l))}) l := ⟨hF, h.le.trans le_sup_left, inferInstance⟩
  obtain ⟨_, fl⟩ := flatFrameAtMovingPoint_holds K₀ n g l Φ _ hF h'.le h'.fin ((le_sup_right : _ ≤ K ⊔ _) (IntermediateField.subset_adjoin _ _ rfl))
  obtain ⟨X, -⟩ := tow_gen h' 0
  choose f fR _ hf using fl _ X
  have c := cl_of_tr h' (g0 hw hg) t
  have nz : Φ.Near io w (io ∘ Φ.y z) := (c.symm hw).near near_self
  obtain ⟨C, hC⟩ := hg.2.2.2
  choose b gb cb sb using fun i j => taylor (Raw.mem_admissible_iff.1 (hF.period_frame_mem_admissible hw hC i j)).2 nz
  let A : Mx g (MvPowerSeries (Fin n) ℂ_[p]) := of fun i j => (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j).map io
  have key : A * (Jm Φ io w (io ∘ Φ.y z)).map MvPowerSeries.C = of b := by
    ext i j β
    let J : BaseFunction Φ := fun τ => (Φ.per τ * (Φ.per w)⁻¹) i j
    have aJ : J ∈ AnalyticFunctionRing hF := isAnalytic_restrict hF (F := fun τ => (Φ.per τ * (Φ.per w)⁻¹) i j) (by
      simp only [Matrix.mul_apply]
      exact Finset.analyticOnNhd_fun_sum _ fun k _ => (hF.an.2.1 i k).mul analyticOnNhd_const)
    have fO : ∀ k, ext Φ (f β i k) ∈ Φ.SlowGrowthSubring io w := fun k =>
      Raw.mem_admissible_iff.2 ⟨hF.mem_analyticSubring_of_analyticAt hw (X.an _ (f β i k).2 w hw), polynomialGrowth_of_mem_integralSeries (reg_ser h' io ⟨w, hw⟩ hg (fR β i k))⟩
    have e1 : Φ.val io w (io ∘ Φ.y z) (ext Φ (dy Φ β J)) = Raw.valHom nz (∑ k, ⟨_, fO k⟩ * ⟨_, hF.period_frame_mem_admissible hw hC k j⟩) := by
      have v : ∀ F, Raw.valHom nz F = Φ.val io w (io ∘ Φ.y z) F.1 := fun _ => rfl
      rw [v, Raw.val_eq, Raw.val_eq]
      refine congrArg _ (congrArg _ (hF.ser_congr hw fun τ hτ => ?_))
      have e : Φ.ser τ (ext Φ J) = Φ.serHom τ (∑ k, ⟨_, hF.period_mul_inv_mem_analyticSubring hτ i k⟩ * ⟨fun _ => (Φ.per τ * (Φ.per w)⁻¹) k j, analyticAt_const⟩) :=
        hF.ser_congr hτ fun y hy => by
          simp only [extendZero_apply_of_mem _ _ hy, J, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, MulMemClass.coe_mul, Pi.mul_apply, ← Matrix.mul_apply]
          rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (hF.per_unit hτ)]
      simp only [extendZero_apply_of_mem _ _ hτ, dy, e, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, MulMemClass.coe_mul, Pi.mul_apply, hf, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ * coeff β (Φ.ser τ _ * Φ.ser τ _) = _
      rw [Raw.ser_const, coeff_mul_C, mul_assoc]
    refine mul_left_cancel₀ (multiFactorial_ne_zero (p := p) β) (Eq.trans ?_ (e1.symm.trans ?_))
    · simp only [map_sum, map_mul, Matrix.mul_apply (M := A), map_apply, coeff_mul_C, Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      change _ = Φ.val io w _ _
      rw [← same_val h' (g0 hw hg) c nz _ (by simpa only [ext_apply] using fR β i k), val_self h t.1]
      simp only [extendZero_apply_of_mem _ _ t.1, hf, map_mul, map_natCast]
      rfl
    · rw [of_apply, cb, ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      have := congrArg io (congrFun (coordinateDeriv_coordinateDeriv hF d β aJ) ⟨w, hw⟩)
      rw [dy, add_comm d, dy, map_mul, map_mul, map_natCast, map_natCast, ser_res hF (fun τ => (Φ.per τ * (Φ.per w)⁻¹) i j) hw] at this
      rw [← mul_assoc, coeff_map, ← this]
      congr 1
      have := multiFactorial_ne_zero (p := p) β
      have := multiFactorial_ne_zero (p := p) d
      field_simp
  have inv := (Z.mul_adj one_ne_zero ((frameMatrix_isSymplectic hF leg hw hg nz).trans (one_smul _ _).symm)).2.1
  obtain ⟨R, hR, -⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n
  have gA : ∀ i j, HasPolynomialGrowthCoeff (A i j) := fun i j => by
    have : A = of b * (Z.adj (Jm Φ io w (io ∘ Φ.y z))).map MvPowerSeries.C := by
      rw [← key, Matrix.mul_assoc, ← Matrix.map_mul, inv, one_smul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    rw [this, Matrix.mul_apply]
    exact (hR _).1 (sum_mem fun k _ => mul_mem ((hR _).2 (gb i k)) ((hR _).2 (hasPolynomialGrowthCoeff_C _)))
  have G := c.g0 (g0 hw hg)
  refine ⟨⟨G.2.1, G.2.2.1, G.2.2.2, slow_of gA⟩, fun x hx => Matrix.ext fun i j => ?_⟩
  have e := sb i j _ (c.near hx)
  rw [show b i j = _ from (congr_fun₂ key i j).symm, sm] at e
  simp only [Matrix.mul_apply (M := A), map_sum, map_apply, coeff_mul_C, Finset.sum_mul, mul_right_comm _ (Jm _ _ _ _ _ _)] at e
  rw [Summable.tsum_finsetSum fun k _ => ((gA i k).summable (c.near hx)).mul_right _] at e
  simp only [tsum_mul_right] at e
  refine e.trans (congrArg (sm · _) (funext fun a => ?_))
  simp
theorem padic_period_map_transport_cocycle (hw : w ∈ Φ.T) (hg : Φ.Good io w) {γ δ : Mx g ℤ_[l]} (t : Tr Φ io z s γ) (u : Tr Φ io s w δ) :
    Jm Φ io z (io ∘ Φ.y w) = Jm Φ io s (io ∘ Φ.y w) * Jm Φ io z (io ∘ Φ.y s) := by
  have gs := (tr_good h leg hw hg u).1
  obtain ⟨_, v⟩ := tr_of_cl h ((g0 u.1 gs).near t.1 t.2.1) ((cl_of_tr h (g0 u.1 gs) t).symm u.1)
  exact ((tr_good h leg t.1 (tr_good h leg u.1 gs t).1 v).2 _ (tr_mul h (g0 hw hg) t u).2.1).symm

end MumfordTateTateForms.LG.LevelRing.C
