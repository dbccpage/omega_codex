import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.CoefficientCellIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace Point

variable (n) (ν : Measure (G k m)) (B : Set (G k m))
def K (c : G k m → ℂ) (x : G k m) : ℂ := ∫ y in B, ch n y * c (y⁻¹ * x) ∂ν
def K1 (c : G k m → ℂ) (x : G k m) : ℂ := ∫ y, ch n y * c (y⁻¹ * x) ∂ν
def A (c : G k m → ℂ) (x : G k m) : ℂ := ∑' γ : Subgroup.closure {γ : GL (Fin m) k | IsUnipotentFromRow n γ}, K n ν B c (rat γ.1 * x)
variable {n ν B} {c : G k m → ℂ} (Z : UnipotentHaarMeasureProperties (n + 1) ν B) (hc : Continuous c) (hs : HasCompactSupport c)

theorem A_mul (g x : G k m) : A n ν B c (g * x) = A n ν B (fun y => c (y * x)) g := by simp only [A, K, mul_assoc]
theorem K_le (x : G k m) : ‖K n ν B c x‖ₑ ≤ ∫⁻ y in B, ‖c (y⁻¹ * x)‖ₑ ∂ν :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (by simp only [enorm_mul, ← ofReal_norm (ch _ _), norm_unipotentCharacter₂, ENNReal.ofReal_one, one_mul])
include Z
theorem K_ne {x} (h : K n ν B c x ≠ 0) : ∃ y ∈ B, c (y⁻¹ * x) ≠ 0 := by
  by_contra! e
  exact h (setIntegral_eq_zero_of_forall_eq_zero fun y hy => by rw [e y hy, mul_zero])
theorem A_ne {x} (h : A n ν B c x ≠ 0) : ∃ γ, IsUnipotentFromRow n γ ∧ ∃ y ∈ B, c (y⁻¹ * (rat γ * x)) ≠ 0 := by
  by_contra e
  exact h ((tsum_congr fun γ => by_contra fun z => e ⟨γ.1, PoincareSeriesCoefficients.mem_Q.1 γ.2, K_ne Z z⟩).trans tsum_zero)
theorem K1_mul {z} (hz : IsUnipotentTrivialColumns₂ (n + 1) z) (x) : K1 n ν c (z * x) = ch n z * K1 n ν c x := by
  rw [K1, ← Z.left z hz, (measurableEmbedding_mulLeft z).integral_map, Z.left z hz, K1, ← integral_const_mul]
  refine integral_congr_ae (Z.ae.mono fun y hy => ?_)
  simp only [unipotentCharacter_mul₆ hz.1 hy.1, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
include hs
theorem K_supp : ∃ Ω, IsCompact Ω ∧ ∀ x y, y ∈ B → c (y⁻¹ * x) ≠ 0 → x ∈ Ω := by
  obtain ⟨C, h⟩ := Z.om
  exact ⟨_, ((reduction_theory_aux_two k m).cpt C).mul hs.isCompact, fun x y hy e => ⟨y, h hy, _, subset_tsupport _ e, by simp⟩⟩
theorem K_cs : HasCompactSupport (K n ν B c) := by
  obtain ⟨Ω, h, e⟩ := K_supp Z hs
  exact .intro h fun x hx => by_contra fun z => (K_ne Z z).elim fun y hy => hx (e x y hy.1 hy.2)
theorem K_fin {C} (hC : IsCompact C) : {γ : GL (Fin m) k | ∃ g ∈ C, K n ν B c (rat γ * g) ≠ 0}.Finite :=
  (RamanujanBound.Change.finite_moves hC (K_cs Z hs).isCompact).subset fun _ ⟨g, hg, e⟩ => ⟨g, hg, subset_tsupport _ e⟩
theorem K_sum (x) : Summable fun γ : GL (Fin m) k => K n ν B c (rat γ * x) :=
  summable_of_hasFiniteSupport ((K_fin Z hs (isCompact_singleton (x := x))).subset fun _ e => ⟨x, rfl, e⟩)
include hc
theorem K_cont : Continuous (K n ν B c) := by
  have := prob Z
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact continuous_of_dominated (bound := fun _ => C) (fun x => (continuous_unipotentCharacter₄.mul (hc.comp (continuous_inv.mul continuous_const))).aestronglyMeasurable)
    (fun x => .of_forall fun y => by simpa [norm_unipotentCharacter₂] using hC _) (integrable_const C) (.of_forall fun y => continuous_const.mul (hc.comp (continuous_const_mul _)))
theorem K1_eq (x) : K1 n ν c x = ∑' ζ : RationalUnfoldingSubgroup k m (n + 1), K n ν B c (rat ζ.1 * x) := by
  have := isFiniteMeasureOnCompacts_of_unfolding Z
  refine (integral_eq_tsum_setIntegral_unfold Z ((continuous_unipotentCharacter₄.mul (hc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (hs.comp_homeomorph ((Homeomorph.inv _).trans (Homeomorph.mulRight x)))))).trans
    (tsum_congr fun ζ => setIntegral_congr_fun Z.mB fun y hy => ?_)
  simp only [Pi.mul_apply, unipotentCharacter_mul₆ (partialUnipotent_rational ζ⁻¹.2 : IsUnipotentTrivialColumns₂ _ (rat ζ.1⁻¹)).1 (Z.zB y hy).1, unipotentCharacter_rational, one_mul]
  simp [mul_assoc]
theorem A_eq (x) : A n ν B c x = ∑' γ : Quotient (QuotientGroup.rightRel (RationalUnfoldingSubgroup k m (n + 1))), if IsUnipotentFromRow n γ.out then K1 n ν c (rat γ.out * x) else 0 := by
  refine (tsum_subtype _ fun γ => K n ν B c (rat γ * x)).trans ((tsum_cos _ ((K_sum Z hs x).indicator _)).trans (tsum_congr fun γ => ?_))
  have e (ζ : RationalUnfoldingSubgroup k m (n + 1)) : ζ.1 * γ.out ∈ Subgroup.closure {γ : GL (Fin m) k | IsUnipotentFromRow n γ} ↔ IsUnipotentFromRow n γ.out :=
    (Subgroup.mul_mem_cancel_left _ (PoincareSeriesCoefficients.mem_Q.2 fun a b _ e => ζ.2.1 a b e)).trans PoincareSeriesCoefficients.mem_Q
  split_ifs with h
  · rw [K1_eq Z hc hs]
    exact tsum_congr fun ζ => (Set.indicator_of_mem ((e ζ).2 h) _).trans (by rw [map_mul, mul_assoc])
  · exact (tsum_congr fun ζ => Set.indicator_of_notMem (fun z => h ((e ζ).1 z)) _).trans tsum_zero
theorem depth : ∃ Ω, Depth n Ω (A n ν B c) := by
  obtain ⟨Ω, h, e⟩ := K_supp Z hs
  refine ⟨Ω, continuous_iff_continuousAt.2 fun g => ?_, fun γ g hγ => ?_, h, fun z g hz => ?_, fun g hg => ?_⟩
  · obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g
    have f := (K_fin Z hs hC).preimage (Subtype.val_injective (p := (· ∈ Subgroup.closure {γ : GL (Fin m) k | IsUnipotentFromRow n γ}))).injOn
    refine (continuous_finsetSum f.toFinset fun γ _ => (K_cont Z hc hs).comp (continuous_const_mul (rat γ.1))).continuousAt.congr
      (mem_of_superset hg fun x hx => (tsum_eq_sum fun γ z => by_contra fun w => z (f.mem_toFinset.2 ⟨x, hx, w⟩)).symm)
  · refine Eq.trans (tsum_congr fun δ => ?_) ((Equiv.mulRight ⟨γ, PoincareSeriesCoefficients.mem_Q.2 hγ⟩).tsum_eq _)
    simp [mul_assoc]
  · rw [A_eq Z hc hs, A_eq Z hc hs, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    split_ifs with q
    · have M := reductionTheory_matrix_holds (Ad k) m
      obtain ⟨a, b⟩ := M.nor n (n + 1) _ z n.le_succ ((M.qs n).2.2 _ (partialMirabolic_rational q)) hz
      rw [← b n.lt_succ_self]
      exact Eq.trans (by simp [mul_assoc]) (K1_mul Z a _)
    · simp
  · obtain ⟨γ, q, y, hy, w⟩ := A_ne Z hg
    exact ⟨γ, q, e _ y hy w⟩
theorem ser_eq (x) : ser n m (A n ν B c) x = ∑' γ : GL (Fin m) k, K n ν B c (rat γ * x) := by
  obtain ⟨Ω, D⟩ := depth Z hc hs
  rw [tsum_cos (Subgroup.closure {γ | IsUnipotentFromRow n γ}) (K_sum Z hs x), ser]
  simp only [PoincareSeriesCoefficients.memScalarMulPartialMirabolic_top, ite_true]
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) ((PoincareSeriesCoefficients.fin D (isCompact_singleton (x := x))).subset fun γ e => ⟨x, rfl, e⟩)]
  simp only [A, map_mul, mul_assoc]
theorem ser_le (h : n + 1 ≤ m) (x) : ‖ser n n (A n ν B c) x‖ₑ ≤
    ∑' (a : kˣ) (δ : GL (Fin (n + 1)) k), ∫⁻ y, ‖c (y⁻¹ * (rat (blockScalarDiagonal m a * up h δ) * x))‖ₑ ∂ν := by
  obtain ⟨Ω, D⟩ := depth Z hc hs
  let f (γ : GL (Fin m) k) : ℝ≥0∞ := if MemScalarMulPartialMirabolic n γ then ∫⁻ y in B, ‖c (y⁻¹ * (rat γ * x))‖ₑ ∂ν else 0
  refine (PoincareSeriesCoefficients.ser_le D x).trans (le_trans (le_trans (ENNReal.tsum_le_tsum fun γ => ?_) (tsum_cos' _ f).ge)
    ((tsum_range f (fun p : (kˣ × GL (Fin (n + 1)) k) × RationalUnfoldingSubgroup k m (n + 1) => p.2.1 * (blockScalarDiagonal m p.1.1 * up h p.1.2)) fun γ e => ?_).trans ?_))
  · unfold PoincareSeriesCoefficients.term
    split_ifs with q
    · refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun δ => (K_le _).trans_eq ?_)
      simp only [f, PoincareSeriesCoefficients.memScalarMulPartialMirabolic_mul (PoincareSeriesCoefficients.memScalarMulPartialMirabolic_of_partialMirabolic (PoincareSeriesCoefficients.mem_Q.1 δ.2)) q, ite_true, map_mul, mul_assoc]
    · simp
  · obtain ⟨a, q⟩ : MemScalarMulPartialMirabolic n γ := by_contra fun z => e (ite_eq_right z)
    obtain ⟨y, δ, hy, w⟩ := ((reductionTheory_matrix_holds k m).qz _ h _).1 (PoincareSeriesCoefficients.partialMirabolic_mono n.le_succ q)
    refine ⟨((a⁻¹, δ), ⟨y, hy⟩), ?_⟩
    simp only
    rw [← mul_assoc, ← (Base.scalarMatrix_commute₃ _ y).eq, mul_assoc, ← w, PoincareSeriesCoefficients.scalarMatrix_inv₃, inv_mul_cancel_left]
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun δ => ?_
    rw [lintegral_unfolding Z]
    refine ENNReal.tsum_le_tsum fun ζ => ?_
    simp only [f]
    split_ifs
    · simp [mul_assoc]
    · simp
theorem pair {F : G k m → ℂ} (hF : Arcs.Aut F) : ∫ y in B, (∫ x, conj (c x) * F (y * x) ∂.haar) * conj (ch n y) ∂ν =
    ∫ x, F x * conj (ser n m (A n ν B c) x) ∂(RamanujanBound.Change.vol m k) := by
  have := prob Z
  have : SFinite (ν.restrict B) := have := IsFiniteMeasure.toSigmaFinite (ν.restrict B); instSFiniteOfSigmaFinite
  obtain ⟨⟨cF, C, hC⟩, iF⟩ := hF
  have i : Integrable (fun x => F x * conj (K n ν B c x)) .haar := (cF.mul (continuous_conj.comp (K_cont Z hc hs))).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left ((K_cs Z hs).comp_left (map_zero conj)))
  have e (x) : F x * conj (ser n m (A n ν B c) x) = ∑' γ : GL (Fin m) k, F (rat γ * x) * conj (K n ν B c (rat γ * x)) := by
    rw [ser_eq Z hc hs, conj_tsum, ← tsum_mul_left]
    exact tsum_congr fun γ => congrArg (· * _) (iF γ x).symm
  simp only [e]
  refine Eq.trans ?_ (RamanujanBound.Change.integral_vol_tsum i).symm
  have j : Integrable (fun p : G k m × G k m => c (p.1⁻¹ * p.2)) ((ν.restrict B).prod .haar) :=
    (measurePreserving_prod_inv_mul (ν.restrict B) .haar).integrable_comp_of_integrable ((hc.integrable_of_hasCompactSupport hs).comp_snd _)
  have ch' := continuous_unipotentCharacter₄ (k := k) (n := n) (m := m)
  have j' : Integrable (Function.uncurry fun y x : G k m => F x * conj (ch n y * c (y⁻¹ * x))) ((ν.restrict B).prod .haar) :=
    (j.norm.const_mul C).mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (.of_forall fun p => by
      simpa [Function.uncurry, norm_unipotentCharacter₂] using mul_le_mul_of_nonneg_right (hC p.2) (norm_nonneg _))
  simp only [K, ← integral_conj, ← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_integral_swap j')
  simp only
  rw [← integral_mul_const, ← integral_mul_left_eq_self _ y⁻¹]
  congr 1; funext x
  rw [mul_inv_cancel_left, map_mul]; ring

end Point
end GeneralLinearForms.Steinberg
