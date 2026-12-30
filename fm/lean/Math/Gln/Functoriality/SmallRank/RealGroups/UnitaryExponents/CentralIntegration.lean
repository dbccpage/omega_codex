import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def cc (n : ℕ) (Φw : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))
theorem centralOrbitIntegral_bt_complexPlace (hn : 0 < n) (g : G K n) : CentralOrbitIntegral (zw w) (bt w) g = 1 := by
  have N0 := nw_lr_pos_complexPlace w hn g
  have e : ∀ u : ℝ, bt w (zw w u * g) = (Set.Icc (-(Real.log (nw w (lr g))) / 2) ((2 - Real.log (nw w (lr g))) / 2)).indicator 1 u := by
    intro u
    rw [bt, nw_lr_zw_mul_complexPlace w hn, Real.log_mul (Real.exp_pos _).ne' N0.ne', Real.log_exp]
    simp only [Set.indicator, Set.mem_Icc]
    congr 1; apply propext; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [CentralOrbitIntegral, e]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; ring_nf; simp
theorem centralOrbitIntegral_radial_complexPlace (hn : 0 < n) (Φw : ℝ → ℝ) (s : ℝ) (g : G K n) :
    CentralOrbitIntegral (zw w) (fun g => ENNReal.ofReal (Φw (nw w (lr g)) * nw w (lr g) ^ ((n : ℝ) * s))) g = cc n Φw s := by
  have N0 := nw_lr_pos_complexPlace w hn g
  set c := Real.log (nw w (lr g)) / 2
  have e : ∀ u : ℝ, ENNReal.ofReal (Φw (nw w (lr (zw w u * g))) * nw w (lr (zw w u * g)) ^ ((n : ℝ) * s)) =
      (fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))) (u + c) := by
    intro u
    have : Real.exp (2 * u) * nw w (lr g) = Real.exp (2 * (u + c)) := by
      rw [show 2 * (u + c) = 2 * u + Real.log (nw w (lr g)) by simp [c]; ring, Real.exp_add, Real.exp_log N0]
    simp only [nw_lr_zw_mul_complexPlace w hn, this]
    rw [← Real.exp_mul]; congr 3; ring
  simp only [CentralOrbitIntegral, e]
  exact lintegral_add_right_eq_self (fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))) c
theorem scal_val (u : ℝ) : ((scal n u : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (Real.exp u : ℂ) • 1 := by
  simp [scal, GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]
theorem scal_inv_val (u : ℝ) : (((scal n u)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (Real.exp (-u) : ℂ) • 1 := by
  have : (scal n u)⁻¹ = scal n (-u) := inv_eq_of_mul_eq_one_right (Units.ext (by
    rw [Units.val_mul, scal_val, scal_val, Units.val_one, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul, ← Real.exp_add]
    simp))
  rw [this, scal_val]
theorem scal_cont : Continuous (scal n) := Units.continuous_iff.2 ⟨by
  show Continuous fun u => ((scal n u : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  simp_rw [scal_val]; fun_prop, by
  show Continuous fun u => (((scal n u)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  simp_rw [scal_inv_val]; fun_prop⟩
theorem lr_cont' : Continuous (lr : G K n → _) := RankinSelbergTheory.C2.lr_cont
theorem continuous_nw_lr_complexPlace : Continuous fun g : G K n => nw w (lr g) := by
  unfold nw
  exact continuous_finset_sum _ fun i _ => (((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp
    ((continuous_apply i).comp lr_cont')))).norm).pow 2
theorem hzm : Measurable fun p : G K n × ℝ => zw w p.2 * p.1 := by
  refine Continuous.measurable ?_
  simp only [zw]
  exact ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (scal_cont.comp continuous_snd)).mul continuous_fst
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def rad (Φw : ℝ → ℝ) (s : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (Φw (nw w (lr g)) * nw w (lr g) ^ ((n : ℝ) * s))
theorem m_rad {Φw : ℝ → ℝ} (mΦw : Measurable Φw) (s : ℝ) : Measurable (rad w (n := n) (K := K) Φw s) :=
  ENNReal.measurable_ofReal.comp ((mΦw.comp (continuous_nw_lr_complexPlace w).measurable).mul ((continuous_nw_lr_complexPlace w).measurable.pow_const _))
theorem m_Φ2 {Φ' : AdelicRowVector K (Fin n) → ℝ} (mΦ' : Measurable Φ') : Measurable (Φ2 (n := n) Φ') :=
  ENNReal.measurable_ofReal.comp (mΦ'.comp lr_cont'.measurable)
theorem measurable_bt_complexPlace : Measurable (bt w (n := n) (K := K)) :=
  (measurable_one.indicator measurableSet_Icc).comp (Real.measurable_log.comp (continuous_nw_lr_complexPlace w).measurable)
theorem rad_rat (hn : 0 < n) (Φw : ℝ → ℝ) (s : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : rad w Φw s (γ * g) = rad w Φw s g := by
  rw [rad, rad, lr_rational_mul_complexPlace hn h]
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
theorem conv (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) {Φw : ℝ → ℝ} (mΦw : Measurable Φw) {Φ' : AdelicRowVector K (Fin n) → ℝ} (mΦ' : Measurable Φ')
    (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') (s : ℝ) {X : G K n → ℝ≥0∞} (mX : Measurable X)
    (lX : ∀ γ ∈ ΓR K n 0, ∀ g, X (γ * g) = X g) (zX : ∀ u g, X (zw w u * g) = X g) :
    ∫⁻ g in DN, X g * rad w Φw s g * Φ2 Φ' g ∂μ = cc n Φw s * ∫⁻ g in DN, X g * bt w g * Φ2 Φ' g ∂μ := by
  have hinv : ∀ h : G K n → ℝ≥0∞, Measurable h → IsLeftInvariantUnder₂ (ΓR K n 0 : Set (G K n)) h → ∀ y : G K n,
      ∫⁻ x, h (x * y) ∂μ.restrict DN = ∫⁻ x, h x ∂μ.restrict DN := fun h _ lh y => setLIntegral_mul_right_of_rational_invariant hD lh y
  have c := cen (μ0 := μ.restrict DN) (Γ := (ΓR K n 0 : Set (G K n))) (z := zw w) hinv (zw_mul_comm_complexPlace w) (zw_neg_eq_inv_complexPlace w) (hzm w)
    (F := fun g => X g * Φ2 Φ' g) (ρ1 := rad w Φw s) (ρ2 := bt w) (mX.mul (m_Φ2 mΦ')) (m_rad w mΦw s) (measurable_bt_complexPlace w)
    (fun γ hγ g => by simp only [lX γ hγ, Φ2_rat w hΦ hn hγ]) (fun u g => by simp only [zX, Φ2_z w hΦ hn])
    (fun γ hγ g => rad_rat w hn Φw s hγ g) (fun γ hγ g => bt_rational_mul_complexPlace w hn hγ g)
  have q : ∀ g, CentralOrbitIntegral (zw w) (rad w Φw s) g = cc n Φw s := fun g => centralOrbitIntegral_radial_complexPlace w hn Φw s g
  simp only [centralOrbitIntegral_bt_complexPlace w hn, q, mul_one] at c
  calc ∫⁻ g in DN, X g * rad w Φw s g * Φ2 Φ' g ∂μ = ∫⁻ g in DN, X g * Φ2 Φ' g * rad w Φw s g ∂μ :=
        lintegral_congr fun g => by ring
    _ = ∫⁻ g in DN, X g * Φ2 Φ' g * bt w g * cc n Φw s ∂μ := c
    _ = _ := by
        rw [← lintegral_const_mul (f := fun g => X g * bt w g * Φ2 Φ' g) _ ((mX.mul (measurable_bt_complexPlace w)).mul (m_Φ2 mΦ'))]
        exact lintegral_congr fun g => by ring
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def CompactAverageNormSqComplex (W : G K n → ℂ) (g : G K n) : ℝ≥0∞ := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (g * jC w k.1)‖ₑ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
theorem measurable_compactAverageNormSqComplex {W : G K n → ℂ} (hW : Continuous W) : Measurable (CompactAverageNormSqComplex w W) := by
  have : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ‖W (p.1 * jC w p.2.1)‖ₑ ^ 2 :=
    ((hW.comp (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (continuous_subtype_val.comp continuous_snd)))).measurable.enorm).pow_const 2
  exact this.lintegral_prod_right'
theorem compactAverageNormSqComplex_mul_jC (W : G K n → ℂ) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (g : G K n) : CompactAverageNormSqComplex w W (g * jC w k) = CompactAverageNormSqComplex w W g := by
  simp only [CompactAverageNormSqComplex, mul_assoc, ← map_mul]
  exact lintegral_mul_left_eq_self (fun k' : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ‖W (g * jC w k'.1)‖ₑ ^ 2) ⟨k, hk⟩
theorem compactAverageNormSqComplex_mul_left {W : G K n → ℂ} {x : G K n} (h : ∀ g, ‖W (x * g)‖ = ‖W g‖) (g : G K n) : CompactAverageNormSqComplex w W (x * g) = CompactAverageNormSqComplex w W g := by
  simp only [CompactAverageNormSqComplex, mul_assoc, enorm_eq_nnnorm, ← coe_nnnorm]; congr 1; funext k; simp [← norm_toNNReal, h]
theorem cc_holder {Φw : ℝ → ℝ} (mΦw : Measurable Φw) (h0 : ∀ r, 0 ≤ Φw r) (σ τ : ℝ) :
    cc n Φw σ ≤ cc n Φw (σ - τ) ^ (1 / 2 : ℝ) * cc n Φw (σ + τ) ^ (1 / 2 : ℝ) := by
  set f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ - τ) * u)) ^ (1 / 2 : ℝ)
  set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ + τ) * u)) ^ (1 / 2 : ℝ)
  have mf : Measurable f := (ENNReal.measurable_ofReal.comp ((mΦw.comp (by fun_prop)).mul (by fun_prop))).pow_const _
  have mg : Measurable g := (ENNReal.measurable_ofReal.comp ((mΦw.comp (by fun_prop)).mul (by fun_prop))).pow_const _
  have e : ∀ u, ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * σ * u)) = (f * g) u := fun u => by
    simp only [f, g, Pi.mul_apply]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (h0 _) (Real.exp_pos _).le)]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (h0 _) (Real.exp_pos _).le)
      (mul_nonneg (h0 _) (Real.exp_pos _).le)) (by norm_num)]
    congr 1
    have : Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ - τ) * u) * (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ + τ) * u)) =
        (Φw (Real.exp (2 * u)) * Real.exp (2 * n * σ * u)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; push_cast
      rw [mul_mul_mul_comm, ← Real.exp_add, sq]; ring_nf
    rw [this, ← Real.rpow_mul (mul_nonneg (h0 _) (Real.exp_pos _).le)]; norm_num
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two mf.aemeasurable mg.aemeasurable
  simp only [f, g, ← ENNReal.rpow_mul] at this
  norm_num at this
  simp only [cc, e]
  exact this
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
theorem enorm_le_mul_compactAverageNormSqComplex_rpow {W : G K n → ℂ} (hW : Continuous W) {C : ℝ}
    (h : ∀ g, ‖W g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (g * jC w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _) (g : G K n) :
    ‖W g‖ₑ ≤ ENNReal.ofReal (Real.sqrt C) * CompactAverageNormSqComplex w W g ^ (1 / 2 : ℝ) := by
  set I := ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (g * jC w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
  have I0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  have c : Continuous fun k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ‖W (g * jC w k.1)‖ ^ 2 :=
    ((hW.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp continuous_subtype_val))).norm).pow 2
  have eI : ENNReal.ofReal I = CompactAverageNormSqComplex w W g := by
    rw [ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => by positivity), CompactAverageNormSqComplex]
    congr 1; funext k; rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_pow (norm_nonneg _)]
  rcases lt_or_ge C 0 with hC | hC
  · have : ‖W g‖ ^ 2 ≤ 0 := (h g).trans (mul_nonpos_of_nonpos_of_nonneg hC.le I0)
    have : W g = 0 := by simpa using (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (by positivity))
    simp [this]
  rw [← ofReal_norm_eq_enorm, ← eI, ENNReal.ofReal_rpow_of_nonneg I0 (by norm_num), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq (norm_nonneg (W g))]
  exact Real.sqrt_le_sqrt (h g)
theorem wt_id (hn : 0 < n) {Φw : ℝ → ℝ} {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ r, 0 ≤ Φw r) (h1 : ∀ x, 0 ≤ Φ' x) (σ τ : ℝ) (g : G K n) :
    ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) =
      RankinSelbergCharacterAtPlace w σ g * hwr w τ g * rad w Φw (σ + τ) g * Φ2 Φ' g := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_complexPlace g.1; have N0 := nw_lr_pos_complexPlace w hn g
  simp only [RankinSelbergCharacterAtPlace, hwr, rad, Φ2]
  rw [← ENNReal.ofReal_mul (mul_nonneg (h0 _) (h1 _)), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg a0.le _)
    (Real.rpow_nonneg N0.le _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _)
    (Real.rpow_nonneg N0.le _)) (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg N0.le _))
      (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))) (mul_nonneg (h0 _) (Real.rpow_nonneg N0.le _)))]
  congr 1
  have : nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * τ) * nw w (lr g) ^ ((n : ℝ) * (σ + τ)) = 1 := by
    rw [← Real.rpow_add N0, ← Real.rpow_add N0]; ring_nf; simp
  calc _ = Φw (nw w (lr g)) * Φ' (lr g) * (ad g ^ σ * adI g.1 ^ τ) *
      (nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * τ) * nw w (lr g) ^ ((n : ℝ) * (σ + τ))) := by rw [this, mul_one]
    _ = _ := by ring
theorem radialWeight_pair (hn : 0 < n) (τ : ℝ) (g : G K n) : hwr w (-τ) g * hwr w τ g = 1 := by
  have a1 := zero_lt_adI_complexPlace g.1; have N0 := nw_lr_pos_complexPlace w hn g
  simp only [hwr]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))]
  have : adI g.1 ^ (-τ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * (adI g.1 ^ τ * nw w (lr g) ^ (-(n : ℝ) * τ)) = 1 := by
    rw [mul_mul_mul_comm, ← Real.rpow_add a1, ← Real.rpow_add N0]; ring_nf; simp
  rw [this, ENNReal.ofReal_one]
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def Zs : Set (G K n) := (ΓR K n 0 : Set (G K n)) ∪ Set.range (zw w)
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
theorem leftInvariant_leftInvarianceSetComplex {f : G K n → ℝ≥0∞} (l : ∀ γ ∈ ΓR K n 0, ∀ g, f (γ * g) = f g) (z : ∀ u g, f (zw w u * g) = f g) :
    IsLeftInvariantUnder₂ (Zs w) f := by
  rintro x (hx | ⟨u, rfl⟩) g
  · exact l x hx g
  · exact z u g
theorem lintegral_mul_right_withDensity (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) (f : G K n → ℝ≥0∞) (mf : Measurable f) (lf : IsLeftInvariantUnder₂ (Zs w) f) (y : GL (Fin n) ℂ) :
    ∫⁻ x, f (x * jC w y) ∂(μ.restrict DN).withDensity (bt w) = ∫⁻ x, f x ∂(μ.restrict DN).withDensity (bt w) := by
  have hinv : ∀ h : G K n → ℝ≥0∞, Measurable h → IsLeftInvariantUnder₂ (ΓR K n 0 : Set (G K n)) h → ∀ y : G K n,
      ∫⁻ x, h (x * y) ∂μ.restrict DN = ∫⁻ x, h x ∂μ.restrict DN := fun h _ lh y => setLIntegral_mul_right_of_rational_invariant hD lh y
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_complexPlace w) (show Measurable fun x => f (x * jC w y) from mf.comp (measurable_mul_const _)),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_complexPlace w) mf]
  have := cen_inv (μ0 := μ.restrict DN) (Γ := (ΓR K n 0 : Set (G K n))) (z := zw w) hinv (zw_mul_comm_complexPlace w) (zw_neg_eq_inv_complexPlace w) (hzm w)
    (fun y => measurable_mul_const y) (measurable_bt_complexPlace w) (fun γ hγ g => bt_rational_mul_complexPlace w hn hγ g) (centralOrbitIntegral_bt_complexPlace w hn) mf
    (fun γ hγ g => lf γ (Or.inl hγ) g) (fun u g => lf _ (Or.inr ⟨u, rfl⟩) g) (jC w y)
  simpa only [Pi.mul_apply, mul_comm (bt w _)] using this
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
theorem radialWeight_zero (g : G K n) : hwr w 0 g = 1 := by simp [hwr]
theorem measurable_mul_jC_mul (y : GL (Fin n) ℂ) : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => p.1 * jC w (p.2.1 * y) :=
  (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).measurable
theorem lintegral_compactAverageNormSqComplex_mul (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) {W : G K n → ℂ} (cW : Continuous W) (lW : IsLeftInvariantUnder₂ (Zs w) fun g => ‖W g‖ₑ ^ 2)
    {H : G K n → ℝ≥0∞} (mH : Measurable H) (lH : IsLeftInvariantUnder₂ (Zs w) H) (kH : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), ∀ g, H (g * jC w k) = H g) :
    ∫⁻ x, CompactAverageNormSqComplex w W x * H x ∂(μ.restrict DN).withDensity (bt w) = ∫⁻ x, ‖W x‖ₑ ^ 2 * H x ∂(μ.restrict DN).withDensity (bt w) := by
  set ν := (μ.restrict DN).withDensity (bt w)
  have mf : Measurable fun x => ‖W x‖ₑ ^ 2 * H x := (cW.measurable.enorm.pow_const 2).mul mH
  have lf : IsLeftInvariantUnder₂ (Zs w) fun x => ‖W x‖ₑ ^ 2 * H x := lW.mul lH
  have e : ∀ x, CompactAverageNormSqComplex w W x * H x = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (x * jC w k.1)‖ₑ ^ 2 * H (x * jC w k.1) ∂LocalHarmonicAnalysis.Lr.hm _ := fun x => by
    simp only [kH _ (Subtype.prop _), CompactAverageNormSqComplex]
    exact (lintegral_mul_const _ ((cW.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp continuous_subtype_val))).measurable.enorm.pow_const 2)).symm
  have mp : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => p.1 * jC w p.2.1 :=
    (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (continuous_subtype_val.comp continuous_snd))).measurable
  have jm : Measurable (Function.uncurry fun (x : G K n) (k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) => ‖W (x * jC w k.1)‖ₑ ^ 2 * H (x * jC w k.1)) :=
    mf.comp mp
  calc ∫⁻ x, CompactAverageNormSqComplex w W x * H x ∂ν = ∫⁻ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (x * jC w k.1)‖ₑ ^ 2 * H (x * jC w k.1) ∂LocalHarmonicAnalysis.Lr.hm _ ∂ν :=
        lintegral_congr fun x => e x
    _ = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ∫⁻ x, ‖W (x * jC w k.1)‖ₑ ^ 2 * H (x * jC w k.1) ∂ν ∂LocalHarmonicAnalysis.Lr.hm _ :=
        lintegral_lintegral_swap jm.aemeasurable
    _ = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ∫⁻ x, ‖W x‖ₑ ^ 2 * H x ∂ν ∂LocalHarmonicAnalysis.Lr.hm _ :=
        lintegral_congr fun k => lintegral_mul_right_withDensity w hD hn _ mf lf k.1
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
structure WhittakerTypeComplexPlace (W : G K n → ℂ) (C : ℝ) : Prop where
  cont : Continuous W
  rat : ∀ γ ∈ ΓR K n 0, ∀ g, ‖W (γ * g)‖ = ‖W g‖
  cen : ∀ u g, ‖W (zw w u * g)‖ = ‖W g‖
  norm_sq_le_compact_average : ∀ g, ‖W g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖W (g * jC w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
theorem WhittakerTypeComplexPlace.lFq {W : G K n → ℂ} {C} (h : WhittakerTypeComplexPlace w W C) : IsLeftInvariantUnder₂ (Zs w) (CompactAverageNormSqComplex w W) :=
  leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => compactAverageNormSqComplex_mul_left w (fun g => h.rat γ hγ g) g) (fun u g => compactAverageNormSqComplex_mul_left w (fun g => h.cen u g) g)
theorem WhittakerTypeComplexPlace.lW2 {W : G K n → ℂ} {C} (h : WhittakerTypeComplexPlace w W C) : IsLeftInvariantUnder₂ (Zs w) fun g => ‖W g‖ₑ ^ 2 :=
  leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => by simp only [← ofReal_norm, h.rat γ hγ g]) (fun u g => by simp only [← ofReal_norm, h.cen u g])
variable {Φw : ℝ → ℝ} {Φ' : AdelicRowVector K (Fin n) → ℝ}
theorem key (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) (mΦw : Measurable Φw) (h0w : ∀ r, 0 ≤ Φw r) (mΦ' : Measurable Φ')
    (h0' : ∀ x, 0 ≤ Φ' x) (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') {W W' : G K n → ℂ} {C C' : ℝ} (hW : WhittakerTypeComplexPlace w W C)
    (hW' : WhittakerTypeComplexPlace w W' C') (a : GL (Fin n) ℂ) (σ τ : ℝ) :
    ∫⁻ g in DN, ‖W (g * jC w a)‖ₑ * ‖W' g‖ₑ * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal (Real.sqrt C') *
      ((∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-((σ - τ) • vv n)) (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _) *
        ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _) ^ (1 / 2 : ℝ) *
      ((∫⁻ g in DN, ‖W g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ (-τ))) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ g in DN, ‖W' g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ)) ∂μ) ^ (1 / 2 : ℝ)) := by
  set ν := (μ.restrict DN).withDensity (bt w)
  set c1 := ENNReal.ofReal (Real.sqrt C); set c2 := ENNReal.ofReal (Real.sqrt C')
  set Fs := fun g => CompactAverageNormSqComplex w W g ^ (1 / 2 : ℝ); set Gs := fun g => CompactAverageNormSqComplex w W' g ^ (1 / 2 : ℝ)
  set H1 := fun g => RankinSelbergCharacterAtPlace w σ g * Φ2 Φ' g * hwr w (-τ) g
  set H2 := fun g => RankinSelbergCharacterAtPlace w σ g * Φ2 Φ' g * hwr w τ g
  set Wt := fun g => RankinSelbergCharacterAtPlace w σ g * Φ2 Φ' g
  set S1 := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-((σ - τ) • vv n)) (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _
  set S2 := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _
  have mHs : ∀ s, Measurable (RankinSelbergCharacterAtPlace w (n := n) (K := K) s) := fun s =>
    ENNReal.measurable_ofReal.comp ((ad_cont.measurable.pow_const _).mul ((continuous_nw_lr_complexPlace w).measurable.pow_const _))
  have adIc : Continuous fun g : G K n => adI g.1 := (ad_cont (K := K) (ι := Fin n)).comp (continuous_fst.prodMk continuous_const)
  have mhw : ∀ s, Measurable (hwr w (n := n) (K := K) s) := fun s =>
    ENNReal.measurable_ofReal.comp ((adIc.measurable.pow_const _).mul ((continuous_nw_lr_complexPlace w).measurable.pow_const _))
  have mq : Measurable (qq w (n := n) (K := K) (σ - τ)) :=
    ENNReal.measurable_ofReal.comp ((continuous_ph_complex _).measurable.comp (continuous_apply w |>.comp (continuous_snd.comp continuous_fst)).measurable)
  have mFs : Measurable Fs := (measurable_compactAverageNormSqComplex w hW.cont).pow_const _
  have mGs : Measurable Gs := (measurable_compactAverageNormSqComplex w hW'.cont).pow_const _
  have mH1 : Measurable H1 := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
  have mH2 : Measurable H2 := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
  have mWt : Measurable Wt := (mHs σ).mul (m_Φ2 mΦ')
  have lFs : IsLeftInvariantUnder₂ (Zs w) Fs := (hW.lFq w).pow _
  have lGs : IsLeftInvariantUnder₂ (Zs w) Gs := (hW'.lFq w).pow _
  have lHs : ∀ s, IsLeftInvariantUnder₂ (Zs w) (RankinSelbergCharacterAtPlace w (n := n) s) := fun s => leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => Hs_rat w hn s hγ g) (fun u g => Hs_z w hn s u g)
  have lhw : ∀ s, IsLeftInvariantUnder₂ (Zs w) (hwr w (n := n) s) := fun s => leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => radialWeight_rat w hn s hγ g) (fun u g => radialWeight_central_mul w hn s u g)
  have lΦ2 : IsLeftInvariantUnder₂ (Zs w) (Φ2 (n := n) Φ') := leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => Φ2_rat w hΦ hn hγ g) (fun u g => Φ2_z w hΦ hn u g)
  have lq : IsLeftInvariantUnder₂ (Zs w) (qq w (n := n) (σ - τ)) := leftInvariant_leftInvarianceSetComplex w (fun γ hγ g => qq_rational_mul_complexPlace w hn _ hγ g) (fun u g => qq_zw_mul_complexPlace w _ u g)
  have lH1 : IsLeftInvariantUnder₂ (Zs w) H1 := ((lHs σ).mul lΦ2).mul (lhw _)
  have lH2 : IsLeftInvariantUnder₂ (Zs w) H2 := ((lHs σ).mul lΦ2).mul (lhw _)
  have lWt : IsLeftInvariantUnder₂ (Zs w) Wt := (lHs σ).mul lΦ2
  have kFs : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) Fs := fun k hk x => by simp only [Fs, compactAverageNormSqComplex_mul_jC w W hk]
  have kGs : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) Gs := fun k hk x => by simp only [Gs, compactAverageNormSqComplex_mul_jC w W' hk]
  have kH1 : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) H1 := fun k hk x => by simp only [H1, Hs_K w hn σ hk, Phi2_mul_jC w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]
  have kH2 : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) H2 := fun k hk x => by simp only [H2, Hs_K w hn σ hk, Phi2_mul_jC w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]
  have kWt : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) Wt := fun k hk x => by simp only [Wt, Hs_K w hn σ hk, Phi2_mul_jC w hΦ hn]
  have kq : IsRightInvariantUnder₄ (jC w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) (qq w (σ - τ)) := fun k hk x => qq_mul_jC_of_mem_KU w _ hk x
  have hWW : ∀ x, Wt x ^ 2 ≤ H1 x * H2 x := fun x => le_of_eq (by
    simp only [Wt, H1, H2]
    rw [show RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w (-τ) x * (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w τ x) =
      (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x) ^ 2 * (hwr w (-τ) x * hwr w τ x) by ring, radialWeight_pair w hn, mul_one])
  have q0 : ∀ x : G K n, qq w (σ - τ) x ≠ 0 := fun x => by simp [qq, LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos]
  have qt : ∀ x : G K n, qq w (σ - τ) x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hS1' : ∀ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, qq w (σ - τ) (x * jC w (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _ = qq w (σ - τ) x * S1 := fun x => by
    simp only [qq, w_mul]; exact sph _ _ _
  have hS2' : ∀ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, H1 (x * jC w (k.1 * a⁻¹)) * qq w (σ - τ) (x * jC w (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _ =
      H1 x * qq w (σ - τ) x * S2 := fun x => hS2 w hn h0' hΦ σ τ a⁻¹ x
  have sch := schur (lintegral_mul_right_withDensity w hD hn) (fun y => measurable_mul_const _) (measurable_mul_jC_mul w) mFs mGs mH1 mH2 mq mWt lFs lGs lH1 lq lWt
    kFs kGs kH1 kq kWt q0 qt hWW a hS1' hS2'
  have sq : ∀ f : ℝ≥0∞, (f ^ (1 / 2 : ℝ)) ^ 2 = f := fun f => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have A : ∀ (V : G K n → ℂ) (D : ℝ) (hV : WhittakerTypeComplexPlace w V D) (t : ℝ), cc n Φw (σ + t) *
      ∫⁻ x, (CompactAverageNormSqComplex w V x ^ (1 / 2 : ℝ)) ^ 2 * (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w t x) ∂ν =
      ∫⁻ g in DN, ‖V g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ t)) ∂μ := by
    intro V D hV t
    have mH : Measurable fun x => RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w t x := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
    simp only [sq]
    rw [lintegral_compactAverageNormSqComplex_mul w hD hn hV.cont (hV.lW2 w) mH (((lHs σ).mul lΦ2).mul (lhw _)) (fun k hk g => by
      simp only [Hs_K w hn σ hk, Phi2_mul_jC w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_complexPlace w) (show Measurable fun x => ‖V x‖ₑ ^ 2 * (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w t x)
        from (hV.cont.measurable.enorm.pow_const 2).mul mH)]
    have cv := conv w hD hn mΦw mΦ' hΦ (σ + t) (X := fun g => ‖V g‖ₑ ^ 2 * (RankinSelbergCharacterAtPlace w σ g * hwr w t g))
      ((hV.cont.measurable.enorm.pow_const 2).mul ((mHs σ).mul (mhw t)))
      (fun γ hγ g => by simp only [(hV.lW2 w) γ (Or.inl hγ), Hs_rat w hn σ hγ, radialWeight_rat w hn t hγ])
      (fun u g => by simp only [(hV.lW2 w) _ (Or.inr ⟨u, rfl⟩), Hs_z w hn σ u, radialWeight_central_mul w hn t u])
    have e2 : ∫⁻ g in DN, ‖V g‖ₑ ^ 2 * (RankinSelbergCharacterAtPlace w σ g * hwr w t g) * bt w g * Φ2 Φ' g ∂μ =
        ∫⁻ a in DN, ((bt w * (fun x => ‖V x‖ₑ ^ 2 * (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w t x)) : G K n → ℝ≥0∞) a) ∂μ :=
      lintegral_congr fun g => by simp only [Pi.mul_apply]; ring
    rw [← e2, ← cv]
    refine lintegral_congr fun g => ?_
    rw [wt_id w hn h0w h0' σ t g]; ring
  have A1 := A W C hW (-τ); have A2 := A W' C' hW' τ
  rw [← sub_eq_add_neg] at A1
  have A1' : cc n Φw (σ - τ) * ∫⁻ x, Fs x ^ 2 * H1 x ∂ν = _ := A1
  have A2' : cc n Φw (σ + τ) * ∫⁻ x, Gs x ^ 2 * H2 x ∂ν = _ := A2
  set X0 := fun g => Fs (g * jC w a) * Gs g * RankinSelbergCharacterAtPlace w σ g
  have mX0 : Measurable X0 := ((mFs.comp (measurable_mul_const _)).mul mGs).mul (mHs σ)
  have lX0 : ∀ γ ∈ ΓR K n 0, ∀ g, X0 (γ * g) = X0 g := fun γ hγ g => by
    simp only [X0, mul_assoc γ g, lFs γ (Or.inl hγ) (g * jC w a), lGs γ (Or.inl hγ) g, Hs_rat w hn σ hγ g]
  have zX0 : ∀ u g, X0 (zw w u * g) = X0 g := fun u g => by
    simp only [X0, mul_assoc (zw w u) g, lFs _ (Or.inr ⟨u, rfl⟩) (g * jC w a), lGs _ (Or.inr ⟨u, rfl⟩) g, Hs_z w hn σ u g]
  have cvX := conv w hD hn mΦw mΦ' hΦ σ mX0 lX0 zX0
  have step1 : ∫⁻ g in DN, ‖W (g * jC w a)‖ₑ * ‖W' g‖ₑ * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) *
      ENNReal.ofReal (ad g ^ σ)) ∂μ ≤ c1 * c2 * ∫⁻ g in DN, X0 g * rad w Φw σ g * Φ2 Φ' g ∂μ := by
    rw [← lintegral_const_mul (f := fun g => X0 g * rad w Φw σ g * Φ2 Φ' g) _ ((mX0.mul (m_rad w mΦw σ)).mul (m_Φ2 mΦ'))]
    refine lintegral_mono fun g => ?_
    have k1 := enorm_le_mul_compactAverageNormSqComplex_rpow w hW.cont hW.norm_sq_le_compact_average (g * jC w a)
    have k2 := enorm_le_mul_compactAverageNormSqComplex_rpow w hW'.cont hW'.norm_sq_le_compact_average g
    have e := wt_id w hn h0w h0' σ 0 g
    simp only [Real.rpow_zero, mul_one, radialWeight_zero, add_zero] at e
    rw [e]
    calc ‖W (g * jC w a)‖ₑ * ‖W' g‖ₑ * (RankinSelbergCharacterAtPlace w σ g * rad w Φw σ g * Φ2 Φ' g) ≤
        (c1 * Fs (g * jC w a)) * (c2 * Gs g) * (RankinSelbergCharacterAtPlace w σ g * rad w Φw σ g * Φ2 Φ' g) := by gcongr
      _ = _ := by simp only [X0]; ring
  have step4 : ∫⁻ g in DN, X0 g * bt w g * Φ2 Φ' g ∂μ = ∫⁻ x, Fs (x * jC w a) * (Gs x * Wt x) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_complexPlace w) (show Measurable fun x => Fs (x * jC w a) * (Gs x * Wt x) from
      ((mFs.comp (measurable_mul_const _)).mul (mGs.mul mWt)))]
    exact lintegral_congr fun g => by simp only [X0, Wt, Pi.mul_apply]; ring
  have hol := cc_holder (n := n) mΦw h0w σ τ
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc _ ≤ c1 * c2 * ∫⁻ g in DN, X0 g * rad w Φw σ g * Φ2 Φ' g ∂μ := step1
    _ = c1 * c2 * (cc n Φw σ * ∫⁻ x, Fs (x * jC w a) * (Gs x * Wt x) ∂ν) := by rw [cvX, step4]
    _ ≤ c1 * c2 * (cc n Φw σ * ((S1 * S2) ^ (1 / 2 : ℝ) * ((∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)))) := by gcongr
    _ ≤ c1 * c2 * ((cc n Φw (σ - τ) ^ (1 / 2 : ℝ) * cc n Φw (σ + τ) ^ (1 / 2 : ℝ)) * ((S1 * S2) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)))) := by gcongr
    _ = c1 * c2 * (S1 * S2) ^ (1 / 2 : ℝ) * ((cc n Φw (σ - τ) * ∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) *
        (cc n Φw (σ + τ) * ∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg (cc n Φw (σ - τ)) _ h2, ENNReal.mul_rpow_of_nonneg (cc n Φw (σ + τ)) _ h2]; ring
    _ = _ := by rw [A1', A2']
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
theorem sfin (μ : Measure (G K n)) [μ.IsHaarMeasure] : SFinite μ := by
  haveI : SecondCountableTopology (G K n) := AutomorphicRepresentationsGL.secondCountable_adelic_group
  haveI : SigmaCompactSpace (G K n) := sigmaCompactSpace_of_locallyCompact_secondCountable
  infer_instance
def tw (u : ℝ) : IdeleGroup₃ K := ((1, Pi.mulSingle w (Units.mk0 ((Real.exp u : ℝ) : ℂ) (by exact_mod_cast (Real.exp_pos u).ne'))), 1)
theorem zw_eq_scA_tw_complexPlace (u : ℝ) : (zw w u : G K n) = scA (tw w u) := by
  refine Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_
  · funext v; simp [zw, jC_apply₂, scA, tw]
  · by_cases h : v = w
    · subst h; simp [zw, jC_apply₂, scA, tw, scal]
    · simp [zw, jC_apply₂, scA, tw, Pi.mulSingle_eq_of_ne h]
  · simp [zw, jC_apply₂, scA, tw]
theorem WK_scA_mul {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} {φ : G K n → ℂ} (z : IdeleGroup₃ K) (c : ℂ) (h : ∀ g, φ (scA z * g) = c * φ g) (j) (g : G K n) :
    PartialWhittakerCoefficient χ j φ (scA z * g) = c * PartialWhittakerCoefficient χ j φ g := by
  simp only [PartialWhittakerCoefficient, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show φ (u.1.1 * (scA z * g)) * _ = c * (φ (u.1.1 * g) * _)
  rw [← mul_assoc, ← adelicScalar_comm, mul_assoc, h, mul_assoc]
theorem partialWhittakerCoefficient_add {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {φ ψ : G K n → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (j) :
    PartialWhittakerCoefficient χ j (φ + ψ) = PartialWhittakerCoefficient χ j φ + PartialWhittakerCoefficient χ j ψ := by
  funext g
  simp only [PartialWhittakerCoefficient, Pi.add_apply, add_mul]
  exact integral_add ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV j).integrableOn (RankinSelbergTheory.A1.continuous_whittakerIntegrand₂ hχ hφ j g)) ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV j).integrableOn (RankinSelbergTheory.A1.continuous_whittakerIntegrand₂ hχ hψ j g))
theorem partialWhittakerCoefficient_smul {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (c : ℂ) (φ : G K n → ℂ) (j) : PartialWhittakerCoefficient χ j (c • φ) = c • PartialWhittakerCoefficient χ j φ := by
  funext g; simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem finU_partialWhittakerCoefficient_complexPlace {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {φ : G K n → ℂ} (hc : Continuous φ)
    (hf : IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) φ) : IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) (PartialWhittakerCoefficient χ 1 φ) := by
  set S := (jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set (GL (Fin n) ℂ))
  set V := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k φ) '' S)
  have cV : ∀ ψ ∈ V, Continuous ψ := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem x hx => obtain ⟨k, -, rfl⟩ := hx; exact hc.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.const_smul c
  let L : V →ₗ[ℂ] (G K n → ℂ) :=
    { toFun := fun ψ => PartialWhittakerCoefficient χ 1 ψ.1, map_add' := fun a b => partialWhittakerCoefficient_add hχ (cV _ a.2) (cV _ b.2) 1,
      map_smul' := fun c a => partialWhittakerCoefficient_smul c a.1 1 }
  haveI : FiniteDimensional ℂ V := hf
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨⟨SymplecticTransfer.rt k φ, Submodule.subset_span ⟨k, hk, rfl⟩⟩, funext fun g => ?_⟩
  show PartialWhittakerCoefficient χ 1 (SymplecticTransfer.rt k φ) g = SymplecticTransfer.rt k (PartialWhittakerCoefficient χ 1 φ) g
  rw [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂]; rfl
theorem exists_whittakerTypeComplexPlace (hK : KFiniteMajorantComplexPlace) (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) {φ : G K n → ℂ} (hφ : φ ∈ π.1) (sc : IsSmoothBoundedCuspidal φ)
    (hf : IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) φ) : ∃ C, WhittakerTypeComplexPlace w (PartialWhittakerCoefficient (χb K true) 1 φ) C := by
  have cφ : Continuous φ := sc.cont
  have cW := RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) cφ 1
  obtain ⟨C, hC⟩ := hK K n w _ cW (finU_partialWhittakerCoefficient_complexPlace w (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) cφ hf)
  obtain ⟨ω, hω⟩ := π.exists_cc
  refine ⟨C, cW, fun γ hγ g => congrArg norm (RankinSelbergTheory.C2.W_inv (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (RankinSelbergTheory.C2.pa_of_au sc.toAu) (k := 0) (by omega) γ hγ g),
    fun u g => ?_, hC⟩
  rw [zw_eq_scA_tw_complexPlace, WK_scA_mul (tw w u) (ω.χ (tw w u)) (fun g => hω φ hφ _ g), norm_mul, RankinSelbergTheory.UnitaryExponents.norm_centralCharacter_eq_one_of_unitary hu hω, one_mul]
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem span_mem {π : Cusp K (Fin n)} {ψ : G K n → ℂ} (h : ψ ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ}) : ψ ∈ π.1 ∧ Continuous ψ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨hx.1, hx.2.1.cont⟩
  | zero => exact ⟨π.1.zero_mem, continuous_const⟩
  | add x y _ _ hx hy => exact ⟨π.1.add_mem hx.1 hy.1, hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨π.1.smul_mem c hx.1, hx.2.const_smul c⟩
theorem ennreal_add_sq_le_four_mul_sq_add_four_mul_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := by
  rcases le_total a b with h | h
  · calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
      _ = 4 * b ^ 2 := by ring
      _ ≤ _ := le_add_self
  · calc (a + b) ^ 2 ≤ (a + a) ^ 2 := by gcongr
      _ = 4 * a ^ 2 := by ring
      _ ≤ _ := le_self_add
def HasLandauBound (μ : Measure (G K n)) (DN : Set (G K n)) (Φ : AdelicRowVector K (Fin n) → ℂ) (ψ : G K n → ℂ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε → ENNReal.ofReal (σ - 1) *
    ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 ψ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ ≤ ENNReal.ofReal C
theorem HasLandauBound.span {π : Cusp K (Fin n)} {μ : Measure (G K n)} {DN : Set (G K n)} {Φ : AdelicRowVector K (Fin n) → ℂ}
    (mΦ : Measurable fun g : G K n => ‖Φ (lr g)‖ₑ) (h : ∀ φ, HasProductWhittakerFunction π φ → HasLandauBound μ DN Φ φ) {ψ : G K n → ℂ} (hψ : ψ ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ}) : HasLandauBound μ DN Φ ψ := by
  have key : ∀ ψ ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ}, HasLandauBound μ DN Φ ψ := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨1, 0, one_pos, fun σ τ _ _ _ => by simp [PartialWhittakerCoefficient]⟩
    | add x y hx' hy' hx hy =>
      obtain ⟨ε1, C1, e1, h1⟩ := hx; obtain ⟨ε2, C2, e2, h2⟩ := hy
      refine ⟨min ε1 ε2, 4 * max C1 0 + 4 * max C2 0, lt_min e1 e2, fun σ τ s1 s2 t => ?_⟩
      have a1 := h1 σ τ s1 s2 (t.trans (min_le_left _ _)); have a2 := h2 σ τ s1 s2 (t.trans (min_le_right _ _))
      rw [partialWhittakerCoefficient_add (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (span_mem hx').2 (span_mem hy').2]
      set R : G K n → ℝ≥0∞ := fun g => ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ)
      have mR : Measurable R := mΦ.mul (ENNReal.measurable_ofReal.comp ((ad_cont.measurable.pow_const _).mul
        (((ad_cont (K := K) (ι := Fin n)).comp (continuous_fst.prodMk continuous_const)).measurable.pow_const _)))
      have mx : Measurable fun g => ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 :=
        (RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (span_mem hx').2 1).measurable.enorm.pow_const 2
      have pt : ∀ g, ‖(PartialWhittakerCoefficient (χb K true) 1 x + PartialWhittakerCoefficient (χb K true) 1 y) g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ≤
          4 * (‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * R g) + 4 * (‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * R g) := by
        intro g
        have := ennreal_add_sq_le_four_mul_sq_add_four_mul_sq ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ
        have e : ‖(PartialWhittakerCoefficient (χb K true) 1 x + PartialWhittakerCoefficient (χb K true) 1 y) g‖ₑ ^ 2 ≤ 4 * ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 + 4 * ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 :=
          le_trans (by gcongr; exact enorm_add_le _ _) this
        calc _ = ‖(PartialWhittakerCoefficient (χb K true) 1 x + PartialWhittakerCoefficient (χb K true) 1 y) g‖ₑ ^ 2 * R g := by simp only [R, mul_assoc]
          _ ≤ (4 * ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 + 4 * ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2) * R g := by gcongr
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, (4 * (‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * R g) + 4 * (‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * R g)) ∂μ := by
            gcongr with g; exact pt g
        _ = 4 * (ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ) +
            4 * (ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ) := by
            have my : Measurable fun g => ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 :=
              (RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (span_mem hy').2 1).measurable.enorm.pow_const 2
            rw [lintegral_add_left (f := fun g => 4 * (‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * R g)) ((mx.mul mR).const_mul _),
              lintegral_const_mul 4 (f := fun g => ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * R g) (mx.mul mR),
              lintegral_const_mul 4 (f := fun g => ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * R g) (my.mul mR)]
            have ex : ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * R g ∂μ =
                ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 x g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ :=
              lintegral_congr fun g => by simp only [R, mul_assoc]
            have ey : ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * R g ∂μ =
                ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 y g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ :=
              lintegral_congr fun g => by simp only [R, mul_assoc]
            rw [ex, ey]; ring
        _ ≤ 4 * ENNReal.ofReal (max C1 0) + 4 * ENNReal.ofReal (max C2 0) := by
            gcongr
            · exact a1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            · exact a2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_mul (by norm_num)]; norm_num
    | smul c x hx' hx =>
      obtain ⟨ε1, C1, e1, h1⟩ := hx
      refine ⟨ε1, ‖c‖ ^ 2 * max C1 0, e1, fun σ τ s1 s2 t => ?_⟩
      rw [partialWhittakerCoefficient_smul]
      simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
      rw [lintegral_const_mul' _ _ (by simp), mul_left_comm, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      gcongr
      refine le_trans (le_of_eq ?_) ((h1 σ τ s1 s2 t).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      simp only [mul_assoc]
  exact key ψ hψ
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {n j : ℕ}
theorem sum_lt (f : ℕ → ℝ) (hj : j ≤ n) : ∑ a : Fin n with a.val < j, f a.val = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) n,
    ← Finset.sum_range_add_sum_Ico _ hj]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)),
    Finset.sum_congr rfl (fun i hi => if_neg (not_lt.2 (Finset.mem_Ico.1 hi).1)), Finset.sum_const_zero, add_zero]
theorem two_mul_sj_re_rhoB (hj : j ≤ n) : 2 * LocalHarmonicAnalysis.Lr.L.sj j (fun a : Fin n => (rhoB n a).re) = j * ((n : ℝ) - j) := by
  simp only [LocalHarmonicAnalysis.Lr.L.sj, LocalHarmonicAnalysis.Lr.L.rho_re]
  rw [sum_lt (fun i => ((n : ℝ) - 1) / 2 - i) hj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (∑ i ∈ Finset.range j, (i : ℝ)) * 2 = j * ((j : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · have := Finset.sum_range_id_mul_two j
      have e : ((∑ i ∈ Finset.range j, i : ℕ) : ℝ) * 2 = ((j * (j - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one, Nat.cast_sum] at e
      exact e
  linarith
theorem sj_smul_vv (hj : j < n) (s : ℝ) : LocalHarmonicAnalysis.Lr.L.sj j (s • vv n) = s * j := by
  simp only [LocalHarmonicAnalysis.Lr.L.sj, Pi.smul_apply, smul_eq_mul]
  have e : ∀ a : Fin n, s * vv n a = (fun i : ℕ => s * (if i + 1 = n then (1 : ℝ) - n else 1)) a.val := fun a => rfl
  simp only [e]
  rw [sum_lt (fun i : ℕ => s * (if i + 1 = n then (1 : ℝ) - n else 1)) hj.le]
  rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (by have := Finset.mem_range.1 hi; omega), mul_one])]
  simp [mul_comm]
end RankinSelbergTheory.H
end
end
