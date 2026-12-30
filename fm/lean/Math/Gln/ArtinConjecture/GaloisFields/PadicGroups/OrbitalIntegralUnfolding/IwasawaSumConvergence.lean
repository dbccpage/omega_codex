import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.IwasawaTerm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem sum_prod (r : ℕ) {f : ℤ → ℝ} (h0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Summable fun a : Fin r → ℤ => ∏ i, f (a i) := by
  induction r with
  | zero => exact Summable.of_finite
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℤ).summable_iff]
    have := hf.mul_of_nonneg ih h0 fun a => Finset.prod_nonneg fun i _ => h0 (a i)
    refine this.congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem sum_half {q : ℝ} (hq : 1 < q) (c : ℕ) :
    Summable fun i : ℤ => if -(c : ℤ) ≤ i then q ^ (-i) else 0 := by
  rw [← (Equiv.addRight (-(c : ℤ))).summable_iff]
  have e : (fun i : ℤ => if -(c : ℤ) ≤ i then q ^ (-i) else 0) ∘ Equiv.addRight (-(c : ℤ)) =
      fun i : ℤ => if 0 ≤ i then q ^ c * q ^ (-i) else 0 := by
    funext i
    simp only [Function.comp_apply, Equiv.coe_addRight]
    by_cases h : 0 ≤ i
    · rw [if_pos (by omega), if_pos h, ← zpow_natCast, ← zpow_add₀ (by linarith : q ≠ 0)]
      congr 1; ring
    · rw [if_neg (by omega), if_neg h]
  rw [e]
  refine Summable.of_nat_of_neg ?_ ?_
  · have := (summable_geometric_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hq)).mul_left (q ^ c)
    refine this.congr fun m => ?_
    rw [if_pos (by omega), _root_.zpow_neg, zpow_natCast, inv_pow]
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    rw [if_neg]
    simp only [Finset.mem_singleton] at hm
    omega

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

local instance : BorelSpace Q.x.K := ⟨rfl⟩
local instance : BorelSpace Q.y.K := ⟨rfl⟩
local instance (priority := high) localMatrixMeasurableSpace : MeasurableSpace (RamanujanSelberg.KO Q.x.v r) := borel _
local instance : BorelSpace (RamanujanSelberg.KO Q.x.v r) := ⟨rfl⟩

theorem koC (r : ℕ) : CompactSpace (RamanujanSelberg.KO Q.x.v r) :=
  (LocalCorrespondence.LocalFunctionalEquation.integralGLContinuousMulEquiv Q.x r).symm.toHomeomorph.compactSpace

theorem secondCountableTopology_KO (r : ℕ) : SecondCountableTopology (RamanujanSelberg.KO Q.x.v r) :=
  have := LocalCorrespondence.LocalFunctionalEquation.sc2 Q.x.v r
  (LocalCorrespondence.LocalFunctionalEquation.integralGLContinuousMulEquiv Q.x r).toHomeomorph.secondCountableTopology

def G3 (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (μ : Fin r → ℤ)
    (w : RamanujanSelberg.KO Q.x.v r × OrbitVariables Q n r) : ℂ :=
  OrbitSideWhittakerWeight Q n W' s (pt Q.Dx μ w.1) * OrbitIntegrand Q hr Φ (pt Q.Dx μ w.1).val w.2

theorem low (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ c0 : ℕ, ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ μ kk p, OrbitIntegrand Q hr Φ (pt Q.Dx μ kk).val p ≠ 0 →
      (∀ i, -(c0 : ℤ) ≤ μ i) ∧ HasEntriesNormLe (pt Q.Dx μ kk).val C0 := by
  obtain ⟨R, hR⟩ := (supp_box Q h hM hr hΦ).1
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt R (qv1 (x := Q.x))
  refine ⟨c0, (SymplecticTransfer.qv Q.x.v : ℝ) ^ c0, one_le_pow₀ (qv1 (x := Q.x)).le, fun μ kk p hp => ?_⟩
  set U := Q.uK (sh Q h p).1 with hU
  have hi : HasEntriesNormLe ((kk.1⁻¹).val.map Q.σ) 1 := HasEntriesNormLe.bar Q (maximalCompact_norm_entries_le_one kk).2
  have hA := hR _ p hp
  have hR0 : (0 : ℝ) ≤ R := (norm_nonneg _).trans (hA ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩)
  have hT := hA.mul hi hR0 zero_le_one
  have e : U⁻¹ * (pt Q.Dx μ kk).val.map Q.σ * (kk.1⁻¹).val.map Q.σ =
      U⁻¹ * diagonal fun i => Q.σ (Q.Dx.ϖ ^ μ i).val := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, pt_val, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      Matrix.diagonal_map (map_zero Q.σ)]
  rw [e, mul_one] at hT
  have hμ : ∀ i, (SymplecticTransfer.qv Q.x.v : ℝ) ^ (-μ i) ≤ R := fun i => by
    have := hT i i
    rwa [Matrix.mul_diagonal, norm_mul, hU, inv_tri, if_pos rfl, norm_one, one_mul, ArtinGaloisProofs.InertUnramifiedVector.norm_σ,
      ϖ_norm] at this
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · by_contra hlt
    have h1 := (hμ i).trans hc0.le
    rw [← zpow_natCast, zpow_le_zpow_iff_right₀ (qv1 (x := Q.x))] at h1
    omega
  · rw [pt_val, Matrix.diagonal_mul, norm_mul, ϖ_norm, ← mul_one ((SymplecticTransfer.qv Q.x.v : ℝ) ^ c0)]
    exact mul_le_mul ((hμ i).trans hc0.le) ((maximalCompact_norm_entries_le_one kk).1 i j) (norm_nonneg _) (pow_nonneg (zero_le_one.trans (qv1 (x := Q.x)).le) _)

def wt (μ : Fin r → ℤ) : ℂ := ∏ i, (Q.x.q : ℂ) ^ (((r : ℤ) - 1 - 2 * i.val) * μ i)

theorem wt_le (μ : Fin r → ℤ) : ‖wt Q μ‖ ≤ (SymplecticTransfer.qv Q.x.v : ℝ) ^ (r * ∑ i, (μ i).natAbs) := by
  rw [wt, norm_prod, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow, Complex.norm_natCast, q_eq, ← zpow_natCast]
  refine zpow_le_zpow_right₀ (qv1 (x := Q.x)).le ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Nat.cast_mul, Int.natCast_natAbs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := i.isLt
  rw [abs_le]
  constructor <;> omega

theorem norm_absDet_iwasawaPoint (μ : Fin r → ℤ) (kk : RamanujanSelberg.KO Q.x.v r) (z : ℂ) :
    ‖Q.absDetPow (pt Q.Dx μ kk) z‖ = (SymplecticTransfer.qv Q.x.v : ℝ) ^ (-((∑ i, μ i : ℤ) : ℝ) * z.re) := by
  rw [QL.absDetPow, pt_det, Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _), ← Real.rpow_intCast,
    ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ _).le, Int.cast_neg]

theorem continuous_iwasawaTermIntegrand (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    (h : n = r + (M + r)) {W' : Q.x.G r → ℂ} (hW : Continuous W') (s : ℂ) (μ : Fin r → ℤ) :
    Continuous (G3 Q hr Φ W' s μ) := by
  refine Continuous.mul ?_ ?_
  · refine (hW.comp ((cont_pt Q.Dx μ).comp continuous_fst)).mul ?_
    simp only [QL.absDetPow, pt_det]
    exact continuous_const
  · exact continuous_orbitIntegrand Q h hM hr hΦ _ ((Units.continuous_val.comp (cont_pt Q.Dx μ)).comp continuous_fst) _ continuous_snd

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem bound (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {W' : Q.x.G r → ℂ} (hc : Continuous W') (hg : GaugeA Q.Dx W' ((Q.x.q : ℝ) ^ (2 * r))) {E : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ k : ℤ, (mR Q n r).real (Metric.closedBall 0 ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k)) ≤ V * ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k) ^ E)
    (s : ℂ)
    (hs : ((r + 2 * r + (M + 2) * E + n + 1 : ℕ) : ℝ) ≤ s.re) :
    (∀ μ, Integrable (G3 Q hr Φ W' s μ) ((Q.Dx.dk r).prod (mR Q n r))) ∧
    ∃ B : (Fin r → ℤ) → ℝ, Summable B ∧ ∀ μ, ‖wt Q μ‖ * ∫ w, ‖G3 Q hr Φ W' s μ w‖ ∂(Q.Dx.dk r).prod (mR Q n r) ≤ B μ := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have := Q.Dx.haarK r
  have := koC Q r
  have := secondCountableTopology_KO Q r
  set q : ℝ := SymplecticTransfer.qv Q.x.v with hqdef
  have hq : 1 < q := qv1 (x := Q.x)
  have hq0 : 0 < q := one_pos.trans hq
  obtain ⟨c, C, hCg⟩ := hg
  obtain ⟨BΦ, -, hBΦ⟩ := (phi_bd Q hΦ).1
  obtain ⟨c0, C0, hC0, hlow⟩ := low Q h hM hr hΦ
  obtain ⟨C1, hC1, hbox⟩ := (supp_box Q h hM hr hΦ).2 C0 hC0
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C1 hq
  set S : (Fin r → ℤ) → ℕ := fun μ => ∑ i, (μ i).natAbs with hS
  set σr : ℝ := (s - ((n : ℂ) - r - 1) / 2).re with hσ
  have hsupp : ∀ μ kk p, OrbitIntegrand Q hr Φ (pt Q.Dx μ kk).val p ≠ 0 →
      (∀ i, -(c0 : ℤ) ≤ μ i) ∧ ‖p‖ ≤ q ^ (K + (M + 2) * S μ) := by
    intro μ kk p hp
    obtain ⟨hμ, hLa⟩ := hlow μ kk p hp
    refine ⟨hμ, (hbox (pt Q.Dx μ kk) p hLa hp (q ^ S μ) (one_le_pow₀ hq.le) ?_).trans ?_⟩
    · rw [pt_det, ← _root_.zpow_neg, neg_neg, ← zpow_natCast]
      refine zpow_le_zpow_right₀ hq.le ?_
      rw [hS]; push_cast
      exact Finset.sum_le_sum fun i _ => le_abs_self _
    · rw [← pow_mul, mul_comm (S μ), pow_add]
      exact mul_le_mul_of_nonneg_right hK.le (by positivity)
  set box : (Fin r → ℤ) → Set (RamanujanSelberg.KO Q.x.v r × OrbitVariables Q n r) :=
    fun μ => Set.univ ×ˢ Metric.closedBall 0 (q ^ (K + (M + 2) * S μ)) with hboxd
  set Bd : (Fin r → ℤ) → ℝ := fun μ =>
    if ∀ i, -(c0 : ℤ) ≤ μ i then |C| * q ^ (2 * r * S μ) * q ^ (-((∑ i, μ i : ℤ) : ℝ) * σr) * |BΦ| else 0 with hBd
  have hpw : ∀ μ w, ‖G3 Q hr Φ W' s μ w‖ ≤ (box μ).indicator (fun _ => Bd μ) w := by
    intro μ w
    by_cases hw : OrbitIntegrand Q hr Φ (pt Q.Dx μ w.1).val w.2 = 0
    · rw [G3, hw, mul_zero, norm_zero]
      refine Set.indicator_nonneg (fun _ _ => ?_) _
      simp only [hBd]; split_ifs <;> positivity
    · obtain ⟨hμ, hp⟩ := hsupp μ w.1 w.2 hw
      rw [Set.indicator_of_mem (by exact ⟨trivial, by simpa using hp⟩)]
      simp only [hBd]
      rw [if_pos hμ, G3, OrbitSideWhittakerWeight, norm_mul, norm_mul, norm_absDet_iwasawaPoint]
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _))
        ((norm_orbitIntegrand_le Q (hr := hr) hBΦ _ _).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      have := (hCg μ w.1).2
      rw [ev_pt] at this
      refine this.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
      rw [q_eq, ← pow_mul]
  have hcomp : ∀ μ, HasCompactSupport (G3 Q hr Φ W' s μ) := fun μ =>
    HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall 0 (q ^ (K + (M + 2) * S μ)))) fun w hw => by
      have := hpw μ w
      rwa [Set.indicator_of_notMem hw, norm_le_zero_iff] at this
  have : SecondCountableTopology (OrbitVariables Q n r) := inferInstance
  have hI : ∀ μ, Integrable (G3 Q hr Φ W' s μ) ((Q.Dx.dk r).prod (mR Q n r)) := fun μ =>
    (continuous_iwasawaTermIntegrand Q hM hr hΦ h hc s μ).integrable_of_hasCompactSupport (hcomp μ)
  refine ⟨hI, ?_⟩
  set D0 : ℝ := |C| * |BΦ| * (Q.Dx.dk r).real Set.univ * (V * q ^ (E * K)) with hD0
  refine ⟨fun μ => D0 * q ^ (((2 * r * c0 * (r + 2 * r + (M + 2) * E) : ℕ) : ℝ) + ((r * c0 : ℕ) : ℝ) * σr) *
    ∏ i, (if -(c0 : ℤ) ≤ μ i then q ^ (-μ i) else 0) * q ^ c0, ?_, fun μ => ?_⟩
  · refine (sum_prod r (f := fun i : ℤ => (if -(c0 : ℤ) ≤ i then q ^ (-i) else 0) * q ^ c0)
      (fun i => ?_) ((sum_half hq c0).mul_right _)).mul_left _
    split_ifs <;> positivity
  refine (mul_le_mul (wt_le Q μ) (integral_mono (hI μ).norm ?_ (hpw μ)) (integral_nonneg fun _ => norm_nonneg _)
    (by positivity)).trans ?_
  · refine (integrable_indicator_iff ((isCompact_univ.prod (isCompact_closedBall _ _)).measurableSet)).2 ?_
    exact integrableOn_const (isCompact_univ.prod (isCompact_closedBall _ _)).measure_lt_top.ne (by simp)
  rw [integral_indicator_const _ (isCompact_univ.prod (isCompact_closedBall _ _)).measurableSet, smul_eq_mul,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hball : (mR Q n r (Metric.closedBall 0 (q ^ (K + (M + 2) * S μ)))).toReal ≤
      V * q ^ (E * K) * q ^ (E * ((M + 2) * S μ)) := by
    have := hvol ((K + (M + 2) * S μ : ℕ) : ℤ)
    rw [zpow_natCast, measureReal_def] at this
    refine this.trans (le_of_eq ?_)
    rw [← pow_mul, mul_assoc, ← pow_add]
    congr 2; ring
  simp only [hBd]
  split_ifs with hμ
  · have hprod : ∏ i, (if -(c0 : ℤ) ≤ μ i then q ^ (-μ i) else 0) * q ^ c0 = q ^ (-(∑ i, μ i) + (r * c0 : ℕ) : ℤ) := by
      simp only [hμ, if_true]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm c0 r,
        zpow_add₀ hq0.ne', zpow_natCast, ← Finset.sum_neg_distrib]
      congr 1
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq0.ne', ih]
    rw [hprod]
    calc q ^ (r * S μ) * (((Q.Dx.dk r) Set.univ).toReal * (mR Q n r (Metric.closedBall 0 (q ^ (K + (M + 2) * S μ)))).toReal *
          (|C| * q ^ (2 * r * S μ) * q ^ (-((∑ i, μ i : ℤ) : ℝ) * σr) * |BΦ|))
        ≤ q ^ (r * S μ) * (((Q.Dx.dk r) Set.univ).toReal * (V * q ^ (E * K) * q ^ (E * ((M + 2) * S μ))) *
          (|C| * q ^ (2 * r * S μ) * q ^ (-((∑ i, μ i : ℤ) : ℝ) * σr) * |BΦ|)) := by gcongr
      _ = D0 * (q ^ ((r + 2 * r + (M + 2) * E) * S μ) * q ^ (-((∑ i, μ i : ℤ) : ℝ) * σr)) := by
          rw [hD0, measureReal_def]; ring
      _ ≤ _ := by
          refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ D0 by positivity)) (mul_assoc _ _ _).symm
          rw [← Real.rpow_natCast q, ← Real.rpow_intCast, ← Real.rpow_add hq0,
            ← Real.rpow_add hq0]
          refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
          have hge : -((r * c0 : ℕ) : ℤ) ≤ ∑ i, μ i := by
            have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hμ i
            simpa [mul_comm] using this
          have hSle : ((S μ : ℕ) : ℤ) ≤ ∑ i, μ i + (2 * r * c0 : ℕ) := by
            rw [hS]; push_cast
            calc ∑ i, |μ i| ≤ ∑ i, (μ i + 2 * (c0 : ℤ)) := Finset.sum_le_sum fun i _ => by
                  have := hμ i
                  rw [abs_le]; constructor <;> omega
              _ = _ := by simp [Finset.sum_add_distrib] <;> ring
          have hge' : (-((r * c0 : ℕ) : ℝ)) ≤ ((∑ i, μ i : ℤ) : ℝ) := by exact_mod_cast hge
          have hSle' : (S μ : ℝ) ≤ ((∑ i, μ i : ℤ) : ℝ) + ((2 * r * c0 : ℕ) : ℝ) := by exact_mod_cast hSle
          have hσ' : ((r + 2 * r + (M + 2) * E : ℕ) : ℝ) + 1 ≤ σr := by
            have e : σr = s.re - ((n : ℝ) - r - 1) / 2 := by simp [hσ, Complex.div_re] <;> ring
            have : (r : ℝ) ≥ 0 := by positivity
            have : (n : ℝ) ≥ 0 := by positivity
            rw [e]; push_cast at hs ⊢; linarith
          push_cast at hge' hSle' hσ' ⊢
          have he0 : (0 : ℝ) ≤ (r : ℝ) + 2 * r + (M + 2) * E := by positivity
          generalize ((r : ℝ) + 2 * r + (M + 2) * E) = e0 at hσ' he0 ⊢
          have hR : (0 : ℝ) ≤ (r : ℝ) * c0 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hSle' he0, mul_nonneg hR he0, hR,
            mul_nonneg (sub_nonneg.2 hσ') (neg_le_iff_add_nonneg.1 hge')]
  · rw [mul_zero, mul_zero]
    have hh : ∀ i, 0 ≤ (if -(c0 : ℤ) ≤ μ i then q ^ (-μ i) else 0) * q ^ c0 := fun i => by
      split_ifs <;> positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hh i)

end ArtinGaloisProofs.InertUnfolding₂
