import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [NormOneClass B] [CompleteSpace B] {h : ℕ}

def isTopNilpotentBounded (x : B) : Prop := ‖x‖ ≤ 1 ∧ ∃ k : ℕ, 0 < k ∧ ‖x ^ k‖ < 1

def convergesOnOpenPolydisc (f : padicComplexPowerSeries p h) : Prop := ∀ r : ℝ, 0 < r → r < 1 → f ∈ tateAlgebraEqualRadius ℂ_[p] h r

def evalNilpotent (io : ℂ_[p] →+* K) (x : Fin h → B) (f : padicComplexPowerSeries p h) : B :=
  ∑' I : Fin h →₀ ℕ, io (MvPowerSeries.coeff I f) • ∏ i, x i ^ I i


theorem ev_le_aux {a b c C e : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a * c ≤ e)
    (h2 : b ≤ C * c) : a * b ≤ C * e :=
  calc a * b ≤ a * (C * c) := mul_le_mul_of_nonneg_left h2 ha
    _ = C * (a * c) := by ring
    _ ≤ C * e := mul_le_mul_of_nonneg_left h1 hC


theorem ev_pow_le {x : B} (hx : isTopNilpotentBounded x) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖x ^ n‖ ≤ C * θ ^ n := by
  obtain ⟨hx1, k, hk, hxk⟩ := hx
  set a := ‖x ^ k‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set θ : ℝ := max (1 / 2) (a ^ ((k : ℝ)⁻¹)) with hθ
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk' : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hk)
  have hθ1 : θ < 1 := max_lt (by norm_num) (Real.rpow_lt_one ha0 hxk hk')
  have hθk : a ≤ θ ^ k := by
    calc a = (a ^ ((k : ℝ)⁻¹)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha0, inv_mul_cancel₀ (by exact_mod_cast hk.ne'),
            Real.rpow_one]
      _ ≤ θ ^ k := pow_le_pow_left₀ (Real.rpow_nonneg ha0 _) (le_max_right _ _) k
  refine ⟨θ, hθ0, hθ1, (θ ^ k)⁻¹, by positivity, fun n => ?_⟩
  have hn : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have hmod : n % k < k := Nat.mod_lt _ hk
  have hpk : 0 < θ ^ k := pow_pos hθ0 _
  have hpm : 0 < θ ^ (n % k) := pow_pos hθ0 _
  calc ‖x ^ n‖ = ‖(x ^ k) ^ (n / k) * x ^ (n % k)‖ := by rw [← pow_mul, ← pow_add, ← hn]
    _ ≤ ‖(x ^ k) ^ (n / k)‖ * ‖x ^ (n % k)‖ := norm_mul_le _ _
    _ ≤ a ^ (n / k) * 1 :=
        mul_le_mul (norm_pow_le _ _) ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx1))
          (norm_nonneg _) (pow_nonneg ha0 _)
    _ ≤ (θ ^ k) ^ (n / k) := by rw [mul_one]; exact pow_le_pow_left₀ ha0 hθk _
    _ = θ ^ n / θ ^ (n % k) := by
        rw [← pow_mul, eq_div_iff hpm.ne', ← pow_add, ← hn]
    _ ≤ θ ^ n / θ ^ k :=
        div_le_div_of_nonneg_left (pow_nonneg hθ0.le _) hpk
          (pow_le_pow_of_le_one hθ0.le hθ1.le hmod.le)
    _ = (θ ^ k)⁻¹ * θ ^ n := by rw [div_eq_mul_inv, mul_comm]

theorem ev_unif (t : Fin h → ℝ) (ht : ∀ i, t i < 1) (r₀ : ℝ) (hr₀ : r₀ < 1) :
    ∃ s : ℝ, r₀ ≤ s ∧ s < 1 ∧ ∀ i, t i ≤ s := by
  refine ⟨(insert r₀ (Finset.univ.image t)).max' (Finset.insert_nonempty _ _),
    Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, fun i => Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rw [Finset.max'_lt_iff]
  intro y hy
  rw [Finset.mem_insert, Finset.mem_image] at hy
  rcases hy with rfl | ⟨i, _, rfl⟩
  · exact hr₀
  · exact ht i

theorem ev_mono_le {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ I : Fin h →₀ ℕ, ‖∏ i, x i ^ I i‖ ≤ C * θ ^ multiIndexTotalDegree I := by
  choose θ hθ0 hθ1 C hC hb using fun i => ev_pow_le (hx i)
  obtain ⟨t, hth, ht1, hts⟩ := ev_unif θ hθ1 (1 / 2) (by norm_num)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) hth
  refine ⟨t, ht0, ht1, ∏ i, C i, Finset.prod_nonneg fun i _ => hC i, fun I => ?_⟩
  rw [AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndexTotalDegree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  exact (hb i (I i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hθ0 i).le (hts i) _) (hC i))

theorem ev_prod_le_one {x : Fin h → B} (hx : ∀ i, ‖x i‖ ≤ 1) (I : Fin h →₀ ℕ) :
    ‖∏ i, x i ^ I i‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (hx i)))

theorem ev_summable_mul {ι κ : Type} {F : ι → B} {G : κ → B} (hF : Summable F)
    (hG : Summable G) : Summable fun k : ι × κ => F k.1 * G k.2 := by
  let _ : NonarchimedeanRing B := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  exact hF.mul_of_nonarchimedean hG

theorem continuous_of_norm_map_eq (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) : Continuous io :=
  AddMonoidHomClass.continuous_of_bound io 1 fun a => by rw [hio, one_mul]

theorem ev_term_le (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) {x : Fin h → B}
    (hx : ∀ i, isTopNilpotentBounded (x i)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : padicComplexPowerSeries p h) (I : Fin h →₀ ℕ),
      ‖io (MvPowerSeries.coeff I f) • ∏ i, x i ^ I i‖ ≤
        C * (‖MvPowerSeries.coeff I f‖ * s ^ multiIndexTotalDegree I) := by
  obtain ⟨θ, hθ0, hθ1, C, hC, hb⟩ := ev_mono_le hx
  refine ⟨θ, hθ0, hθ1, C, hC, fun f I => ?_⟩
  rw [norm_smul, hio]
  exact ev_le_aux hC (norm_nonneg _) le_rfl (hb I)

variable (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖)
include hio

theorem evalNilpotent_summable {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) :
    Summable fun I : Fin h →₀ ℕ => io (MvPowerSeries.coeff I f) • ∏ i, x i ^ I i := by
  obtain ⟨s, hs0, hs1, C, hC, hb⟩ := ev_term_le io hio hx
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have ht := (AbsoluteGrothendieck.MultivariableSenOperator.J.tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra (hf s hs0 hs1)).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero_norm (fun I => hb f I) ht

theorem convergesOnOpenPolydisc_add {f g : padicComplexPowerSeries p h} (hf : convergesOnOpenPolydisc f) (hg : convergesOnOpenPolydisc g) : convergesOnOpenPolydisc (f + g) := by
  exact fun r hr0 hr1 => add_mem (hf r hr0 hr1) (hg r hr0 hr1)

theorem convergesOnOpenPolydisc_mul {f g : padicComplexPowerSeries p h} (hf : convergesOnOpenPolydisc f) (hg : convergesOnOpenPolydisc g) : convergesOnOpenPolydisc (f * g) := by
  exact fun r hr0 hr1 => mul_mem (hf r hr0 hr1) (hg r hr0 hr1)

theorem evalNilpotent_add {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f g : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) (hg : convergesOnOpenPolydisc g) :
    evalNilpotent io x (f + g) = evalNilpotent io x f + evalNilpotent io x g := by
  have h1 := evalNilpotent_summable io hio hx hf
  have h2 := evalNilpotent_summable io hio hx hg
  unfold evalNilpotent
  rw [← h1.tsum_add h2]
  congr 1
  funext I
  rw [map_add, map_add, add_smul]

theorem evalNilpotent_mul {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f g : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) (hg : convergesOnOpenPolydisc g) :
    evalNilpotent io x (f * g) = evalNilpotent io x f * evalNilpotent io x g := by
  have h1 := evalNilpotent_summable io hio hx hf
  have h2 := evalNilpotent_summable io hio hx hg
  have h3 : Summable fun k : (Fin h →₀ ℕ) × (Fin h →₀ ℕ) =>
      (io (MvPowerSeries.coeff k.1 f) • ∏ i, x i ^ k.1 i) *
        (io (MvPowerSeries.coeff k.2 g) • ∏ i, x i ^ k.2 i) :=
    ev_summable_mul (F := fun I => io (MvPowerSeries.coeff I f) • ∏ i, x i ^ I i)
      (G := fun I => io (MvPowerSeries.coeff I g) • ∏ i, x i ^ I i) h1 h2
  have h4 := h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 h3
  unfold evalNilpotent
  rw [h4]
  refine tsum_congr fun I => ?_
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring

theorem evalNilpotent_C (x : Fin h → B) (c : ℂ_[p]) :
    evalNilpotent io x (MvPowerSeries.C c) = algebraMap K B (io c) := by
  unfold evalNilpotent
  rw [tsum_eq_single 0 fun I hI => by rw [MvPowerSeries.coeff_C, if_neg hI, map_zero, zero_smul]]
  simp [MvPowerSeries.coeff_C, Algebra.algebraMap_eq_smul_one]

theorem evalNilpotent_X (x : Fin h → B) (i : Fin h) : evalNilpotent io x (MvPowerSeries.X i) = x i := by
  unfold evalNilpotent
  rw [tsum_eq_single (Finsupp.single i 1) fun I hI => by
    rw [MvPowerSeries.coeff_X, if_neg hI, map_zero, zero_smul]]
  rw [MvPowerSeries.coeff_X, if_pos rfl, map_one, one_smul,
    Finset.prod_eq_single i (fun j _ hj => by rw [Finsupp.single_apply, if_neg (Ne.symm hj), pow_zero])
      (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

theorem evalNilpotent_norm_le {x : Fin h → B} (hx : ∀ i, ‖x i‖ ≤ 1) (f : padicComplexPowerSeries p h) (M : ℝ) (hM : 0 ≤ M)
    (hfM : ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ M) : ‖evalNilpotent io x f‖ ≤ M := by
  unfold evalNilpotent
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun I => ?_
  rw [norm_smul, hio]
  calc ‖MvPowerSeries.coeff I f‖ * ‖∏ i, x i ^ I i‖ ≤ M * 1 :=
        mul_le_mul (hfM I) (ev_prod_le_one hx I) (norm_nonneg _) hM
    _ = M := mul_one M

theorem ev_map_aux {K' : Type} [NontriviallyNormedField K'] {B' : Type} [NormedCommRing B']
    [NormedAlgebra K' B'] (j : K →+* K') (io' : ℂ_[p] →+* K') (hj : ∀ a, j (io a) = io' a)
    (φ : B →+* B') (hφs : ∀ (c : K) (b : B), φ (c • b) = j c • φ b)
    (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) : φ (evalNilpotent io x f) = evalNilpotent io' (fun i => φ (x i)) f := by
  have hs := evalNilpotent_summable io hio hx hf
  have hc : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun b => by rw [one_mul]; exact hφ b
  unfold evalNilpotent
  rw [← (hs.hasSum.map φ hc).tsum_eq]
  congr 1
  funext I
  simp only [Function.comp_apply, hφs, hj, map_prod, map_pow]

theorem evalNilpotent_map {B' : Type} [NormedCommRing B'] [NormedAlgebra K B'] [IsUltrametricDist B']
    [NormOneClass B'] [CompleteSpace B'] (φ : B →+* B') (hφs : ∀ (c : K) (b : B), φ (c • b) = c • φ b)
    (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) : φ (evalNilpotent io x f) = evalNilpotent io (fun i => φ (x i)) f := by
  exact ev_map_aux io hio (RingHom.id K) io (fun _ => rfl) φ (fun c b => hφs c b) hφ hx hf

theorem evalNilpotent_map' {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] {B' : Type} [NormedCommRing B'] [NormedAlgebra K' B'] [IsUltrametricDist B']
    [NormOneClass B'] [CompleteSpace B'] (j : K →+* K') (io' : ℂ_[p] →+* K') (hj : ∀ a, j (io a) = io' a)
    (φ : B →+* B') (hφs : ∀ (c : K) (b : B), φ (c • b) = j c • φ b)
    (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) : φ (evalNilpotent io x f) = evalNilpotent io' (fun i => φ (x i)) f := by
  exact ev_map_aux io hio j io' hj φ hφs hφ hx hf

theorem isTopNilpotentBounded_add_const {x : B} (hx : isTopNilpotentBounded x) (c : K) (hc : ‖c‖ < 1) :
    isTopNilpotentBounded (algebraMap K B c + x) := by
  obtain ⟨hx1, k, hk, hxk⟩ := hx
  have hu : ‖algebraMap K B c‖ = ‖c‖ := norm_algebraMap' B c
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [hu]; exact hc.le) hx1),
    k + 1, Nat.succ_pos k, ?_⟩
  rw [add_pow]
  have hM : max ‖c‖ ‖x ^ k‖ < 1 := max_lt hc hxk
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (norm_nonneg _)) fun m _ => ?_) hM
  have hch : ‖(((k + 1).choose m : ℕ) : B)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one B _
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hch (norm_nonneg _)).trans ?_
  rw [mul_one]
  refine (norm_mul_le _ _).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero, norm_one, one_mul, Nat.sub_zero, pow_succ]
    refine (norm_mul_le _ _).trans ?_
    calc ‖x ^ k‖ * ‖x‖ ≤ ‖x ^ k‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
      _ ≤ max ‖c‖ ‖x ^ k‖ := by rw [mul_one]; exact le_max_right _ _
  · have h1 : ‖algebraMap K B c ^ m‖ ≤ ‖c‖ := by
      refine (norm_pow_le _ _).trans ?_
      rw [hu]
      exact pow_le_of_le_one (norm_nonneg _) hc.le hm0.ne'
    have h2 : ‖x ^ (k + 1 - m)‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx1)
    calc ‖algebraMap K B c ^ m‖ * ‖x ^ (k + 1 - m)‖ ≤ ‖c‖ * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ max ‖c‖ ‖x ^ k‖ := by rw [mul_one]; exact le_max_left _ _

theorem evalNilpotent_taylor {x : Fin h → B} (hx : ∀ i, isTopNilpotentBounded (x i)) {f : padicComplexPowerSeries p h}
    (hf : convergesOnOpenPolydisc f) (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    evalNilpotent io x (taylorSeriesAtPoint z f) = evalNilpotent io (fun i => algebraMap K B (io (z i)) + x i) f := by
  obtain ⟨θ, hθ0, hθ1, C, hC, hb⟩ := ev_mono_le hx
  obtain ⟨s, hθs, hs1, hzs⟩ := ev_unif (fun i => ‖z i‖) hz θ hθ1
  have hs0 : 0 < s := lt_of_lt_of_le hθ0 hθs
  have hfs := hf s hs0 hs1
  have hcont := continuous_of_norm_map_eq io hio
  obtain ⟨F, hF⟩ : ∃ F : (Fin h →₀ ℕ) → (Fin h →₀ ℕ) → B, ∀ J I, F J I =
      io (MvPowerSeries.coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)) •
        ∏ i, x i ^ I i := ⟨_, fun _ _ => rfl⟩
  have hFle : ∀ J I, ‖F J I‖ ≤ C * (‖MvPowerSeries.coeff J f‖ * s ^ multiIndexTotalDegree J) := by
    intro J I
    rw [hF, norm_smul, hio]
    have h1 := AbsoluteGrothendieck.MultivariableSenOperator.J.norm_taylorCoeffAt_term_le hs0 hzs f I J
    have h2 : ‖∏ i, x i ^ I i‖ ≤ C * s ^ multiIndexTotalDegree I :=
      (hb I).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0.le hθs _) hC)
    exact ev_le_aux hC (norm_nonneg _) h1 h2
  have hF0 : ∀ J I, ¬ (∀ i, I i ≤ J i) → F J I = 0 := by
    intro J I hIJ
    rw [hF, AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylor_term_eq_zero_of_not_le (z := z) f hIJ, map_zero, zero_smul]
  have hsum : Summable (Function.uncurry F) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    have ht := (AbsoluteGrothendieck.MultivariableSenOperator.J.tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hfs).const_mul C
    rw [mul_zero] at ht
    have hS : {J : Fin h →₀ ℕ | ¬ (C * (‖MvPowerSeries.coeff J f‖ * s ^ multiIndexTotalDegree J) < ε)}.Finite :=
      Filter.eventually_cofinite.1 (ht.eventually (gt_mem_nhds hε))
    refine Filter.eventually_cofinite.2 ((hS.biUnion fun J _ =>
      (Set.finite_singleton J).prod (Set.finite_Iic J)).subset ?_)
    rintro ⟨J, I⟩ hJI
    simp only [Set.mem_ofPred_eq, Function.uncurry_apply_pair] at hJI
    have hIJ : ∀ i, I i ≤ J i := by
      by_contra hn
      rw [hF0 J I hn, norm_zero] at hJI
      exact hJI hε
    refine Set.mem_biUnion (x := J) ?_ ?_
    · exact fun hlt => hJI (lt_of_le_of_lt (hFle J I) hlt)
    · exact Set.mk_mem_prod (Set.mem_singleton J) (Set.mem_Iic.2 (Finsupp.le_def.2 hIJ))
  have hL : ∀ I, io (MvPowerSeries.coeff I (taylorSeriesAtPoint z f)) • ∏ i, x i ^ I i = ∑' J, F J I := by
    intro I
    have hs := AbsoluteGrothendieck.MultivariableSenOperator.J.summable_taylorCoeffAt_terms hs0 hzs hfs I
    have e1 : MvPowerSeries.coeff I (taylorSeriesAtPoint z f) = AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt z f I := rfl
    rw [e1, AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt, ← (hs.hasSum.map io hcont).tsum_eq,
      ← Summable.tsum_smul_const (hs.hasSum.map io hcont).summable]
    exact tsum_congr fun J => (hF J I).symm
  have hR : ∀ J, ∑' I, F J I =
      io (MvPowerSeries.coeff J f) • ∏ i, (algebraMap K B (io (z i)) + x i) ^ J i := by
    intro J
    have hout : ∀ v ∉ Fintype.piFinset fun i => Finset.range (J i + 1),
        F J (Finsupp.equivFunOnFinite.symm v) = 0 := by
      intro v hv
      rw [Fintype.mem_piFinset] at hv
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      refine hF0 J _ fun hle => hi ?_
      rw [Finset.mem_range]
      have := hle i
      simp only [Finsupp.coe_equivFunOnFinite_symm] at this
      omega
    have e : ∀ i, (algebraMap K B (io (z i)) + x i) ^ J i = ∑ m ∈ Finset.range (J i + 1),
        x i ^ m * algebraMap K B (io (z i)) ^ (J i - m) * ((J i).choose m : B) :=
      fun i => by rw [add_comm, add_pow]
    rw [← (Finsupp.equivFunOnFinite.symm).tsum_eq (F J), tsum_eq_sum hout, Algebra.smul_def,
      Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hF]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Algebra.smul_def, map_mul, map_prod, map_natCast,
      map_pow, Finset.prod_mul_distrib]
    ring
  unfold evalNilpotent
  rw [tsum_congr hL, hsum.tsum_comm]
  exact tsum_congr hR

theorem convergesOnOpenPolydisc_tr {f : padicComplexPowerSeries p h} (hf : convergesOnOpenPolydisc f) (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    convergesOnOpenPolydisc (taylorSeriesAtPoint z f) := by
  intro r hr0 hr1
  obtain ⟨s, hrs, hs1, hzs⟩ := ev_unif (fun i => ‖z i‖) hz r hr1
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  have h1 := AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorSeriesAt_mem_tateAlgebraEqualRadius hs0 hzs (hf s hs0 hs1)
  exact (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.tate_restricted_of_radius_le_and_polyradiusGaussNorm_le hr0 hrs h1).1

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
