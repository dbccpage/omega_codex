import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.IwasawaSumConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

local instance : BorelSpace Q.x.K := ⟨rfl⟩
local instance : BorelSpace Q.y.K := ⟨rfl⟩
attribute [local instance high] localMatrixMeasurableSpace
local instance : BorelSpace (RamanujanSelberg.KO Q.x.v r) := ⟨rfl⟩

def TwistedSeriesTerm (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (μ : Fin r → ℤ)
    (z : Fin r → Q.x.K) : ℂ :=
  wt Q μ * ∫ kk, ∫ p, G3 Q hr Φ W' s μ (kk, (z, p)) ∂((mu Q.Dy (TA n r)).prod ((mu Q.Dx (UpperTriangularTailIndex n r)).prod
    (mu Q.Dx (Fin r × Fin (n - r - 1))))) ∂Q.Dx.dk r

theorem PsiO_trS_mul_eq_tsum_Tz (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ)
    (z : Fin r → Q.x.K) :
    Q.OrbitalZetaIntegral n r (Q.trS (Q.nUp n r r z) Φ) W' s * (Q.Dx.ψ (-(z ⟨r - 1, by omega⟩)) : ℂ) =
      ∑' μ, TwistedSeriesTerm Q hr Φ W' s μ z := by
  rw [QL.OrbitalZetaIntegral, LocalCorrespondence.iwasawaIntegral₂, ← tsum_mul_right]
  refine tsum_congr fun μ => ?_
  rw [TwistedSeriesTerm, wt, mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun kk => ?_)
  refine (congrArg (fun c : ℂ => c * _) (ev_pt Q.Dx _ μ kk)).trans ?_
  simp only [G3, OrbitSideWhittakerWeight]
  rw [integral_const_mul]
  simp only [OrbitIntegrand, ← mul_assoc _ (conj _) _]
  rw [integral_mul_const]
  simp only [QL.OrbitalIntegral₂, QL.trS]
  ring

def SliceSeriesTerm (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (μ : Fin r → ℤ) : ℂ :=
  wt Q μ * ∫ kk, UnipotentIntegral Q n r Φ W' s (pt Q.Dx μ kk).val ∂Q.Dx.dk r

theorem slice_eq (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (t : ℤ) :
    Q.slice n r Φ t W' s = ∑' μ : Fin r → ℤ, if -∑ i, μ i = t then SliceSeriesTerm Q n r Φ W' s μ else 0 := by
  rw [QL.slice, LocalCorrespondence.iwasawaIntegral₂]
  refine tsum_congr fun μ => ?_
  have e : ∀ (kk : RamanujanSelberg.KO Q.x.v r) (b : Tri r → Q.x.K),
      LocalCorrespondence.ev (fun a' : Q.x.G r => if ‖a'.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a' * W' a' * Q.absDetPow a' s else 0)
        (Q.uK b * (pt Q.Dx μ kk).val) =
      if -∑ i, μ i = t then LocalCorrespondence.ev (fH Q n r Φ W' s) (Q.uK b * (pt Q.Dx μ kk).val) else 0 := by
    intro kk b
    have hd : (Q.uK b * (pt Q.Dx μ kk).val).det ≠ 0 := by
      rw [Matrix.det_mul, det_uK_eq_one, one_mul]; exact Matrix.GeneralLinearGroup.det_ne_zero _
    have hdn : ‖(Q.uK b * (pt Q.Dx μ kk).val).det‖ = (Q.x.q : ℝ) ^ (-∑ i, μ i) := by
      rw [Matrix.det_mul, det_uK_eq_one, one_mul, pt_det, q_eq]
    have hinj : ((Q.x.q : ℝ) ^ (-∑ i, μ i) = (Q.x.q : ℝ) ^ t) ↔ (-∑ i, μ i = t) := by
      rw [q_eq]
      exact (zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ _) (qv1 (x := Q.x)).ne').eq_iff
    rw [LocalCorrespondence.ev, dif_pos hd, LocalCorrespondence.ev, dif_pos hd]
    show (if ‖(Q.uK b * (pt Q.Dx μ kk).val).det‖ = _ then _ else _) = _
    simp only [hdn, hinj]
    rfl
  split_ifs with ht
  · rw [SliceSeriesTerm, wt]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun kk => ?_)
    refine (ev_pt Q.Dx _ μ kk).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    exact (e kk b).trans (if_pos ht)
  · rw [mul_eq_zero]
    refine Or.inr ?_
    rw [integral_eq_zero_of_ae]
    refine Eventually.of_forall fun kk => ?_
    refine (ev_pt Q.Dx _ μ kk).trans ?_
    exact integral_eq_zero_of_ae (Eventually.of_forall fun b => (e kk b).trans (if_neg ht))

theorem slices {f : (Fin r → ℤ) → ℂ} {S : ℂ} (hf : HasSum f S) :
    HasSum (fun t : ℤ => ∑' μ : Fin r → ℤ, if -∑ i, μ i = t then f μ else 0) S := by
  set g : (Fin r → ℤ) → ℤ := fun μ => -∑ i, μ i with hg
  have h1 := (Equiv.sigmaFiberEquiv g).hasSum_iff.2 hf
  refine h1.sigma fun t => ?_
  have h2 : Summable (fun c : {μ // g μ = t} => f c.1) := hf.summable.subtype _
  convert h2.hasSum using 1
  · rfl
  · rw [show (fun μ : Fin r → ℤ => if -∑ i, μ i = t then f μ else 0) = Set.indicator {μ | g μ = t} f from
      funext fun μ => by simp [Set.indicator_apply, hg]]
    exact (tsum_subtype {μ | g μ = t} f).symm

theorem Hm_smul_unit_shift (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (l : Q.x.Kˣ) (v : ℤ)
    (hv : ‖(l : Q.x.K)‖ = (SymplecticTransfer.qv Q.x.v : ℝ) ^ (-v)) (μ : Fin r → ℤ) :
    SliceSeriesTerm Q n r Φ W' s (fun i => μ i + v) =
      wt Q μ * ∫ kk, UnipotentIntegral Q n r Φ W' s ((l : Q.x.K) • (pt Q.Dx μ kk).val) ∂Q.Dx.dk r := by
  have hw : wt Q (fun i => μ i + v) = wt Q μ := by
    simp only [wt, mul_add]
    have hq : (Q.x.q : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (Q.x.q : ℝ) := by rw [q_eq]; exact SymplecticTransfer.residueCard_pos₃ _
      exact_mod_cast this.ne'
    simp only [zpow_add₀ hq, Finset.prod_mul_distrib]
    have hz : ∀ (t : Finset (Fin r)) (f : Fin r → ℤ),
        ∏ i ∈ t, (Q.x.q : ℂ) ^ f i = (Q.x.q : ℂ) ^ ∑ i ∈ t, f i := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq, ih]
    have h0 : ∑ i : Fin r, (((r : ℤ) - 1 - 2 * i.val) * v) = 0 := by
      rw [← Finset.sum_mul]
      have : ∑ i : Fin r, ((r : ℤ) - 1 - 2 * i.val) = 0 := by
        rw [← Equiv.sum_comp (Fin.revPerm) fun i : Fin r => ((r : ℤ) - 1 - 2 * i.val)]
        have e : ∀ i : Fin r, ((r : ℤ) - 1 - 2 * (Fin.revPerm i).val) = -((r : ℤ) - 1 - 2 * i.val) := fun i => by
          simp only [Fin.revPerm_apply, Fin.val_rev]; have := i.isLt; omega
        have hh : ∑ i : Fin r, ((r : ℤ) - 1 - 2 * (Fin.revPerm i).val) =
            -∑ i : Fin r, ((r : ℤ) - 1 - 2 * i.val) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => e i
        have h2 := Equiv.sum_comp (Fin.revPerm) fun i : Fin r => ((r : ℤ) - 1 - 2 * i.val)
        omega
      rw [this, zero_mul]
    rw [hz _ (fun i : Fin r => ((r : ℤ) - 1 - 2 * i.val) * v), h0, zpow_zero, mul_one]
  set ε : Q.x.Kˣ := (Q.Dx.ϖ ^ v)⁻¹ * l with hε
  have hεn : ‖(ε : Q.x.K)‖ = 1 := by
    rw [hε, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ϖ_norm, hv, inv_mul_cancel₀]
    exact zpow_ne_zero _ (SymplecticTransfer.residueCard_pos₃ _).ne'
  have hg : (RamanujanSelberg.blockScalarDiagonal r ε : Q.x.G r) ∈ RamanujanSelberg.KO Q.x.v r := by
    rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · show ‖diagonal _ i j‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hεn]
    · show ‖diagonal _ i j‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hεn, Units.val_inv_eq_inv_val]
  rw [SliceSeriesTerm, hw]
  congr 1
  have hd := integral_dk_mul_left Q.Dx (RamanujanSelberg.blockScalarDiagonal r ε : Q.x.G r) hg fun g : Q.x.G r =>
    UnipotentIntegral Q n r Φ W' s (diagonal (fun i => (Q.Dx.ϖ ^ (μ i + v)).val) * g.val)
  refine Eq.trans hd.symm (integral_congr_ae (Eventually.of_forall fun kk => ?_))
  show UnipotentIntegral Q n r Φ W' s _ = UnipotentIntegral Q n r Φ W' s _
  congr 1
  rw [Units.val_mul, pt_val, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 1
  show diagonal _ * diagonal _ = _
  rw [diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  simp only [Fin.is_lt, if_true, Pi.smul_apply, smul_eq_mul, _root_.zpow_add, Units.val_mul, hε]
  rw [mul_assoc, ← mul_assoc ((Q.Dx.ϖ ^ v).val), Units.mul_inv, one_mul, mul_comm]

theorem integrable_orbitIntegrand (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (μ : Fin r → ℤ) (kk : RamanujanSelberg.KO Q.x.v r) :
    Integrable (OrbitIntegrand Q hr Φ (pt Q.Dx μ kk).val) (mR Q n r) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨c0, C0, hC0, hlow⟩ := low Q h hM hr hΦ
  obtain ⟨C1, hC1, hbox⟩ := (supp_box Q h hM hr hΦ).2 C0 hC0
  set T : ℝ := max 1 ‖(pt Q.Dx μ kk).val.det‖⁻¹
  refine (continuous_orbitIntegrand Q h hM hr hΦ (fun _ => pt Q.Dx μ kk) continuous_const (fun p => p) continuous_id).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 (C1 * T ^ (M + 2))) fun p hp => ?_)
  by_contra hne
  exact hp (by simpa using hbox _ p (hlow μ kk p hne).2 hne T (le_max_left _ _) (le_max_right _ _))

section series
variable {α ι : Type} [MeasurableSpace α] [Countable ι] {m : Measure α} {T : ι → α → ℂ}

theorem lint_lt (hT : ∀ i, Integrable (T i) m) (hs : Summable fun i => ∫ z, ‖T i z‖ ∂m) :
    ∫⁻ z, ∑' i, ‖T i z‖ₑ ∂m < ⊤ := by
  rw [lintegral_tsum fun i => (hT i).1.enorm]
  simp only [← fun i => ofReal_integral_norm_eq_lintegral_enorm (hT i)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

theorem ae_summable (hT : ∀ i, Integrable (T i) m) (hs : Summable fun i => ∫ z, ‖T i z‖ ∂m) :
    ∀ᵐ z ∂m, Summable fun i => T i z := by
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i => (hT i).1.enorm) (lint_lt hT hs).ne] with z hz
  exact Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.1 hz.ne)

theorem aestronglyMeasurable_tsum_of_summable_integral_norm (hT : ∀ i, Integrable (T i) m) (hs : Summable fun i => ∫ z, ‖T i z‖ ∂m) :
    AEStronglyMeasurable (fun z => ∑' i, T i z) m :=
  aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (fun u => Finset.aestronglyMeasurable_fun_sum u fun i _ => (hT i).1)
    (by filter_upwards [ae_summable hT hs] with z hz; exact hz.hasSum)

theorem hfi (hT : ∀ i, Integrable (T i) m) (hs : Summable fun i => ∫ z, ‖T i z‖ ∂m) :
    HasFiniteIntegral (fun z => ∑' i, T i z) m :=
  (lintegral_mono fun z => enorm_tsum_le_tsum_enorm).trans_lt (lint_lt hT hs)

end series

theorem main (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {σ' : LocalCorrespondence.Irr Q.x r} {ωP : Q.x.Kˣ →* ℂˣ}
    (hcc : σ'.IsCentralCharacter ωP) {W' : Q.x.G r → ℂ} (hW : W' ∈ σ'.Wh Q.Dx.ψ⁻¹)
    (hg : GaugeA Q.Dx W' ((Q.x.q : ℝ) ^ (2 * r))) {E : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ k : ℤ, (mR Q n r).real (Metric.closedBall 0 ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k)) ≤ V * ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k) ^ E)
    (s : ℂ) (hs : ((r + 2 * r + (M + 2) * E + n + 1 : ℕ) : ℝ) ≤ s.re)
    (l : Q.x.Kˣ) (hl : (l : Q.x.K) = -(2 * Q.δv)) :
    let f : (Fin r → Q.x.K) → ℂ := fun z =>
      Q.OrbitalZetaIntegral n r (Q.trS (Q.nUp n r r z) Φ) W' s * (Q.Dx.ψ (-(z ⟨r - 1, by omega⟩)) : ℂ)
    Integrable f (mu Q.Dx (Fin r)) ∧
      HasSum (fun t : ℤ => Q.slice n r Φ t W' s) (IwasawaComparisonConstant Q n r ωP s l * ∫ z, f z ∂mu Q.Dx (Fin r)) := by
  intro f
  have := Q.Dx.haarK r
  have := koC Q r
  have := secondCountableTopology_KO Q r
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨hI, B, hB, hb⟩ := bound Q h hM hr hΦ (continuous_of_mem_Wh hW) hg hV hvol s hs
  set ν := (mu Q.Dy (TA n r)).prod ((mu Q.Dx (UpperTriangularTailIndex n r)).prod (mu Q.Dx (Fin r × Fin (n - r - 1)))) with hν
  set mz := mu Q.Dx (Fin r) with hmz
  have step : ∀ μ, Integrable (fun z => TwistedSeriesTerm Q hr Φ W' s μ z) mz ∧ (∫ z, ‖TwistedSeriesTerm Q hr Φ W' s μ z‖ ∂mz) ≤ B μ ∧
      (∫ z, TwistedSeriesTerm Q hr Φ W' s μ z ∂mz) = wt Q μ * ∫ w, G3 Q hr Φ W' s μ w ∂(Q.Dx.dk r).prod (mR Q n r) := by
    intro μ
    have hassoc : Integrable (fun q : (RamanujanSelberg.KO Q.x.v r × (Fin r → Q.x.K)) × _ =>
        G3 Q hr Φ W' s μ (q.1.1, (q.1.2, q.2))) (((Q.Dx.dk r).prod mz).prod ν) :=
      (measurePreserving_prodAssoc (Q.Dx.dk r) mz ν).integrable_comp_of_integrable (hI μ)
    have h1 : Integrable (fun u : RamanujanSelberg.KO Q.x.v r × (Fin r → Q.x.K) =>
        ∫ p, G3 Q hr Φ W' s μ (u.1, (u.2, p)) ∂ν) ((Q.Dx.dk r).prod mz) := hassoc.integral_prod_left
    have h2 := h1.swap.integral_prod_left
    have h1n : Integrable (fun u : RamanujanSelberg.KO Q.x.v r × (Fin r → Q.x.K) =>
        ∫ p, ‖G3 Q hr Φ W' s μ (u.1, (u.2, p))‖ ∂ν) ((Q.Dx.dk r).prod mz) := hassoc.norm.integral_prod_left
    refine ⟨h2.const_mul _, ?_, ?_⟩
    · refine le_trans ?_ (hb μ)
      calc ∫ z, ‖TwistedSeriesTerm Q hr Φ W' s μ z‖ ∂mz
          ≤ ∫ z, ‖wt Q μ‖ * (∫ kk, ∫ p, ‖G3 Q hr Φ W' s μ (kk, (z, p))‖ ∂ν ∂Q.Dx.dk r) ∂mz := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
              (h1n.swap.integral_prod_left.const_mul _) ?_
            filter_upwards [h1n.swap.prod_right_ae] with z hz
            rw [TwistedSeriesTerm, norm_mul]
            refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
            exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hz
              (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
        _ = ‖wt Q μ‖ * ∫ w, ‖G3 Q hr Φ W' s μ w‖ ∂(Q.Dx.dk r).prod (mR Q n r) := by
            rw [integral_const_mul, ← integral_integral_swap h1n, integral_integral h1n,
              ← integral_prod _ hassoc.norm]
            congr 1
            exact (measurePreserving_prodAssoc (Q.Dx.dk r) mz ν).integral_comp'
              (fun w => ‖G3 Q hr Φ W' s μ w‖)
    · simp only [TwistedSeriesTerm]
      rw [integral_const_mul, ← integral_integral_swap h1, integral_integral h1, ← integral_prod _ hassoc]
      congr 1
      exact (measurePreserving_prodAssoc (Q.Dx.dk r) mz ν).integral_comp' (fun w => G3 Q hr Φ W' s μ w)
  have hsum : Summable fun μ => ∫ z, ‖TwistedSeriesTerm Q hr Φ W' s μ z‖ ∂mz :=
    hB.of_nonneg_of_le (fun μ => integral_nonneg fun _ => norm_nonneg _) fun μ => (step μ).2.1
  have hf : f = fun z => ∑' μ, TwistedSeriesTerm Q hr Φ W' s μ z := funext fun z => PsiO_trS_mul_eq_tsum_Tz Q hr Φ W' s z
  have htot := hasSum_integral_of_summable_integral_norm (fun μ => (step μ).1) hsum
  refine ⟨?_, ?_⟩
  · rw [hf]
    refine ⟨?_, ?_⟩
    · exact aestronglyMeasurable_tsum_of_summable_integral_norm (fun μ => (step μ).1) hsum
    · exact hfi (fun μ => (step μ).1) hsum
  obtain ⟨v, hv⟩ : ∃ v : ℤ, ‖(l : Q.x.K)‖ = (SymplecticTransfer.qv Q.x.v : ℝ) ^ (-v) := by
    obtain ⟨a, ha⟩ := SymplecticTransfer.exists_norm_zpow (v := Q.x.v) l.ne_zero
    exact ⟨-a, by rw [neg_neg]; exact ha⟩
  have hH : ∀ μ : Fin r → ℤ, SliceSeriesTerm Q n r Φ W' s (fun i => μ i + v) =
      IwasawaComparisonConstant Q n r ωP s l * ∫ z, TwistedSeriesTerm Q hr Φ W' s μ z ∂mz := by
    intro μ
    rw [Hm_smul_unit_shift Q Φ W' s l v hv, (step μ).2.2, mul_left_comm (IwasawaComparisonConstant Q n r ωP s l), integral_prod _ (hI μ),
      ← integral_const_mul (IwasawaComparisonConstant Q n r ωP s l)]
    congr 1
    refine integral_congr_ae ?_
    have hp : ∀ kk, Integrable (OrbitIntegrand Q hr Φ (pt Q.Dx μ kk).val) (mR Q n r) := fun kk => integrable_orbitIntegrand Q h hM hr hΦ μ kk
    refine Eventually.of_forall fun kk => ?_
    show UnipotentIntegral Q n r Φ W' s _ = _ * _
    rw [key Q h hM hr hcc hW s l hl _ (hp kk)]
    simp only [G3, integral_const_mul]
  have hHs : HasSum (SliceSeriesTerm Q n r Φ W' s) (IwasawaComparisonConstant Q n r ωP s l * ∫ z, f z ∂mz) := by
    rw [hf, ← (Equiv.piCongrRight fun _ : Fin r => Equiv.addRight v).hasSum_iff]
    exact (funext hH : (SliceSeriesTerm Q n r Φ W' s) ∘ (Equiv.piCongrRight fun _ : Fin r => Equiv.addRight v) = _) ▸
      htot.mul_left _
  have := slices hHs
  convert this using 1
  exact funext fun t => slice_eq Q Φ W' s t

end ArtinGaloisProofs.InertUnfolding₂
