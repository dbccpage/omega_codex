import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.OrbitIntegralBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.FoldingLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitColumnExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.IntegralExchange (tD int_mat norm_det_torus_mul_compact qf norm_modulusFactor_le_pow sum_geo isFiniteMeasure_maximalCompact q_one_lt)
open ArtinGaloisProofs.RightInvarianceSupport (act_mul upperLeftEmbedding_map_mul upperLeftEmbedding_map_one continuous_ul)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

def Fn (n : ℕ) {r : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (z : ℂ) (a : Q.x.G r) : ℂ :=
  Q.OrbitalIntegral₂ n r Φ a.val * W' a * Q.absDetPow a z

theorem or_inv (h : r ≤ n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    {g : Q.x.G r | ∀ a : Q.x.G r, Q.OrbitalIntegral₂ n r Φ (a * g).val = Q.OrbitalIntegral₂ n r Φ a.val} ∈ 𝓝 1 := by
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  have hc : Continuous fun g : Q.x.G r => Q.ul n g.val := (continuous_ul Q).comp Units.continuous_val
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (Q.ul n (1 : Q.x.G r).val) by
    rwa [Units.val_one, upperLeftEmbedding_map_one])) fun g hg a => ?_
  unfold QL.OrbitalIntegral₂
  simp only [Units.val_mul, upperLeftEmbedding_map_mul Q h, ← Matrix.mul_assoc, act_mul Q _ _ (Q.ul n g.val), hinv _ _ hg]

theorem whittaker_right_stabilizer_mem_nhds_one {x : LocalCorrespondence.LF} {m : ℕ} {σ : LocalCorrespondence.Irr x m} {ψ : AddChar x.K Circle} {W : x.G m → ℂ} (hW : W ∈ σ.Wh ψ) :
    {g : x.G m | ∀ a : x.G m, W (a * g) = W a} ∈ 𝓝 1 := by
  obtain ⟨Λ, v, -, rfl⟩ := hW
  refine mem_of_superset ((σ.smooth v).mem_nhds (show σ.π 1 v = v by simp)) fun g hg a => ?_
  have hg' : σ.π g v = v := hg
  simp [map_mul, hg']

theorem ev_diagonal_zpow_mul {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) (a : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) :
    LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) = f (tD D a * k.1) :=
  ArtinGaloisProofs.FlickerIntegralFold.ev_val f (tD D a * k.1)

theorem norm_absDet_torus_mul (a : Fin r → ℤ) (k : RamanujanSelberg.KO Q.x.v r) (z : ℂ) :
    ‖Q.absDetPow (tD Q.Dx a * k.1) z‖ = ((Q.x.q : ℝ) ^ (-(∑ i, a i))) ^ z.re := by
  rw [QL.absDetPow, norm_det_torus_mul_compact Q.Dx a k.2]
  exact Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos (zero_lt_one.trans (q_one_lt Q.x)) _) z

theorem lc_int {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) (a : Fin m → ℤ)
    (hf : {g : x.G m | ∀ k0 : RamanujanSelberg.KO x.v m, k0.1 * g ∈ RamanujanSelberg.KO x.v m → f (tD D a * k0.1 * g) = f (tD D a * k0.1)} ∈ 𝓝 1) :
    Integrable (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)) (D.dk m) := by
  have : CompactSpace (RamanujanSelberg.KO x.v m) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ m)
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  have := isFiniteMeasure_maximalCompact D m
  have : IsFiniteMeasureOnCompacts (D.dk m) := ⟨fun K _ => measure_lt_top _ K⟩
  simp only [ev_diagonal_zpow_mul]
  have hc : Continuous fun k : RamanujanSelberg.KO x.v m => f (tD D a * k.1) := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun k0 => ?_)
    have hm : Tendsto (fun k : RamanujanSelberg.KO x.v m => k0.1⁻¹ * k.1) (𝓝 k0) (𝓝 1) := by
      have := ((continuous_const (y := k0.1⁻¹)).mul continuous_subtype_val).tendsto k0
      simp only [Pi.mul_apply, inv_mul_cancel] at this
      exact this
    filter_upwards [hm hf] with k h1
    have h2 := h1 k0 (by rw [mul_inv_cancel_left]; exact k.2)
    rwa [mul_assoc, mul_inv_cancel_left] at h2
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fn_int (h : r ≤ n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {σ : LocalCorrespondence.Irr Q.x r} {ψ : AddChar Q.x.K Circle} {W' : Q.x.G r → ℂ} (hW : W' ∈ σ.Wh ψ) (z : ℂ) (a : Fin r → ℤ) :
    Integrable (fun k : RamanujanSelberg.KO Q.x.v r => LocalCorrespondence.ev (Fn Q n Φ W' z) (diagonal (fun i => (Q.Dx.ϖ ^ a i).val) * k.1.val))
      (Q.Dx.dk r) := by
  refine lc_int Q.Dx _ a (mem_of_superset (inter_mem (or_inv Q h hΦ) (whittaker_right_stabilizer_mem_nhds_one hW)) ?_)
  rintro g ⟨h1, h2⟩ k0 hk
  have e1 : Q.absDetPow (tD Q.Dx a * k0.1 * g) z = Q.absDetPow (tD Q.Dx a * k0.1) z := by
    rw [mul_assoc]
    simp only [QL.absDetPow, norm_det_torus_mul_compact Q.Dx a hk, norm_det_torus_mul_compact Q.Dx a k0.2]
  unfold Fn
  rw [e1, h1, h2]

theorem low_bound {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (a : Fin m → ℤ) {g : x.G m} (hg : g ∈ RamanujanSelberg.KO x.v m) {B : ℕ}
    (l : Fin m) (hB : ∀ c, HasNormLeResiduePow B ((tD D a * g).val l c)) : -(B : ℤ) ≤ a l := by
  have h1 : (1 : x.K) = ∑ c, g.val l c * (g⁻¹).val c l := by
    rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_eq]
  have h2 : HasNormLeResiduePow B (D.ϖ ^ a l).val := by
    rw [← mul_one (D.ϖ ^ a l).val, h1, Finset.mul_sum]
    refine HasNormLeResiduePow.sum _ fun c _ => ?_
    rw [← mul_assoc]
    have := (hB c).mul (show HasNormLeResiduePow 0 ((g⁻¹).val c l) by simpa [HasNormLeResiduePow] using (int_mat.1 hg).2 c l)
    simpa [tD, Matrix.diagonal_mul] using this
  unfold HasNormLeResiduePow at h2
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.GodementJacquetCases.norm_pi, show SymplecticTransfer.qv x.v = (x.q : ℝ) from rfl,
    _root_.inv_zpow', ← zpow_natCast] at h2
  have := (zpow_le_zpow_iff_right₀ (q_one_lt x)).1 h2
  omega

theorem ent_bound {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (a : Fin m → ℤ) {g : x.G m} (hg : g ∈ RamanujanSelberg.KO x.v m) :
    (∀ i j, HasNormLeResiduePow (∑ i, (a i).natAbs) ((tD D a * g).val i j)) ∧
      ∀ i j, HasNormLeResiduePow (∑ i, (a i).natAbs) ((tD D a * g)⁻¹.val i j) := by
  have hp : ∀ i, HasNormLeResiduePow (∑ i, (a i).natAbs) (D.ϖ ^ a i).val ∧ HasNormLeResiduePow (∑ i, (a i).natAbs) ((D.ϖ ^ a i)⁻¹).val := by
    intro i
    have hi : (a i).natAbs ≤ ∑ i, (a i).natAbs :=
      Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold HasNormLeResiduePow
    rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.GodementJacquetCases.norm_pi,
      show SymplecticTransfer.qv x.v = (x.q : ℝ) from rfl, ← _root_.inv_zpow, inv_inv, _root_.inv_zpow', ← zpow_natCast]
    exact ⟨zpow_le_zpow_right₀ (q_one_lt x).le (by omega), zpow_le_zpow_right₀ (q_one_lt x).le (by omega)⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := (hp i).1.mul (show HasNormLeResiduePow 0 (g.val i j) by simpa [HasNormLeResiduePow] using (int_mat.1 hg).1 i j)
    simpa [tD, Matrix.diagonal_mul] using this
  · have := (show HasNormLeResiduePow 0 ((g⁻¹).val i j) by simpa [HasNormLeResiduePow] using (int_mat.1 hg).2 i j).mul (hp j).2
    simpa [tD, _root_.mul_inv_rev, Matrix.mul_diagonal] using this

theorem gauge_low {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c B : ℕ)
    (hg : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i) (hl : -(B : ℤ) ≤ μ (Fin.last r'))
    (i : Fin (r' + 1)) : -((B + c * r' : ℕ) : ℤ) ≤ μ i := by
  have key : ∀ t : ℕ, ∀ i : Fin (r' + 1), i.val + t = r' → -((B + c * t : ℕ) : ℤ) ≤ μ i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      rw [show i = Fin.last r' from Fin.ext (by simpa using hi)]
      simpa using hl
    | succ t ih =>
      intro i hi
      have h1 := ih ⟨i.val + 1, by omega⟩ (by simp only; omega)
      have h2 := hg i ⟨i.val + 1, by omega⟩ rfl
      push_cast at h1 ⊢
      rw [mul_add, mul_one]
      omega
  have := key (r' - i.val) i (by omega)
  have h2 : c * (r' - i.val) ≤ c * r' := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

theorem conv {r' : ℕ} (h : 2 * (r' + 1) < n) (A : ℕ) :
    ∃ K : ℕ, ∀ {W' : Q.x.G (r' + 1) → ℂ}, GaugeA Q.Dx W' ((Q.x.q : ℝ) ^ A) →
      ∀ {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}, Q.Test ω Φ →
      ∀ z : ℂ, (K : ℕ) < z.re → Summable fun a : Fin (r' + 1) → ℤ =>
        (∏ i, (Q.x.q : ℂ) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * a i)) *
          ∫ k, LocalCorrespondence.ev (Fn Q n Φ W' z) (diagonal (fun i => (Q.Dx.ϖ ^ a i).val) * k.1.val) ∂Q.Dx.dk (r' + 1) := by
  obtain ⟨κ, hκ⟩ := or_bound Q h
  refine ⟨κ + (A + (r' + 1)), fun {W'} hA {ω Φ} hΦ => ?_⟩
  obtain ⟨c, CW, hW1⟩ := hA
  obtain ⟨-, C, hC, hOr⟩ := hκ hΦ
  obtain ⟨B, hB⟩ := last_row Q h (Fin.last r') rfl hΦ
  intro z hz
  have := isFiniteMeasure_maximalCompact Q.Dx (r' + 1)
  have hq := q_one_lt Q.x
  have hq0 : (0 : ℝ) < Q.x.q := zero_lt_one.trans hq
  set M := B + c * r'
  set b : ℝ := ((Q.x.q : ℝ) ^ (κ + (A + (r' + 1)))) * ((Q.x.q : ℝ) ^ z.re)⁻¹ with hb
  have hb1 : b < 1 := by
    rw [hb, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hq0 _), one_mul, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq hz
  have hz0 : 0 ≤ z.re := le_trans (Nat.cast_nonneg _) hz.le
  have hCW : 0 ≤ CW := by
    have := (norm_nonneg _).trans ((hW1 0 1).2)
    simpa using this
  refine Summable.of_norm_bounded (g := fun a => (C * CW * ((Q.x.q : ℝ) ^ (2 * M * (r' + 1))) ^ z.re *
      (Q.Dx.dk (r' + 1)).real Set.univ) * b ^ ∑ i, (a i).natAbs)
    ((sum_geo (r' + 1) (by positivity) hb1).mul_left _) fun a => ?_
  set S := ∑ i, (a i).natAbs
  have hpt : ∀ kk : RamanujanSelberg.KO Q.x.v (r' + 1), ‖LocalCorrespondence.ev (Fn Q n Φ W' z) (diagonal (fun i => (Q.Dx.ϖ ^ a i).val) * kk.1.val)‖ ≤
      C * CW * ((Q.x.q : ℝ) ^ (2 * M * (r' + 1))) ^ z.re * (((Q.x.q : ℝ) ^ (κ + A)) * ((Q.x.q : ℝ) ^ z.re)⁻¹) ^ S := by
    intro kk
    rw [ev_diagonal_zpow_mul]
    by_cases h0 : Fn Q n Φ W' z (tD Q.Dx a * kk.1) = 0
    · rw [h0, norm_zero]; positivity
    unfold Fn at h0 ⊢
    obtain ⟨⟨hO, hW0⟩, -⟩ : (_ ≠ (0 : ℂ) ∧ _ ≠ (0 : ℂ)) ∧ _ ≠ (0 : ℂ) := by
      simpa [mul_eq_zero, not_or] using h0
    obtain ⟨hg, hWb⟩ := hW1 a kk
    rw [ev_diagonal_zpow_mul] at hg hWb
    have hlow := gauge_low a c B (hg hW0) (low_bound Q.Dx a kk.2 _ (hB _ hO))
    obtain ⟨he, he'⟩ := ent_bound Q.Dx a kk.2
    have hsum : -(∑ i, a i) ≤ ((2 * M * (r' + 1) : ℕ) : ℤ) - (S : ℤ) := by
      have e : ∀ i, ((a i).natAbs : ℤ) - a i ≤ 2 * (M : ℤ) := fun i => by
        have := hlow i; omega
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => e i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hS : (S : ℤ) = ∑ i, ((a i).natAbs : ℤ) := Nat.cast_sum _ _
      rw [← hS] at h1
      push_cast at h1 ⊢
      linarith
    have hdet : ((Q.x.q : ℝ) ^ (-(∑ i, a i))) ^ z.re ≤
        ((Q.x.q : ℝ) ^ (2 * M * (r' + 1))) ^ z.re * (((Q.x.q : ℝ) ^ z.re)⁻¹) ^ S := by
      refine (Real.rpow_le_rpow (zpow_pos hq0 _).le (zpow_le_zpow_right₀ hq.le hsum) hz0).trans_eq ?_
      rw [zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul hq0.le, ← Real.rpow_natCast_mul hq0.le, mul_comm ((S : ℕ) : ℝ) z.re,
        Real.rpow_mul_natCast hq0.le, inv_pow, div_eq_mul_inv]
    rw [norm_mul, norm_mul, norm_absDet_torus_mul]
    calc _ ≤ (C * ((Q.x.q : ℝ) ^ S) ^ κ) * (CW * ((Q.x.q : ℝ) ^ A) ^ S) *
          (((Q.x.q : ℝ) ^ (2 * M * (r' + 1))) ^ z.re * (((Q.x.q : ℝ) ^ z.re)⁻¹) ^ S) := by
            gcongr
            exact hOr _ S he he'
      _ = _ := by ring
  rw [norm_mul]
  calc _ ≤ ((Q.x.q : ℝ) ^ (r' + 1)) ^ S * ((C * CW * ((Q.x.q : ℝ) ^ (2 * M * (r' + 1))) ^ z.re *
        (((Q.x.q : ℝ) ^ (κ + A)) * ((Q.x.q : ℝ) ^ z.re)⁻¹) ^ S) * (Q.Dx.dk (r' + 1)).real Set.univ) :=
        mul_le_mul (norm_modulusFactor_le_pow (x := Q.x) a) (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt))
          (norm_nonneg _) (by positivity)
    _ = _ := by simp only [hb, mul_pow, pow_add]; ring

theorem or_sum (h : 2 * r < n) {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    {ω : Q.x.Kˣ →* ℂˣ} (hf : ∀ i ∈ s, Q.Test ω (f i)) (a : Q.x.G r) :
    Q.OrbitalIntegral₂ n r (fun t => ∑ i ∈ s, c i * f i t) a.val = ∑ i ∈ s, c i * Q.OrbitalIntegral₂ n r (f i) a.val := by
  unfold QL.OrbitalIntegral₂
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i hi => (((or_bound Q h).choose_spec (hf i hi)).1 a).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem int_sum {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℂ) (g : ι → x.G m → ℂ)
    (a : Fin m → ℤ) (hg : ∀ i ∈ s, Integrable (fun k : RamanujanSelberg.KO x.v m =>
      LocalCorrespondence.ev (g i) (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)) (D.dk m)) :
    ∫ k, LocalCorrespondence.ev (fun t => ∑ i ∈ s, c i * g i t) (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m =
      ∑ i ∈ s, c i * ∫ k, LocalCorrespondence.ev (g i) (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m := by
  simp only [ev_diagonal_zpow_mul] at hg ⊢
  rw [integral_finsetSum _ fun i hi => (hg i hi).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem iwasawaIntegral_finset_sum {m r' : ℕ} (h : 2 * (r' + 1) < m) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Matrix (Fin m) (Fin m) Q.x.K → ℂ) {ω : Q.x.Kˣ →* ℂˣ} (hf : ∀ i ∈ s, Q.Test ω (f i))
    {σ : LocalCorrespondence.Irr Q.x (r' + 1)} {ψ : AddChar Q.x.K Circle} {W' : Q.x.G (r' + 1) → ℂ} (hW : W' ∈ σ.Wh ψ) (z : ℂ)
    (hs : ∀ i ∈ s, Summable fun a : Fin (r' + 1) → ℤ =>
        (∏ j, (Q.x.q : ℂ) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * j.val) * a j)) *
          ∫ k, LocalCorrespondence.ev (Fn Q m (f i) W' z) (diagonal (fun j => (Q.Dx.ϖ ^ a j).val) * k.1.val) ∂Q.Dx.dk (r' + 1)) :
    LocalCorrespondence.iwasawaIntegral₂ Q.Dx (Fn Q m (fun t => ∑ i ∈ s, c i * f i t) W' z) =
      ∑ i ∈ s, c i * LocalCorrespondence.iwasawaIntegral₂ Q.Dx (Fn Q m (f i) W' z) := by
  have e : Fn Q m (fun t => ∑ i ∈ s, c i * f i t) W' z = fun a => ∑ i ∈ s, c i * Fn Q m (f i) W' z a := by
    funext a
    simp only [Fn, or_sum Q h s c f hf, Finset.sum_mul, mul_assoc]
  rw [e]
  unfold LocalCorrespondence.iwasawaIntegral₂
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i hi => (hs i hi).mul_left (c i)]
  refine tsum_congr fun a => ?_
  refine (congrArg _ (int_sum Q.Dx s c (fun i => Fn Q m (f i) W' z) a
    fun i hi => fn_int Q (by omega) (hf i hi) hW z a)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end ArtinGaloisProofs.OrbitColumnExchange
