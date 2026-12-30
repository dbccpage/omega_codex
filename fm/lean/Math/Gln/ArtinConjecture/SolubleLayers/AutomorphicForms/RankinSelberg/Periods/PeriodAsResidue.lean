import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Flicker
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.LocalPeriod
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Whittaker
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Smoothing
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AutomorphicRepresentationsGL.Loc (cp)
open _root_.CMBaseChange.AsaiHolomorphy
variable (E : Emb K L) {μ₁ : Measure (G1 K (Fin (n + 1)))} [μ₁.IsHaarMeasure] {D₁ : Set (G1 K (Fin (n + 1)))}

def std (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (w : Pl L) (g : GLv (Fin n) w) : ℂ := W w ((cp w (E.D n).2)⁻¹ * g * cp w (E.D n).2)

theorem W1_std (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) : W1 E (std E W) = rs (K := K) W := by
  funext v g
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [std, Emb.κv]; congr 1; group

theorem std_mem {W : ∀ w : Pl L, GLv (Fin n) w → ℂ} {w ρ} (h : W w ∈ Wh ρ (ψd E.δ w)) : std E W w ∈ Wh ρ (psi w) := by
  obtain ⟨Λ, hΛ, y, e⟩ := h
  have hd := E.D_eq (n := n) w
  unfold std
  generalize cp w (E.D n).2 = d at hd
  refine ⟨Λ ∘ₗ ρ.π d⁻¹, fun u hu x => ?_, ρ.π d y, by simp [e]⟩
  have key (u : GLv (Fin n) w) : SymplecticTransfer.supA (d * u * d⁻¹).val = algebraMap L _ E.δ * SymplecticTransfer.supA u.val := by
    simp only [SymplecticTransfer.superdiagonalSum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hd, SymplecticTransfer.diagonalGL_conj_val, mul_right_comm, ← Units.val_mul, show n - 1 - i.val = n - 1 - j.val + 1 by omega, pow_succ', map_mul,
        mul_inv_cancel_right]; rfl
    · simp
  have := hΛ (d⁻¹ * u * d) (by
    have := hu.conj_diagonalGL fun i : Fin n => (Units.map (algebraMap L (Fv L w)).toMonoidHom (E.δ ^ (n - 1 - i.val)))⁻¹
    rw [hd]; exact this) (ρ.π d⁻¹ x)
  rw [ψd, AddChar.mulShift_apply, ← key, show d * (d⁻¹ * u * d) * d⁻¹ = u by group, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel_right, map_mul] at this
  exact this

def Unram (w : Pl L) : Prop := SymplecticTransfer.Unram w (ψd E.δ w)

theorem ae_unit : ∀ᶠ w : Pl L in cofinite, SymplecticTransfer.Unram w (psi w) ∧ ‖algebraMap L (Fv L w) E.δ‖ = 1 := by
  filter_upwards [ev_int (algebraMap L (FiniteAdeles₄ L) E.δ), ev_int (algebraMap L (FiniteAdeles₄ L) (E.δ⁻¹ : Lˣ)), LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram] with w a b c
  rw [ev_alg] at a b
  rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at b
  exact ⟨c, le_antisymm a ((inv_le_one₀ (by simp)).1 b)⟩

theorem ae_unram : ∀ᶠ w in cofinite, Unram E w := (ae_unit E).mono fun w ⟨⟨a, x, b, c⟩, d⟩ =>
  ⟨fun y h => a (_ * y) (by rwa [norm_mul, d, one_mul]), x / algebraMap L _ E.δ, by rwa [norm_div, d, div_one],
    by rwa [ψd, AddChar.mulShift_apply, mul_div_cancel₀ _ (E.δ.isUnit.map _).ne_zero]⟩

theorem unramified_integral_eq_asai {v : Pl K} (hv : Spl L v ∨ Ine L v) {W : ∀ w : Pl L, GLv (Fin n) w → ℂ} {α : Pl L → Fin n → ℂ} {ψ : ∀ w : Pl L, AddChar (Fv L w) Circle}
    (cs : ∀ w ∈ placesOver₃ L v, SymplecticTransfer.IsCasselmanShalika (ψ w) (α w) (W w)) (un : ∀ w ∈ placesOver₃ L v, ∀ i, ‖α w i‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    PsiE (rs W v) (fun _ => 1) (SymplecticTransfer.integralVectorIndicator _ v) s = asai α s v := by
  have hg : GdU L v := hv.elim Spl.gd Ine.gd
  have ne (w m i) : α w i ≠ 0 := norm_ne_zero_iff.1 ((un w m i).trans_ne one_ne_zero)
  let f (g : GLv (Fin n) v) : ℂ := rs W v g * SymplecticTransfer.integralVectorIndicator n v (SymplecticTransfer.eA n _ ᵥ* g.val)
  have fix {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (g) : rs W v (g * k) = rs W v g := Finset.prod_congr rfl fun w _ => by
    rw [map_mul, cs_K (cs _ w.2) (CMBaseChange.map_K _ (hg w).1 hk)]
  have ft (μ) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
      f (SymplecticTransfer.tμ n v μ * k) = (∏ w ∈ placesOver₃ L v, (SymplecticTransfer.δnh w μ : ℂ) * LocalHarmonicAnalysis.Sph.dominantSchur μ (α w)) * if 0 ≤ SymplecticTransfer.lastZ μ then 1 else 0 := by
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ (one_t μ hk)
    rw [fix hk, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨c, hc, e⟩ := CMBaseChange.map_t (CMBaseChange.lcm w) (hg w).2 μ
    rw [e, cs_t (cs _ w.2) _ hc]
  rw [show PsiE (rs W v) (fun _ => 1) (SymplecticTransfer.integralVectorIndicator _ v) s = AutomorphicRepresentationsGL.intN fun g => f g * SymplecticTransfer.E2.nd (s - 0) g by simp only [PsiE, mul_one, sub_zero]; rfl, asai]
  rcases hv with h | h
  · obtain ⟨x, y, xy⟩ := Finset.card_eq_two.1 h.1
    have e : ∃ p : Pl L × Pl L, p.1 ≠ p.2 ∧ placesOver₃ L v = {p.1, p.2} := ⟨(x, y), xy⟩
    rw [asaiEulerPolynomial, dif_pos e]
    obtain ⟨ab, O⟩ := e.choose_spec
    generalize e.choose = p at ab O
    have a : p.1 ∈ placesOver₃ L v := by simp [O]
    have b : p.2 ∈ placesOver₃ L v := by simp [O]
    have sm : SymplecticTransfer.FSmooth f := SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨_, SymplecticTransfer.integralGLSubgroup_open, fun k hk => funext fun g => show f (g * k) = f g from congrArg₂ (· * ·) (fix hk g) (by
      rw [Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.integralVectorIndicator, SymplecticTransfer.integralVectorIndicator, LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk])⟩
    have fm : IsUnramifiedIntegrand (v := v) 0 (α p.1) (α p.2) f := by
      refine ⟨sm.isLocallyConstant.continuous, fun μ k hk => ?_⟩
      rw [ft μ hk, O, Finset.prod_pair ab, modulusNegHalf_eq_of_qv_eq (h.2 ⟨_, a⟩).1, modulusNegHalf_eq_of_qv_eq (h.2 ⟨_, b⟩).1]
      simp only [neg_zero, SymplecticTransfer.E2.normDetPow_zero, Tm, LocalHarmonicAnalysis.Sph.dominantSchur, show LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ = μ from funext fun a => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]]
      by_cases p : Antitone μ <;> by_cases q : 0 ≤ SymplecticTransfer.lastZ μ <;> simp [p, q]
      ring
    rw [eval_eulerPolynomial_tensor, ← fm.zt le_rfl (ne _ a) (ne _ b) fun i j => by rw [norm_mul, un _ a, un _ b, one_mul]; exact Real.one_lt_rpow (SymplecticTransfer.one_lt_residueCard₇ v) hs]
    rfl
  · obtain ⟨w, O⟩ := Finset.card_eq_one.1 h.1
    have a : w ∈ placesOver₃ L v := by simp [O]
    have S := (CMBaseChange.lit n (α w) (LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v s) 1 (fun i => ⟨ne _ a i, (un _ a i).le⟩) (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero s) le_rfl (by
      rw [norm_residueCard_cpow_neg₂, one_pow, one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (neg_lt_zero.2 hs))).1
    refine (gen_int (c := fun μ => if Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ then SymplecticTransfer.schur μ (α w) * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v s ^ ∑ i, μ i else 0) (fun μ k hk => ?_)
      (fun μ e => if_neg e) (S.congr_fun fun μ => if_pos μ.2)).trans (by rw [O, asaiEulerPolynomial_singleton, eval_inertAsaiPolynomial]; rfl)
    rw [ft μ hk, O, Finset.prod_singleton, sub_zero, SymplecticTransfer.E2.normDetPow_mul, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ hk, mul_one, normDetPow_torus, modulusNegHalf_eq_sq_of_qv_eq_sq (h.2 ⟨_, a⟩).1]
    by_cases p : Antitone μ <;> by_cases q : 0 ≤ SymplecticTransfer.lastZ μ <;> simp [p, q, LocalHarmonicAnalysis.Sph.dominantSchur]
    ring

structure Data (S : Finset (Pl K)) (π : Cusp L (Fin (n + 1))) (r : ℂ) (W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ) : Prop where
  uni : π.Unitary
  sharp : ∀ w, ∀ W ∈ Wh (π.loc w) (ψd E.δ w), Sharp W
  asai : ∃ (α : Pl L → Fin (n + 1) → ℂ) (Λ : ℂ → ℂ), (∀ w : Pl L, w.under (𝓞 K) ∉ S → Unram E w ∧ HeckeM (π.loc w) (α w) ∧ ∀ j, ‖α w j‖ = 1) ∧
    AnalyticOnNhd ℂ Λ {s | 1 ≤ s.re} ∧ Λ 1 = r ∧ ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v // v ∉ S} => asai α s v.1) (Λ s / (s - 1))
  mem : ∀ w, W w ∈ Wh (π.loc w) (ψd E.δ w)
  sph : ∀ w : Pl L, w.under (𝓞 K) ∉ S → W w 1 = 1 ∧ ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∀ g, W w (g * κ) = W w g

variable {E} {S : Finset (Pl K)} {π : Cusp L (Fin (n + 1))} {r : ℂ} {W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ}

theorem Data.good (h : Data E S π r W) (w) : (π.loc w).Good := ((RankinSelbergTheory.Main.facEx L (n + 1) π true n.succ_pos h.uni).1 w).1

theorem Data.hasRes (h : Data E S π r W) (hv : ∀ v : Pl K, Spl L v ∨ Ine L v) : HasRes S (rs W) (r * ∏ v ∈ S, zeta (rs W v) 1) := by
  obtain ⟨α, Λ, hα, an, Λ1, hp⟩ := h.asai
  have cs (w : Pl L) (hw : w.under (𝓞 K) ∉ S) : SymplecticTransfer.IsCasselmanShalika (ψd E.δ w) (α w) (W w) := by
    obtain ⟨l, y, ws, e⟩ := LocalPeriod₂.exists_whittakerFunctional₂ (h.good w) (h.mem w) fun z => by simpa [z] using (h.sph w hw).1
    obtain ⟨un, hk, -⟩ := hα w hw
    have e' (g) : l ((π.loc w).π g y) = W w g := (congrFun e g).symm
    obtain ⟨y₀, -, c⟩ := sph_vec ws hk un
    have fix : ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), (π.loc w).π κ y = y := fun κ hκ => sub_eq_zero.1 <| eq_zero_of_whittakerFunctional_eq_zero ws fun g => by
      rw [map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, e', e', sub_eq_zero, (h.sph w hw).2 κ hκ]
    have one : l y = 1 := by simpa [(h.sph w hw).1] using e' 1
    convert c using 1
    funext g
    rw [← e', hecke_cs ws.s hk un ws.w fix c, one, one_mul]
  have ae : AeS (std E W) := by
    filter_upwards [ae_unit E, (S.biUnion (placesOver₃ L)).eventually_cofinite_notMem] with w ⟨_, δ⟩ hw
    obtain ⟨a, b⟩ := h.sph w fun z => hw (Finset.mem_biUnion.2 ⟨_, z, mem_placesOver_iff_under_eq.2 rfl⟩)
    refine ⟨by simpa [std] using a, fun κ hκ g => Eq.trans ?_ (b _ (mul_mem (mul_mem (inv_mem (E.D_K δ)) hκ) (E.D_K δ)) _)⟩
    rw [std]; congr 1; group
  refine ⟨fun Φ hΦ => ?_, fun v => ?_, fun s => Λ s * ∏ v ∈ S, zeta (rs W v) s,
    an.mul (Finset.analyticOnNhd_fun_prod _ fun v _ => analytic_zeta E (hv v) h.good h.sharp h.mem), by simp only [Λ1], ev_lR.2 ⟨2, fun s hs => ?_⟩⟩
  · rw [← W1_std E]
    exact le_of E CMBaseChange.cmp n.succ_pos h.uni ⟨fun w => std_mem E (h.mem w), ae⟩ hΦ
  · have sm (w : placesOver₃ L v) : ∀ᶠ κ in 𝓝 1, ∀ g, std E W w (g * E.κv w κ) = std E W w g := by
      obtain ⟨l, -, y, e⟩ := std_mem E (h.mem w)
      have o : IsOpen {g | (π.loc w.1).π g y = y} := (h.good w).1 y
      filter_upwards [(o.preimage (κv_cont E w)).mem_nhds (show (π.loc w.1).π (E.κv w 1) y = y by simp [Emb.κv])] with κ hκ g
      simp only [e, map_mul, Module.End.mul_apply, show (π.loc w.1).π (E.κv w κ) y = y from hκ]
    filter_upwards [eventually_all.2 sm] with κ hκ g
    simp only [← W1_std E, W1, Emb.κv_mul, hκ]
  · have h2 : HasProd (fun v : {v // v ∉ S} => factor S (rs W) s v.1) (Λ s / (s - 1)) := (hp s hs).congr_fun fun v => by
      have o (w) (hw : w ∈ placesOver₃ L v.1) : w.under (𝓞 K) ∉ S := mem_placesOver_iff_under_eq.1 hw ▸ v.2
      exact (if_neg v.2).trans (unramified_integral_eq_asai (hv v) (fun w m => cs w (o w m)) (fun w m => (hα w (o w m)).2.2) (by linarith))
    have := (S.hasProd (factor S (rs W) s)).mul_compl h2
    rwa [Finset.prod_congr rfl fun v hv => show factor S (rs W) s v = _ from if_pos hv, ← mul_div_assoc, mul_comm] at this

theorem exists_finiteAdelic_with_components (T : Finset (Pl L)) (x : ∀ w : Pl L, GLv (Fin n) w) : ∃ a : GF L n, ∀ w, cp w a = if w ∈ T then x w else 1 := by
  induction T using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert v T hv ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨(AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (x v)).2 * a, fun w => ?_⟩
    rw [map_mul, ha]
    by_cases e : w = v
    · subst e; rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd]; simp [hv]
    · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]; simp [e]

theorem Data.exists_ne (h : Data E S π r W) (hv : ∀ v : Pl K, Spl L v ∨ Ine L v) (h0 : ∀ w, W w ≠ 0) : ∃ a : GF L (n + 1),
    Data E S π r (fun w g => W w (g * cp w a)) ∧ ∏ v ∈ S, zeta (rs (fun w g => W w (g * cp w a)) v) 1 ≠ 0 := by
  choose x hx using fun v => exists_zeta_ne E (hv v) h.good h.sharp h.mem h0
  obtain ⟨a, ha⟩ := exists_finiteAdelic_with_components (S.biUnion (placesOver₃ L)) fun w => x (w.under (𝓞 K)) w
  simp only [Finset.mem_biUnion, mem_placesOver_iff_under_eq, exists_eq_right'] at ha
  refine ⟨a, ⟨h.uni, h.sharp, h.asai, fun w => ?_, fun w hw => by simpa only [ha, if_neg hw, mul_one] using h.sph w hw⟩,
    Finset.prod_ne_zero_iff.2 fun v hv => ?_⟩
  · obtain ⟨l, hl, y, e⟩ := h.mem w
    exact ⟨l, hl, (π.loc w).π (cp w a) y, by simp [e]⟩
  · rw [show rs (fun w g => W w (g * cp w a)) v = rs (fun w g => W w (g * x v w)) v from
      funext fun g => Finset.prod_congr rfl fun w _ => by simp only [ha, mem_placesOver_iff_under_eq.1 w.2, if_pos hv]]
    exact hx v

variable (E) in
theorem exists_ratio (d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D₁ μ₁) (hv : ∀ v : Pl K, Spl L v ∨ Ine L v) (S : Finset (Pl K))
    (f : ArchimedeanGL₃ L (n + 1) → ℂ) : ∃ c : ℂ, ∀ φ π r W, Pure E.δ φ f W → (∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) → Data E S π r W → r ≠ 0 →
      ∫ x in D₁, φ (E.ι x.1) ∂μ₁ = c * (r * ∏ v ∈ S, zeta (rs W v) 1) := by
  obtain ⟨T, hom, hT⟩ := exists_smoothing L n
  obtain ⟨c1, -, -, -, -, -, c7, -⟩ := CMBaseChange.cmp K L E (n + 1)
  have ι1 (g : G K (n + 1)) : (E.ι g).1 = (E.ι ((g.1, 1) : G K (n + 1))).1 := by
    simpa only [Emb.κI, Emb.κ, Prod.fst_mul, mul_left_inj, mul_right_inj] using (c7 g).1
  have ι2 (g : G K (n + 1)) (v : Pl K) (w : placesOver₃ L v) : cp w.1 (E.ι g).2 = GeneralLinearGroup.map (CMBaseChange.lcm w) (cp v g.2) := by
    simpa only [Emb.κv, Emb.κ, Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, mul_left_inj, mul_right_inj] using (c7 g).2 v w
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K (n + 1) μ₁ D₁ ‹_› d₁).1⟩
  have seq {φ W} (h : Pure E.δ φ f W) (cen : ∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) (a : GF L (n + 1)) : ∃ ψ : ℕ → G L (n + 1) → ℂ,
      (∀ m, RankinSelbergTheory.IsSmoothBoundedCuspidal (ψ m)) ∧ (∀ m (t : ℝ) x, ψ m (scA (aI t) * x) = ψ m x) ∧
      (∀ m g, PartialWhittakerCoefficient (χa E.δ) 1 (ψ m) (E.ι g) = pW (fun x => T m f (E.ι ((x, 1) : G K (n + 1))).1) (rs fun w g => W w (g * cp w a)) g) ∧
      Tendsto (fun m => ∫ x in D₁, ψ m (E.ι x.1) ∂μ₁) atTop (𝓝 (∫ x in D₁, φ (E.ι x.1 * (1, a)) ∂μ₁)) := by
    obtain ⟨sc, wk, inv, ⟨C, bd⟩, lim⟩ := hT φ h.cb h.lev
    refine ⟨fun m => SymplecticTransfer.rt (1, a) (RankinSelbergTheory.lift (T m) φ), fun m => L2.smoothCuspidal_rightTranslate (sc m) _, fun m t x => by simp only [SymplecticTransfer.rt, mul_assoc, inv _ (cen t)],
      fun m g => ?_, tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun m => ((L2.smoothCuspidal_rightTranslate (sc m) _).cont.comp (c1.comp continuous_subtype_val)).aestronglyMeasurable) (integrable_const C)
        (fun m => .of_forall fun x => bd m _) (.of_forall fun x => lim _)⟩
    have e (y) : PartialWhittakerCoefficient (χa E.δ) 1 (RankinSelbergTheory.lift (T m) φ) y = pW (T m f) W y := by
      rw [wk m _ (CMBaseChange.conj L E.δ).1, h.wk]
      simp only [RankinSelbergTheory.lift, pW, mul_comm _ (finprod _)]
      exact congrFun (hom m _ f) _
    refine Eq.trans (by simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]) ((e (E.ι g * (1, a))).trans ?_)
    rw [pW, fib (K := K) (LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS h.ae _), Prod.fst_mul, mul_one, ι1]
    simp only [Prod.snd_mul, map_mul, ι2]; rfl
  by_cases ex : ∃ φ π r W, Pure E.δ φ f W ∧ (∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) ∧ Data E S π r W ∧ r ≠ 0
  swap; · exact ⟨0, fun φ π r W a b c d => (ex ⟨φ, π, r, W, a, b, c, d⟩).elim⟩
  obtain ⟨φ', π', r', W', p', cen', d', r0⟩ := ex
  obtain ⟨a, d', ne⟩ := d'.exists_ne hv p'.ne
  obtain ⟨ψ', s', c', w', t'⟩ := seq p' cen' a
  refine ⟨(∫ x in D₁, φ' (E.ι x.1 * (1, a)) ∂μ₁) / (r' * ∏ v ∈ S, zeta (rs (fun w g => W' w (g * cp w a)) v) 1), fun φ π r W p cen d _ => ?_⟩
  obtain ⟨ψ, s, c, w, t⟩ := seq p cen 1
  simp only [map_one, Prod.mk_one_one, mul_one] at w t
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero r0 ne)]
  exact tendsto_nhds_unique ((t.mul_const _).congr fun m => cross E d₁ (s m) (s' m) (c m) (c' m) (d.hasRes hv) (d'.hasRes hv) (w m) (w' m))
    (t'.mul_const _)

end ArtinSoluble.X.A12.Per
