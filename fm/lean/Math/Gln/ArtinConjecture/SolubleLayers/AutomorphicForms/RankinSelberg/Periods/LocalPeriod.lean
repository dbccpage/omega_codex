import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

namespace LocalPeriod₂
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
variable {v : Pl K} {f : GLv (Fin n) v → ℂ}

def coef (f : GLv (Fin n) v → ℂ) (μ : Fin n → ℤ) : ℂ :=
  ((δnh v μ ^ 2)⁻¹ : ℝ) * ∫ k : IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) ∂normalizedHaar _ Set.univ

def Dec (e : ℕ) (f : GLv (Fin n) v → ℂ) : Prop := ∃ ε > 0, ∃ C ≥ 0, ∃ M : ℤ, ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n),
  (f (tμ n v μ * k) ≠ 0 → ∀ i, M ≤ μ i) ∧ ‖f (tμ n v μ * k)‖ ≤ C * δnh v μ ^ e * Real.exp (ε * -∑ i, (μ i : ℝ))

theorem δ_pos (v : Pl K) (μ : Fin n → ℤ) : 0 < δnh v μ := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _

theorem det_pow (μ : Fin n → ℤ) (r : ℝ) : ‖(tμ n v μ).val.det‖ ^ r = Real.exp (r * Real.log (qv v) * -∑ i, (μ i : ℝ)) := by
  rw [norm_det_tμ, Real.rpow_def_of_pos (zpow_pos (residueCard_pos₃ v) _), Real.log_zpow]; push_cast; ring_nf

theorem Dec.summable (h : Dec 2 f) : ∃ ε < 0, ∀ σ ≥ ε, Summable fun μ => ‖coef f μ‖ * Real.exp (σ * -∑ i, (μ i : ℝ)) := by
  obtain ⟨ε, e0, C, C0, M, h⟩ := h
  refine ⟨-ε / 2, by linarith, fun σ le => ?_⟩
  let g (m : ℤ) : ℝ := if M ≤ m then Real.exp ((ε + σ) * -m) else 0
  have g0 m : 0 ≤ g m := by positivity
  have sg : Summable g := by
    refine (Function.Injective.summable_iff (g := fun k : ℕ => M + k) (fun _ _ => by simp) fun m h => if_neg fun l => h ⟨(m - M).toNat, by simp [l]⟩).1 ?_
    refine (((Real.summable_exp_nat_mul_iff (a := -(ε + σ))).2 (by linarith)).mul_left (Real.exp ((ε + σ) * -M))).congr fun k => ?_
    simp [← Real.exp_add]; ring
  have sp (n : ℕ) : Summable fun μ : Fin n → ℤ => ∏ i, g (μ i) := by
    induction n with
    | zero => exact .of_finite
    | succ n ih =>
      rw [← (Fin.consEquiv fun _ => ℤ).summable_iff]
      exact (sg.mul_of_nonneg ih g0 fun _ => Finset.prod_nonneg fun _ _ => g0 _).congr fun _ => by simp [Fin.prod_univ_succ]
  refine ((sp n).mul_left C).of_nonneg_of_le (fun _ => by positivity) fun μ => ?_
  by_cases q : ∀ i, M ≤ μ i
  · have d := δ_pos v μ
    simp only [g, q, if_true, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_neg_distrib]
    rw [add_mul, Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [coef, norm_mul, Complex.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun k : IntegralGLSubgroup v (Fin n) => (h μ k k.2).2)).trans_eq (by rw [probReal_univ]; ring)
  · simp only [coef, fun k : IntegralGLSubgroup v (Fin n) => not_not.1 (_root_.mt (h μ k k.2).1 q), integral_zero, mul_zero, norm_zero, zero_mul]
    exact mul_nonneg C0 (Finset.prod_nonneg fun _ _ => g0 _)

theorem zetaIntegral_eq_tsum (f : GLv (Fin n) v → ℂ) : QuotientZetaIntegral 1 f = fun s => ∑' μ, coef f μ * E2.nd (s - 1) (tμ n v μ) := funext fun s => tsum_congr fun μ => by
  have (k : IntegralGLSubgroup v (Fin n)) : E2.nd (s - 1) (tμ n v μ * k.1) = E2.nd (s - 1) (tμ n v μ) := by
    rw [E2.nd, Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 k.2).2, mul_one, E2.nd]
  simp only [this, integral_mul_const, coef, mul_assoc]

theorem Dec.hasSum (h : Dec 2 f) : HasSum (coef f) (QuotientZetaIntegral 1 f 1) := by
  obtain ⟨ε, e0, h⟩ := h.summable
  simpa [zetaIntegral_eq_tsum, E2.nd] using (Summable.of_norm (f := coef f) (by simpa using h 0 e0.le)).hasSum

theorem Dec.analytic (h : Dec 2 f) : AnalyticOnNhd ℂ (QuotientZetaIntegral 1 f) {s | 1 ≤ s.re} := fun s hs => by
  obtain ⟨ε, e0, h⟩ := h.summable
  let σ (s : ℂ) := (s - 1).re * Real.log (qv v)
  have lt : ε < σ s := e0.trans_le (mul_nonneg (sub_nonneg.2 hs) (Real.log_nonneg (one_lt_residueCard₇ v).le))
  have o : IsOpen (σ ⁻¹' .Ioo ε (σ s + 1)) := isOpen_Ioo.preimage (by fun_prop)
  have pos μ : 0 < ‖(tμ n v μ).val.det‖ := by rw [norm_det_tμ]; exact zpow_pos (residueCard_pos₃ v) _
  rw [zetaIntegral_eq_tsum]
  refine DifferentiableOn.analyticOnNhd (Complex.differentiableOn_tsum_of_summable_norm ((h ε le_rfl).add (h (σ s + 1) (by linarith))) (fun μ => ?_) o
    fun μ z hz => ?_) o s ⟨lt, lt_add_one _⟩
  · exact ((differentiableOn_id.sub_const _).const_cpow (.inl (Complex.ofReal_ne_zero.2 (pos μ).ne'))).const_mul _
  rw [norm_mul, ← mul_add, E2.nd, Complex.norm_cpow_eq_rpow_re_of_pos (pos μ), det_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 0 (-∑ i, (μ i : ℝ)) with l | l
  · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz.2.le l))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz.1.le l)) (Real.exp_nonneg _)

theorem integ (c : Continuous f) (μ) : Integrable (fun k : IntegralGLSubgroup v (Fin n) => f (tμ n v μ * k)) (normalizedHaar _ Set.univ) :=
  (c.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)

variable (n v) in
def null : Submodule ℂ (GLv (Fin n) v → ℂ) where
  carrier := {f | Continuous f ∧ HasSum (coef f) 0}
  zero_mem' := ⟨continuous_zero, hasSum_zero.congr_fun fun _ => by simp [coef]⟩
  add_mem' a b := ⟨a.1.add b.1, add_zero (0 : ℂ) ▸ (a.2.add b.2).congr_fun fun μ => by simp only [coef, Pi.add_apply, integral_add (integ a.1 μ) (integ b.1 μ), mul_add]⟩
  smul_mem' c f a := ⟨a.1.const_smul c, mul_zero c ▸ (a.2.mul_left c).congr_fun fun μ => by
    simp only [coef, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring⟩

theorem not_null (h : ∀ g, 0 ≤ (f g).re) (one : f 1 = 1) : f ∉ null n v := fun ⟨c, s⟩ => by
  have e μ : (coef f μ).re = (δnh v μ ^ 2)⁻¹ * ∫ k : IntegralGLSubgroup v (Fin n), (f (tμ n v μ * k)).re ∂normalizedHaar _ Set.univ := by
    rw [coef, Complex.re_ofReal_mul]; exact congrArg _ (integral_re (integ c μ)).symm
  refine (le_hasSum (Complex.hasSum_re s) 0 fun μ _ => ?_).not_gt ?_ <;> rw [e]
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => h _)
  exact mul_pos (inv_pos.2 (pow_pos (δ_pos v _) _)) (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop)
    (.of_compactSpace _) (fun _ => h _) (by simp [one]))

theorem exists_whittakerFunctional₂ {ρ : AutomorphicComparison.Rp (GLv (Fin n) v)} (g : ρ.Good) {a W} (h : W ∈ Wh ρ (ψd a v)) (ne : W ≠ 0) : ∃ Λ y, WhittakerFunctionalData ρ.π (ψd a v) Λ ∧ W = Wf ρ.π Λ y := by
  obtain ⟨Λ, w, y, rfl⟩ := h
  exact ⟨Λ, y, ⟨(LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (continuous_const.mul continuous_id),
    (AddChar.mulShift_unit_eq_one_iff _ (a.isUnit.map _)).not.2 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v), g.1, g.2, w, by rintro rfl; exact ne rfl⟩, rfl⟩

theorem dec_one {ρ : AutomorphicComparison.Rp (GLv (Fin (n + 1)) v)} (g : ρ.Good) {a W} (h : W ∈ Wh ρ (ψd a v)) (s : Sharp W) : Dec 1 fun g => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) := by
  obtain rfl | ne := eq_or_ne W 0
  · exact ⟨1, one_pos, 0, le_rfl, 0, by simp⟩
  obtain ⟨Λ, y, S, rfl⟩ := exists_whittakerFunctional₂ g h ne
  obtain ⟨c, _, _, -, a⟩ := S.gauge y
  obtain ⟨ε, C, e0, s⟩ := s
  refine ⟨_, mul_pos e0 (Real.log_pos (one_lt_residueCard₇ v)), |C|, abs_nonneg _, -(c * n : ℕ), fun μ k hk => ⟨fun z i => ?_, (s μ k hk).trans ?_⟩⟩
  · have := LocalHarmonicAnalysis.MirabolicRankinSelberg.chain ((a (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext _ μ) _ (emb_K n.le_succ hk)).1 (by rw [← emb_t n.le_succ, ← map_mul]; exact z))
      (n - i) (i.castLE n.le_succ) ⟨n, n.lt_succ_self⟩ (by simp)
    have l : c * (n - i) ≤ c * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
    exact le_trans (by omega) this
  · have := δ_pos v μ
    rw [det_pow, pow_one]; gcongr; exact le_abs_self C

def res (f : ∀ w : placesOver₃ L v, GLv (Fin n) w.1 → ℂ) (g : GLv (Fin n) v) : ℂ := ∏ w, f w (GeneralLinearGroup.map (CMBaseChange.lcm w) g)

theorem zeta_eq (W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ) : zeta (rs W v) = QuotientZetaIntegral 1 (res fun (w : placesOver₃ L v) g => W w.1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g)) :=
  congrArg (QuotientZetaIntegral 1) (funext fun g => Finset.prod_congr rfl fun w _ => congrArg (W w.1) (Units.ext (Matrix.ext fun i j => by
    change CMBaseChange.lcm w (upperLeftEmbedMatrix _ g.val i j) = upperLeftEmbedMatrix _ (g.val.map (CMBaseChange.lcm w)) i j
    simp [upperLeftEmbedMatrix, LeadingInclusionMatrix, Matrix.mul_apply, apply_ite (CMBaseChange.lcm w), Matrix.one_apply])))

theorem dec_res (hv : Spl L v ∨ Ine L v) {f : ∀ w : placesOver₃ L v, GLv (Fin n) w.1 → ℂ} (h : ∀ w, Dec 1 (f w)) : Dec 2 (res f) := by
  obtain ⟨e, two, he⟩ : ∃ e, e * (placesOver₃ L v).card = 2 ∧ ∀ w : placesOver₃ L v, qv w.1 = qv v ^ e ∧ ∀ x, ‖CMBaseChange.lcm w x‖ = ‖x‖ ^ e :=
    hv.elim (fun h => ⟨1, by rw [h.1], by simpa only [pow_one] using h.2⟩) fun h => ⟨2, by rw [h.1], h.2⟩
  obtain ⟨w₀⟩ : Nonempty (placesOver₃ L v) := (AsaiIntegralAuxiliary.ex_over (L := L) v).elim fun w h => ⟨⟨w, h⟩⟩
  choose ε e0 C C0 M h using h
  refine ⟨∑ w, ε w, Finset.sum_pos (fun w _ => e0 w) ⟨w₀, Finset.mem_univ _⟩, ∏ w, C w, Finset.prod_nonneg fun w _ => C0 w, M w₀, fun μ k hk => ?_⟩
  have (w : placesOver₃ L v) : ∃ κ ∈ IntegralGLSubgroup w.1 (Fin n), GeneralLinearGroup.map (CMBaseChange.lcm w) (tμ n v μ * k) = tμ n w.1 μ * κ := by
    obtain ⟨κ, m, q⟩ := CMBaseChange.map_t (CMBaseChange.lcm w) (by rw [(he w).2, (he w).1, norm_unif, inv_pow]) μ
    exact ⟨_, mul_mem m (CMBaseChange.map_K (CMBaseChange.lcm w) (fun x h => ((he w).2 x).trans_le (pow_le_one₀ (norm_nonneg _) h)) hk), by rw [map_mul, q, mul_assoc]⟩
  choose κ m q using this
  have d (w : placesOver₃ L v) : δnh w.1 μ = δnh v μ ^ e := by simp only [δnh, (he w).1, ← Finset.prod_pow, Real.rpow_pow_comm (residueCard_pos₃ v).le]
  simp only [res, q, norm_prod]
  refine ⟨fun z => (h w₀ μ _ (m w₀)).1 (Finset.prod_ne_zero_iff.1 z w₀ (Finset.mem_univ _)),
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => (h w μ _ (m w)).2).trans_eq ?_⟩
  simp only [Finset.prod_mul_distrib, pow_one, d, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.sum_mul, Real.exp_sum]
  rw [← pow_mul, two]

theorem cont_map (w : placesOver₃ L v) : Continuous (GeneralLinearGroup.map (CMBaseChange.lcm w) : GLv (Fin n) v → _) :=
  .units_map _ (continuous_id.matrix_map (AsaiIntegralAuxiliary.lcm_ex w).1)

theorem desc (w : placesOver₃ L v) {U} (hU : U ∈ 𝓝 (1 : GLv (Fin n) v)) : ∃ m, ∀ (p : GLv (Fin n) v) u κ, UniT u → κ ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m →
    GeneralLinearGroup.map (CMBaseChange.lcm w) p = u * κ → ∃ c, UniT c ∧ c * p ∈ U := by
  obtain ⟨r, hr, rc⟩ := AsaiIntegralAuxiliary.ex_ret (AsaiIntegralAuxiliary.lcm_ex w)
  obtain ⟨m0, h0⟩ := exists_principalCongruenceSubgroupGL hU
  let T (κ : GLv (Fin n) w.1) := κ.val.map r
  have c : Continuous T := Units.continuous_val.matrix_map rc
  have T1 : T 1 = 1 := Matrix.ext hr.id
  have : T ⁻¹' {g | Cong v (m0 + 1) g} ∈ 𝓝 1 := c.continuousAt.preimage_mem_nhds ((cong_clopen _).isOpen.mem_nhds (by rw [T1]; exact Cong.one _))
  refine (exists_principalCongruenceSubgroupGL this).imp fun m hm p u κ hu hκ e => ?_
  obtain ⟨c, b, d⟩ := AsaiIntegralAuxiliary.desc_mat hr p hu.inv
  rw [e, inv_mul_cancel_left] at d
  refine ⟨c, b, h0 _ (principalCongruenceSubgroupGL_anti m0.le_succ ((mem_principalCongruenceSubgroupGL_pos m0.succ_pos).2 ?_))⟩
  rw [show (c * p).val = T κ from Matrix.ext d]; exact hm κ hκ

theorem exists_test (E : Emb K L) {ρ : ∀ w : Pl L, AutomorphicComparison.Rp (GLv (Fin (n + 1)) w)} {Λ : ∀ w, (ρ w).Y →ₗ[ℂ] ℂ} (S : ∀ w, WhittakerFunctionalData (ρ w).π (ψd E.δ w) (Λ w)) :
    ∃ y : ∀ w : placesOver₃ L v, (ρ w.1).Y, res (fun (w : placesOver₃ L v) g => Wf (ρ w.1).π (Λ w.1) (y w) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g)) ∉ null n v := by
  obtain ⟨w₀⟩ : Nonempty (placesOver₃ L v) := (AsaiIntegralAuxiliary.ex_over (L := L) v).elim fun w h => ⟨⟨w, h⟩⟩
  choose r hr using fun w : placesOver₃ L v => AsaiIntegralAuxiliary.psi_small (n := n) _ (S w.1).c (S w.1).c1
  obtain ⟨m, hm⟩ := desc w₀ (U := {g | ∀ w : placesOver₃ L v, GeneralLinearGroup.map (CMBaseChange.lcm w) g ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) (r w)})
    (eventually_all.2 fun w => (cont_map w).tendsto' 1 1 (map_one _) ((principalCongruenceSubgroupGL_open _).mem_nhds (one_mem _)))
  choose y one nk using fun w : placesOver₃ L v => AsaiIntegralAuxiliary.stage (exists_conductor _ (S w.1).c (S w.1).c1).choose_spec (S w.1).s (S w.1).w (S w.1).one.choose_spec
    (m + r w).succ_pos n n.lt_succ_self
  refine ⟨y, not_null (fun g => ?_) (Finset.prod_eq_one fun w _ => by simpa only [Wf, map_one, Module.End.one_apply] using one w)⟩
  set F := res fun (w : placesOver₃ L v) g => Wf (ρ w.1).π (Λ w.1) (y w) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) with hF
  by_cases z : F g = 0
  · rw [z]; rfl
  obtain ⟨u, κ, hu, hκ, e, -⟩ := (nk w₀ (GeneralLinearGroup.map (CMBaseChange.lcm w₀) g)).resolve_left (Finset.prod_ne_zero_iff.1 z w₀ (Finset.mem_univ _))
  obtain ⟨c, hc, sm⟩ := hm g u κ hu (principalCongruenceSubgroupGL_anti (by omega) hκ) e
  have inv : F (c * g) = F g := by
    simp only [hF, res, map_mul, fun w : placesOver₃ L v => (S w.1).uni (emb_uni n.le_succ (hc.map (CMBaseChange.lcm w))), Finset.prod_mul_distrib, emb_sup]
    refine (congrArg (· * _) (.trans ?_ (congrArg Circle.coeHom (E.prodAdditiveCharacterTrivial v (supA c.val))))).trans (one_mul _)
    rw [map_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [← SymplecticTransfer.superdiagonalSum_map₂]; rfl
  rw [← inv] at z ⊢
  suffices F (c * g) = 1 by simp [this]
  refine Finset.prod_eq_one fun w mw => ?_
  obtain ⟨u, κ, -, hκ, e, val⟩ := (nk w (GeneralLinearGroup.map (CMBaseChange.lcm w) (c * g))).resolve_left (Finset.prod_ne_zero_iff.1 z w mw)
  rw [hr w u ((mul_mem_cancel_right (principalCongruenceSubgroupGL_anti (by omega) hκ)).1 (e ▸ sm w))] at val
  exact val

theorem exists_comb {H Y : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ H Y} (h : SymplecticTransfer.Irred π) {x : Y} (ne : x ≠ 0) (y : Y) :
    ∃ c : H →₀ ℂ, ∑ g ∈ c.support, c g • π g x = y := by
  let V := Submodule.span ℂ (Set.range fun g => π g x)
  have st g : V ≤ V.comap (π g) := Submodule.span_le.2 (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨g * k, by simp⟩)
  exact Finsupp.mem_span_range_iff_exists_finsupp.1 (((h.2 V fun g _ m => st g m).resolve_left fun e => ne (e.le (Submodule.subset_span ⟨1, by simp⟩))).ge trivial)

end LocalPeriod₂

variable (E : Emb K L) {v : Pl K} (hv : Spl L v ∨ Ine L v) {ρ : ∀ w : Pl L, AutomorphicComparison.Rp (GLv (Fin (n + 1)) w)} (hρ : ∀ w, (ρ w).Good)
  (hs : ∀ w, ∀ W ∈ Wh (ρ w) (ψd E.δ w), Sharp W) {W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ} (hW : ∀ w, W w ∈ Wh (ρ w) (ψd E.δ w))
include hv hρ hs hW

theorem analytic_zeta : AnalyticOnNhd ℂ (zeta (rs W v)) {s | 1 ≤ s.re} := by
  rw [LocalPeriod₂.zeta_eq]; exact (LocalPeriod₂.dec_res hv fun w => LocalPeriod₂.dec_one (hρ _) (hW _) (hs _ _ (hW _))).analytic

theorem exists_zeta_ne (h0 : ∀ w, W w ≠ 0) : ∃ x : ∀ w : Pl L, GLv (Fin (n + 1)) w, zeta (rs (fun w g => W w (g * x w)) v) 1 ≠ 0 := by
  choose Λ y S e using fun w => LocalPeriod₂.exists_whittakerFunctional₂ (hρ w) (hW w) (h0 w)
  obtain ⟨t, ht⟩ := LocalPeriod₂.exists_test (v := v) E S
  choose c hc using fun w : placesOver₃ L v => LocalPeriod₂.exists_comb (hρ w.1).2 (x := y w.1) (fun z => h0 w.1 (funext fun g => by simp [e, z, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf])) (t w)
  by_contra! z
  have nul (x : ∀ w : placesOver₃ L v, GLv (Fin (n + 1)) w.1) : LocalPeriod₂.res (fun (w : placesOver₃ L v) g => W w.1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g * x w)) ∈ LocalPeriod₂.null n v := by
    obtain ⟨x, rfl⟩ : ∃ x' : ∀ w : Pl L, GLv (Fin (n + 1)) w, (fun w : placesOver₃ L v => x' w.1) = x :=
      ⟨fun w => if h : w ∈ placesOver₃ L v then x ⟨w, h⟩ else 1, funext fun w => dif_pos w.2⟩
    refine ⟨continuous_finset_prod _ fun w _ => ?_, ?_⟩
    · simp only [e]; exact ((S _).cont _).comp (((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont _).comp (LocalPeriod₂.cont_map w)).mul continuous_const)
    · rw [← z x, LocalPeriod₂.zeta_eq]
      exact (LocalPeriod₂.dec_res hv fun w => LocalPeriod₂.dec_one (hρ _) (rightTranslate_mem_whittakerModel (hW _) (x w.1)) (hs _ _ (rightTranslate_mem_whittakerModel (hW _) _))).hasSum
  refine ht (Set.mem_of_eq_of_mem (funext fun g => ?_) (sum_mem (t := Fintype.piFinset fun w => (c w).support) fun x _ => Submodule.smul_mem _ (∏ w, c w (x w)) (nul x)))
  simp only [LocalPeriod₂.res, e, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, ← hc, map_sum, map_smul, smul_eq_mul, Finset.prod_univ_sum, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply, map_mul,
    Module.End.mul_apply]

end ArtinSoluble.X.A12.Per
