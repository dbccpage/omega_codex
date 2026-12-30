import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.GammaIntegrals
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiHolomorphy
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
theorem hp_compl {ι : Type} {Z : ι → ℂ} {a : ℂ} (S : Finset ι) (h : HasProd Z a) :
    (∀ v ∈ S, Z v ≠ 0) → HasProd (fun v : {v // v ∉ S} => Z v.1) (a * ∏ v ∈ S, (Z v)⁻¹) := fun h0 => by
  have k : HasProd (fun v => if v ∈ S then (Z v)⁻¹ else 1) (∏ v ∈ S, (Z v)⁻¹) := by
    rw [← Finset.prod_congr rfl fun v hv => (if_pos hv : (if v ∈ S then (Z v)⁻¹ else 1) = _)]
    exact hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S})).2 ?_
  convert h.mul k using 2 with v
  by_cases e : v ∈ S <;> simp [e, h0, Set.mulIndicator]
theorem glue {ι : Type} {Z : ℂ → ι → ℂ} {x₀ : ℝ} (h1 : 1 ≤ x₀) (h : ∀ s₀ : ℂ, ∃ I Ψ : ℂ → ℂ, DifferentiableOn ℂ I {s | 1 < s.re} ∧
    Differentiable ℂ Ψ ∧ Ψ s₀ ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (Z s) a ∧ I s = Ψ s * a) :
    ∃ f, DifferentiableOn ℂ f {s | 1 < s.re} ∧ ∀ s : ℂ, x₀ < s.re → HasProd (Z s) (f s) := by
  choose I Ψ dI dΨ n0 e using h
  have o : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have k : ∀ a b, EqOn (fun s => I a s * Ψ b s) (fun s => I b s * Ψ a s) {s | 1 < s.re} := fun a b => by
    refine (((dI a).mul (dΨ b).differentiableOn).analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
      (((dI b).mul (dΨ a).differentiableOn).analyticOnNhd o) (convex_halfSpace_re_gt 1).isPreconnected (z₀ := ((x₀ + 1 : ℝ) : ℂ))
      (by simp; linarith) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show ((x₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | x₀ < s.re} by simp)] with s hs
    obtain ⟨p, p1, p2⟩ := e a s hs
    obtain ⟨q, q1, q2⟩ := e b s hs
    simp only [Pi.mul_apply, p2, q2, p1.unique q1]; ring
  refine ⟨fun s => I s s / Ψ s s, fun s hs => ?_, fun s hs => ?_⟩
  · refine ((((dI s).differentiableAt (o.mem_nhds hs)).div (dΨ s s) (n0 s)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [o.mem_nhds hs, (dΨ s).continuous.continuousAt.eventually_ne (n0 s)] with t a b
    rw [Pi.div_apply, div_eq_div_iff (n0 t) b]; exact k t s a
  · obtain ⟨p, p1, p2⟩ := e s s hs
    simp only [p2, mul_div_cancel_left₀ _ (n0 s), p1]
theorem pow_bd {x : ℝ} (N : ℕ) (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : (1 - x)⁻¹ ^ N - 1 ≤ 2 * N * 2 ^ N * x := by
  have a : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have b := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) a N
  have c : (1 + 2 * x) ^ N ≤ 1 + 2 * N * 2 ^ N * x := by
    induction N with
    | zero => simp
    | succ N ih =>
      have := ih (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) a N)
      have p : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
      have q : 0 ≤ (N : ℝ) * 2 ^ N * x := by positivity
      rw [pow_succ, pow_succ]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 1 + 2 * x by linarith), mul_le_mul_of_nonneg_left h q,
        mul_le_mul_of_nonneg_right p h0]
  linarith
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : Emb K L)
theorem Fl_congr_of_eq_on_plOv {W W' : ∀ w : Pl L, GLv (Fin n) w → ℂ} {v : Pl K} (h : ∀ w ∈ placesOver₃ L v, W w = W' w) (Φ : (Fin n → Fv K v) → ℂ) :
    E.Fl W Φ = E.Fl W' Φ := by
  funext s g; simp only [Emb.Fl, fun w : placesOver₃ L v => h w.1 w.2]
theorem asaiEulerPolynomial_congr {P : Type} {O : Finset P} {t t' : P → Multiset ℂ} (h : ∀ w ∈ O, t w = t' w) : asaiEulerPolynomial O t = asaiEulerPolynomial O t' := by
  unfold asaiEulerPolynomial
  split_ifs with e
  · have a : e.choose.1 ∈ O := by rw [Finset.ext_iff.1 e.choose_spec.2]; simp
    have b : e.choose.2 ∈ O := by rw [Finset.ext_iff.1 e.choose_spec.2]; simp
    rw [h _ a, h _ b]
  · exact Finset.prod_congr rfl fun w hw => by rw [h w hw]
include E in
set_option maxHeartbeats 800000 in
theorem main (hC : Cmp) (hJ : Conj) (hU : AsaiUnfolding) (hT : KirillovKernelExistence) (hH : Hol) (hL : AsaiUnramifiedLocalIntegral) (hB : AsaiLocalIntegralAnyPlace) (hA : Arch)
    {π : Cusp L (Fin (n + 1))} (u : π.Unitary) : ∃ (S : Finset (Pl K)) (α : Pl L → Fin (n + 1) → ℂ),
      (∀ v ∉ S, ∀ w ∈ placesOver₃ L v, HeckeM (π.loc w) (α w)) ∧ ∀ S' ⊇ S, Cont (fun v => asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)) S' := by
  have hn := n.succ_pos
  obtain ⟨D⟩ := C4.exDat facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u
  obtain ⟨C, hc⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ L _ π u
  have δ1 : ∀ᶠ w : Pl L in cofinite, ‖algebraMap L (Fv L w) E.δ‖ = 1 := by
    filter_upwards [ev_int (algebraMap L (FiniteAdeles₄ L) E.δ), ev_int (algebraMap L (FiniteAdeles₄ L) (E.δ⁻¹ : Lˣ))] with w a b
    rw [ev_alg] at a b
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at b
    exact le_antisymm a ((inv_le_one₀ (by simp)).1 b)
  have ae := E.ae.and (eventually_forall_placesOver (K := K) (δ1.and D.S.eventually_cofinite_notMem))
  let S := (Filter.eventually_cofinite.1 ae).toFinset
  have hS : ∀ v ∉ S, (Spl L v ∨ Ine L v) ∧ ∀ w ∈ placesOver₃ L v, ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧ w ∉ D.S := fun v hv =>
    by_contra fun z => hv ((Set.Finite.mem_toFinset _).2 z)
  refine ⟨S, D.α, fun v hv w hw => D.h w ((hS v hv).2 w hw).2, fun S' sub => ?_⟩
  choose Wb Φb c c0 wb φb ib using fun v => hB K L E (n + 1) v (fun w => π.loc w) hn D.g
  let W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ := fun w => if w.under (𝓞 K) ∈ S' then Wb (w.under (𝓞 K)) w else D.W w
  let Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ := fun v => if v ∈ S' then Φb v else SymplecticTransfer.integralVectorIndicator _ v
  have nS : ∀ w : Pl L, w.under (𝓞 K) ∉ S' → w ∉ D.S := fun w h => ((hS _ fun z => h (sub z)).2 w (mem_placesOver_iff_under_eq.2 rfl)).2
  have hW : Adm true π W := by
    refine ⟨fun w => C4.ψt w ▸ ?_, C4.ae_spherical_of_isCasselmanShalika (S := S'.biUnion (placesOver₃ L)) (α := D.α) (ψ := psi) fun w hw => ?_⟩
    · simp only [W]; split_ifs with e
      exacts [wb _ w, (D.w w (nS w e)).1]
    · have e : w.under (𝓞 K) ∉ S' := fun z => hw (Finset.mem_biUnion.2 ⟨_, z, mem_placesOver_iff_under_eq.2 rfl⟩)
      simp only [W, if_neg e]; exact (D.w w (nS w e)).2
  have hΦ : AdmΦ Φ := C4.admΦ (S := S') (fun v => by simp only [Φ]; split_ifs; exacts [φb v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => if_neg hv
  have bad : ∀ v ∈ S', E.Fl W (Φ v) = E.Fl (Wb v) (Φb v) := fun v hv => by
    simp only [Φ, if_pos hv]
    exact Fl_congr_of_eq_on_plOv E (fun w hw => by simp only [W, mem_placesOver_iff_under_eq.1 hw, if_pos hv]) _
  have good : ∀ v ∉ S', ∀ s : ℂ, 4 * |C| + 2 < s.re → Integrable (E.Fl W (Φ v) s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v) ∧
      intN (E.Fl W (Φ v) s) = ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (D.α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ ∧
      1 ≤ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v ∧ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v - 1 ≤
        2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) * SymplecticTransfer.qv v ^ (-2 : ℝ) := fun v hv s hs => by
    have h := hS v fun z => hv (sub z)
    have q := SymplecticTransfer.one_lt_residueCard₇ v
    have q2 := SymplecticTransfer.two_le_residueCard₃ v
    have l : (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) ≤ SymplecticTransfer.qv v ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le q.le (by push_cast; linarith)
    have l2 : SymplecticTransfer.qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le q.le (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos q2
    have l0 : 0 ≤ (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) := by positivity
    simp only [Φ, if_neg hv]
    refine (fun hy => ?_) (?_ : ∀ w ∈ placesOver₃ L v, SymplecticTransfer.Unram w (psi w) ∧ ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧
      SymplecticTransfer.IsCasselmanShalika (psi w) (D.α w) (W w) ∧ ∀ i, D.α w i ≠ 0 ∧ ‖D.α w i‖ ≤ SymplecticTransfer.qv v ^ (2 * |C|))
    · obtain ⟨a, b, c, d⟩ := (hL K L E (n + 1) v W D.α (SymplecticTransfer.qv v ^ (2 * |C|)) s hn h.1 hy
        (Real.one_le_rpow q.le (by positivity))).2 (by linarith)
      exact ⟨a, b, c, (sub_le_sub_right d 1).trans ((pow_bd _ l0 (l.trans l2)).trans (by gcongr))⟩
    intro w hw
    have x := (h.2 w hw).2
    refine ⟨D.u w x, (h.2 w hw).1, ?_, fun i => ⟨hecke_ne (D.h w x) i, (hc w _ (D.h w x) i).1.trans ?_⟩⟩
    · simp only [W, mem_placesOver_iff_under_eq.1 hw, if_neg hv]; exact (D.w w x).2
    · refine (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ w).le (le_abs_self C)).trans ?_
      rw [Real.rpow_mul (by linarith), Real.rpow_two]
      refine Real.rpow_le_rpow (SymplecticTransfer.residueCard_pos₃ w).le ?_ (abs_nonneg C)
      rcases h.1 with y | y
      · rw [(y.2 ⟨w, hw⟩).1]; nlinarith
      · exact (y.2 ⟨w, hw⟩).1.le
  let μ : Measure (G K (n + 1)) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨DN, dN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 0
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (n + 1)).1
  obtain ⟨e, e0, Eu⟩ := LocalIntegrandEulerProduct.euler_ex RankinSelbergTheory.Eu.euler hμ dN hν
  have LE := le_of E hC hn u hW hΦ
  obtain ⟨f, df, pf⟩ := glue (x₀ := 4 * |C| + 2) (Z := fun s (v : {v // v ∉ S'}) =>
    ((asaiEulerPolynomial (placesOver₃ L v.1) fun w => ms (D.α w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (by linarith [abs_nonneg C]) fun s₀ => by
    obtain ⟨Ω, hΩ, A⟩ := hA K L E (n + 1) ν s₀ hν
    obtain ⟨f, kf, g⟩ := glob E hC hJ hU hT hH u μ hμ dN hΩ
    obtain ⟨I, dI, eI⟩ := g W Φ hW hΦ
    obtain ⟨a1, a2, a3⟩ := A f kf
    have pc : ∏ v ∈ S', c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
    refine ⟨I, fun s => e * (∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν) * ∏ v ∈ S', c v, dI, (a2.const_mul _).mul_const _,
      mul_ne_zero (mul_ne_zero (by exact_mod_cast e0.ne') a3) pc, fun s hs => ?_⟩
    obtain ⟨c1, -, -, -, -, -, -, -, c9, -⟩ := hC K L E (n + 1)
    have cf : Continuous fun h => f (E.κI h) * (adI h : ℂ) ^ s :=
      (kf.1.comp ((continuous_const.mul (c1.comp (by fun_prop))).mul continuous_const).fst).mul
        ((ad_cpow_cont s).comp (by fun_prop))
    have nf : ∀ a, IsArchimedeanUnitriangular a → ∀ h, f (E.κI (a * h)) * (adI (a * h) : ℂ) ^ s = f (E.κI h) * (adI h : ℂ) ^ s := fun a ha h => by
      have k1 : E.κI (a * h) = E.κI a * E.κI h := by
        rw [Emb.κI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
        show _ = (E.κ (a, 1) * E.κ (h, 1)).1
        simp only [Emb.κ, map_mul]; congr 1; group
      have k2 : adI (a * h) = adI h := by
        rw [adI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
        exact ad_N _ (unitriangular_of_archimedean_unipotent ha) _
      rw [k1, kf.2.2.1 _ (c9 a ha).1, (c9 a ha).2, one_mul, k2]
    have hi : IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ := by
      rw [← localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
      refine (Eu _ _ cf nf (LE.continuous_localRankinSelbergIntegrand s) (fun v a ha g => LE.localRankinSelbergIntegrand_unipotent_mul s v ha g) (LE.FF_almostEverywhereSpherical s)).2 (a1 s) ?_ ?_ <;> rw [localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
      · intro v
        by_cases hv : v ∈ S'
        · simp only [bad v hv]; exact (ib v s).1
        · exact (good v hv s hs).1
      · refine ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) one_lt_two).mul_left
          (2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) : ℝ)).of_norm_bounded_eventually ?_
        filter_upwards [S'.eventually_cofinite_notMem] with v hv
        rw [Real.norm_of_nonneg (sub_nonneg.2 (good v hv s hs).2.2.1)]
        exact (good v hv s hs).2.2.2
    have f0 : (fun h => f (E.κI h) * (adI h : ℂ) ^ s) ≠ 0 := fun z => by
      simpa [Emb.κI, Emb.κ, kf.2.1, adI, show ((1, 1) : G K (n + 1)) = 1 from rfl, ad, (ideleNorm_pos₂ _).ne'] using congrFun z 1
    obtain ⟨a, p, q⟩ := LE.euler Eu s (fun _ => ⟨cf, nf⟩) (localRankinSelbergIntegrand_eq_asaiLocalIntegrand E W Φ s ▸ hi) f0
    have p' : HasProd (fun v => intN (E.Fl W (Φ v) s)) a := by
      have : HasProd (fun v => intN (LocalRankinSelbergIntegrand (W1 E W) (fun _ _ => 1) Φ s v)) a := p
      rwa [localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
    have ec : ∀ v ∈ S', intN (E.Fl W (Φ v) s) = c v := fun v hv => by rw [bad v hv]; exact (ib v s).2
    have r := hp_compl S' p' fun v hv => ec v hv ▸ c0 v
    rw [Finset.prod_congr rfl fun v hv => congrArg (·⁻¹) (ec v hv), Finset.prod_inv_distrib,
      funext fun v : {v // v ∉ S'} => (good v.1 v.2 s hs).2.1] at r
    refine ⟨_, r, ?_⟩
    rw [eI s (by linarith [abs_nonneg C]) hi, ← localRankinSelbergIntegrand_eq_asaiLocalIntegrand, q]
    field_simp
  exact ⟨f, _, df, pf⟩
end AsaiHolomorphy
theorem asaiEulerFactor_eq_asaiEulerPolynomial {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (A : AutomorphicTensorProduct.Isob k') (v : Pl k) :
    asE h A v = asaiEulerPolynomial (BaseChangeAndInduction.ov h v) (AutomorphicTensorProduct.satI A) := by
  unfold asE asaiEulerPolynomial
  congr!
theorem asai_holomorphy_of_local_and_global_hypotheses (hE : EmbEx) (hC : Cmp) (hJ : Conj) (hS : Step) (hP : AveragedFourierExpansion) (hI : AsaiMirabolicConvergence) (hT : KirillovKernelExistence) (hH : Hol) (hL : AsaiUnramifiedLocalIntegral)
    (hB : AsaiLocalIntegralAnyPlace) (hA : Arch) : AsH := by
  intro k k' _ _ _ s σ η C ρ u
  have key : ∀ (r : ℕ) (π : Cusp k' (Fin r)), 0 < r → π.Unitary → ∃ S : Finset (Pl k), ∀ S' ⊇ S,
      Cont (fun v => asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v) fun w => AutomorphicTensorProduct.sat (π.loc w)) S' := fun r π hr u => by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    let _ := (incl C.le).toAlgebra
    obtain ⟨E⟩ := hE k k' inferInstance (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
    obtain ⟨S, α, h, H⟩ := AsaiHolomorphy.main E hC hJ (asaiUnfolding_of_averagedFourierExpansion hC hJ hS hP hI) hT hH hL hB hA (π := π) u
    refine ⟨S, fun S' sub => ?_⟩
    obtain ⟨f, x, d, p⟩ := H S' sub
    refine ⟨f, x, d, fun z hz => ?_⟩
    have e : ∀ v : {v // v ∉ S'}, (asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v.1) fun w => AutomorphicTensorProduct.sat (π.loc w)) = asaiEulerPolynomial (placesOver₃ k' v.1) fun w => ms (α w) :=
      fun v => AsaiHolomorphy.asaiEulerPolynomial_congr (O := placesOver₃ k' v.1) fun w hw => AutomorphicTensorProduct.sat_of_hecke (h v.1 (fun z => v.2 (sub z)) w hw)
    simp only [e]
    exact p z hz
  obtain ⟨S, H⟩ := key _ ρ.f ρ.2 u
  refine ⟨S, fun S' sub => ?_⟩
  simp only [asaiEulerFactor_eq_asaiEulerPolynomial, funext (BaseChangeAndInduction.QuadraticCharacterInduction.satake_isobaric_singleton₃ ρ)]
  exact H S' sub
end CMBaseChange
