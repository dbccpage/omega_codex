import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Convergence
import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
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
open scoped ComplexOrder
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D _root_.CMBaseChange.AsaiHolomorphy CyclicBaseChange.A.FlickerIntegralFamily
variable (E : Emb K L) {μ₁ : Measure (G1 K (Fin (n + 1)))} [μ₁.IsHaarMeasure] {D₁ : Set (G1 K (Fin (n + 1)))}

theorem whittaker_unipotent_invariant {φ : G L n → ℂ} (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) {u : G K n} (hu : SymplecticTransfer.UniT (LocalHarmonicAnalysis.FlathNumberField.jG u)) (g) :
    PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι (u * g)) = PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) := by
  have pA : IsMirabolicRationalInvariant φ := by rintro _ ⟨γ, -, rfl⟩ g; exact h.inv γ g
  obtain ⟨a, b⟩ := (CMBaseChange.cmp K L E n).2.2.2.2.2.2.2.1 u hu
  have e : E.D n * E.ι (u * g) = E.κ u * (E.D n * E.ι g) := by simp only [Emb.κ, map_mul]; group
  have c : ∀ g, _ = PartialWhittakerCoefficient _ 1 φ (E.D n * g) := (CMBaseChange.conj L E.δ).2.1 _ φ h.cont pA
  rw [c, c, e, CMBaseChange.AsaiHolomorphy.WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant h.cont pA) a, b, one_mul]

theorem small_res {φ : G L (n + 1) → ℂ} (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers (fun g : G K (n + 1) => φ (E.ι g)) r M := by
  intro r r0
  obtain ⟨U, hU, hf⟩ := h.lev
  obtain ⟨k, C, hd⟩ := A2.decay L (n + 1) U ⌈r⌉₊ n.succ_pos hU
  obtain ⟨B, hB⟩ := h.bd k
  refine ⟨|C * B|, growthBound_of_norm_le_pow (fun g => (hd φ B h hf hB _).trans ?_) r0 (Nat.le_ceil r)⟩
  have c5 := ((CMBaseChange.cmp K L E (n + 1)).2.2.2.2.1 g).2.2 n.succ_pos
  have m0 : 0 ≤ CMBaseChange.m1 (E.ι g) := (KirillovKernel.m1_pos _).le
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ m0 (min_le_min_left _ (min_le_min c5.1 c5.2)) _) (pow_nonneg m0 _) (abs_nonneg _)

theorem flicker_integral_residue_eq_period (d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D₁ μ₁) (μ : Measure (G K (n + 1))) [hμ : μ.IsHaarMeasure] {DN} (dN : IsRationalFundamentalDomain 0 μ DN)
    {Φ : AdelicRowVector K (Fin (n + 1)) → ℂ} (hΦ : RankinSelbergTheory.RapidDecayWithFourier Φ) (h0 : Φ 0 = 0) (h1 : FT Φ 0 ≠ 0) :
    ∃ c : ℂ, ∀ φ : G L (n + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ → (∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) → ∃ I : ℂ → ℂ, Differentiable ℂ I ∧
      I 1 = ∫ x in D₁, φ (E.ι x.1) ∂μ₁ ∧
      ∀ᶠ s in lR, I s = c * (s - 1) * ∫ g in DN, PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ := by
  have hn := n.succ_pos
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ d₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K (n + 1) μ₁ D₁ ‹_› d₁).1
  obtain ⟨DP, dP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 n
  obtain ⟨c1, c2, -⟩ := CMBaseChange.cmp K L E (n + 1)
  refine ⟨RankinSelbergTheory.nd K (Fin (n + 1)) / (c * FT Φ 0), fun φ h cen => ?_⟩
  let F (g : G K (n + 1)) := φ (E.ι g)
  have Fc : Continuous F := h.cont.comp c1
  have Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g := fun γ g => by simp only [F, map_mul, c2, h.inv]
  have Fa : ∀ (t : ℝ) g, F (scA (aI t) * g) = Complex.exp (0 * t) * F g := fun t g => by
    simp only [F, map_mul, AsC.ι_sc, AsC.iA_aI, cen, zero_mul, Complex.exp_zero, one_mul]
  obtain ⟨B, hB⟩ : ∃ B, ∀ g, ‖F g‖ ≤ B := by
    obtain ⟨U, hU, hf⟩ := h.lev
    obtain ⟨k, C, hd⟩ := A2.decay L (n + 1) U 0 hn hU
    obtain ⟨B, hB⟩ := h.bd k
    exact ⟨C * B, fun g => by simpa using hd φ B h hf hB (E.ι g)⟩
  refine ⟨fun s => CyclicBaseChange.A.FlickerIntegralFamily.CompletedFlickerIntegral D₁ μ₁ c F Φ 0 s / (c * FT Φ 0), (differentiable_HH fin Fc rfl (small_res E h) hΦ).div_const _, ?_, ?_⟩
  · have : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c0
    simp only [CyclicBaseChange.A.FlickerIntegralFamily.CompletedFlickerIntegral, F, sub_self, mul_zero, zero_add, zero_mul]; field_simp
  filter_upwards [ev_lR.2 (integrableOn_whittaker_unfolded E h hΦ.1 μ dN), (ev_lR (p := fun s => 1 < s.re)).2 ⟨1, fun _ h => h⟩] with s hi hs
  have cb : Continuous fun g : G K (n + 1) => Φ (lr g) * (ad g : ℂ) ^ s := (hΦ.1.1.comp lr_cont).mul (ad_cpow_cont s)
  rw [HH_eq_mul_integral hD hc fin dP Fc Fi rfl Fa (small_res E h) hB hΦ h0 hs,
    CMBaseChange.asaiUnfolding_of_averagedFourierExpansion CMBaseChange.cmp CMBaseChange.conj CMBaseChange.step (CMBaseChange.averagedFourierExpansion_of CMBaseChange.cmp CMBaseChange.conj) (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj) K L E n μ DP DN
      (fun g => F g * (Φ (lr g) * (ad g : ℂ) ^ s)) (fun g => PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) * (Φ (lr g) * (ad g : ℂ) ^ s)) hμ dP dN
      (Fc.mul cb).measurable (((W_cont (CMBaseChange.conj L E.δ).1 h.cont 1).comp c1).mul cb).measurable _ _
      (RankinSelbergTheory.D.main hD hc fin dP Fc Fi rfl Fa (small_res E h) hΦ hs).1 hi]
  · ring
  · refine fun x => ⟨(Φ (lr x) * (ad x : ℂ) ^ s) • SymplecticTransfer.rt (E.ι x) φ, CMBaseChange.AsaiHolomorphy.sc_smul (L2.smoothCuspidal_rightTranslate h _) _, fun g g1 g2 => ?_⟩
    rw [CMBaseChange.AsaiHolomorphy.lr_mul g1, ad_mul, g2, one_mul]
    constructor <;> simp only [F, PartialWhittakerCoefficient, SymplecticTransfer.rt, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] <;> ring
  · intro γ a g
    simp only [lr_P hn γ a, ad_P γ a]
    obtain ⟨γ, -, rfl⟩ := a
    rw [Fi]
  · intro u hu g
    simp only [C2.lr_N hn u hu, ad_N u hu, whittaker_unipotent_invariant E h hu]

def ball (n : ℕ) (S : Finset (Pl K)) (j : ℕ) (v : Pl K) : (Fin n → Fv K v) → ℂ :=
  if v ∈ S then (LocalHarmonicAnalysis.MirabolicRankinSelberg.bl (SymplecticTransfer.eA n (Fv K v)) (-j)).1 else SymplecticTransfer.integralVectorIndicator n v

theorem adm_ball (n : ℕ) (S : Finset (Pl K)) (j : ℕ) : AdmΦ (ball n S j) :=
  C4.admΦ (S := S) (fun v => by unfold ball; split_ifs; exacts [Subtype.prop _, integralIndicator_mem_schwartzBruhat₂]) fun _ hv => if_neg hv

theorem exists_test (n : ℕ) (S : Finset (Pl K)) (j : ℕ) :
    ∃ a : SchwartzMap (ArchimedeanRowVector K (Fin (n + 1))) ℂ, a 0 = 0 ∧ FT (RankinSelbergTheory.pureTensor₃ a (pf (ball (n + 1) S j))) 0 ≠ 0 := by
  have ne : (1 : ArchimedeanRowVector K (Fin (n + 1))) ≠ 0 := fun h => one_ne_zero (α := K) <| mixedEmbedding_injective K <| by
    rw [map_one, map_zero]; exact congrFun h 0
  obtain ⟨f, f0, fc, fs, fr, f1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (compl_singleton_mem_nhds ne)
  let a := (fc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp fs)
  have ha (x) : a x = f x := rfl
  refine ⟨a, by rw [ha, image_eq_zero_of_notMem_tsupport (f := f) fun h => f0 h rfl]; rfl, fun z => ?_⟩
  have r := (sb_of_schwartzBruhat_tensor a (isLocalBruhatFamily_of_admissible (adm_ball (n + 1) S j)).finiteSchwartzBruhat_prod₂).1
  have pos (x) : 0 ≤ RankinSelbergTheory.pureTensor₃ a (pf (ball (n + 1) S j)) x := by
    refine mul_nonneg (Complex.zero_le_real.2 (fr ⟨_, rfl⟩).1) (finprod_nonneg fun v => ?_)
    unfold ball; split_ifs <;> simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ballIndicator_apply, SymplecticTransfer.integralVectorIndicator] <;> split_ifs <;> simp
  have one : RankinSelbergTheory.pureTensor₃ a (pf (ball (n + 1) S j)) (fun i => (1, SymplecticTransfer.eA (n + 1) (FiniteAdeles₄ K) i)) = 1 := by
    change a 1 * ∏ᶠ v, ball (n + 1) S j v (fun i => ev v (SymplecticTransfer.eA (n + 1) (FiniteAdeles₄ K) i)) = 1
    rw [ha, f1, finprod_eq_one_of_forall_eq_one fun v => ?_]; · simp
    rw [show (fun i => ev v (SymplecticTransfer.eA (n + 1) (FiniteAdeles₄ K) i)) = SymplecticTransfer.eA (n + 1) _ from funext fun i => by simp only [SymplecticTransfer.eA]; split_ifs <;> simp]
    unfold ball; split_ifs
    · exact if_pos (by simpa using (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) (-j : ℤ)).le)
    · exact if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp only [SymplecticTransfer.eA]; split_ifs <;> simp)
  simp only [FT, dotProduct_zero, AddChar.map_zero_eq_one, mul_one] at z
  have := integral_pos_of_integrable_nonneg_nonzero (f := fun x => RCLike.re (RankinSelbergTheory.pureTensor₃ a (pf (ball (n + 1) S j)) x))
    (x := fun i => (1, SymplecticTransfer.eA (n + 1) (FiniteAdeles₄ K) i)) (Complex.continuous_re.comp r.1) r.int.re (fun x => (pos x).1) (by simp [one])
  rw [integral_re r.int, z] at this; simp at this

def factor (S : Finset (Pl K)) (F : ∀ v : Pl K, GLv (Fin (n + 1)) v → ℂ) (s : ℂ) (v : Pl K) : ℂ :=
  if v ∈ S then zeta (F v) s else PsiE (F v) (fun _ => 1) (SymplecticTransfer.integralVectorIndicator _ v) s

structure HasRes (S : Finset (Pl K)) (F : ∀ v : Pl K, GLv (Fin (n + 1)) v → ℂ) (y : ℂ) : Prop where
  le : ∀ Φ, AdmΦ Φ → EqualRankIntegral.EulerProductLocalData (fun _ => 1) F (fun _ _ => 1) Φ
  lev : ∀ v, ∀ᶠ κ in 𝓝 1, ∀ g, F v (g * κ) = F v g
  res : ∃ Y : ℂ → ℂ, AnalyticOnNhd ℂ Y {s | 1 ≤ s.re} ∧ Y 1 = y ∧ ∀ᶠ s in lR, HasProd (factor S F s) (Y s / (s - 1))

theorem exists_arch (d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D₁ μ₁) (S : Finset (Pl K)) {j : ℕ} (hj : 0 < j) (f : ArchimedeanGL₃ K (n + 1) → ℂ) :
    ∃ Ψ : ℂ → ℂ, ∀ (φ : G L (n + 1) → ℂ) F y, RankinSelbergTheory.IsSmoothBoundedCuspidal φ → (∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) → HasRes S F y →
      (∀ v ∈ S, ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin (n + 1)) j, ∀ g, F v (g * κ) = F v g) → (∀ g, PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) = pW f F g) →
      ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ I 1 = ∫ x in D₁, φ (E.ι x.1) ∂μ₁ ∧ ∀ᶠ s in lR, ∀ p, HasProd (factor S F s) p → I s = Ψ s * p := by
  let μ : Measure (G K (n + 1)) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨DN, dN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 0
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (n + 1)).1
  obtain ⟨e, -, Eu⟩ := LocalIntegrandEulerProduct.euler_ex RankinSelbergTheory.Eu.euler hμ dN hν
  obtain ⟨a, a0, a1⟩ := exists_test n S j
  have sb := sb_of_schwartzBruhat_tensor a (isLocalBruhatFamily_of_admissible (adm_ball (n + 1) S j)).finiteSchwartzBruhat_prod₂
  obtain ⟨c, hc⟩ := flicker_integral_residue_eq_period E d₁ μ dN sb (mul_eq_zero_of_left a0 _) a1
  choose b _ hb using fun v : Pl K => LocalHarmonicAnalysis.WhittakerTypeLFactors.zetaIntegral_ballIndicator_descent (v := v) (k := n) hj
  let A (s : ℂ) (x : ArchimedeanGL₃ K (n + 1)) := f x * 1 * a (EqualRankIntegral.eI x) * (adI x : ℂ) ^ s
  refine ⟨fun s => c * (s - 1) * e * (∫ x, A s x ∂ν) * ∏ v ∈ S, b v, fun φ F y h cen hF lev wk => ?_⟩
  obtain ⟨I, dI, I1, eI⟩ := hc φ h cen
  refine ⟨I, dI, I1, ?_⟩
  have le := hF.le _ (adm_ball (n + 1) S j)
  filter_upwards [eI, ev_lR.2 (integrableOn_whittaker_unfolded E h sb.1 μ dN)] with s eI hi p hp
  have eB (g) : PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) * (RankinSelbergTheory.pureTensor₃ a (pf (ball (n + 1) S j)) (lr g) * (ad g : ℂ) ^ s) =
      pW (A s) (LocalRankinSelbergIntegrand F (fun _ _ => 1) (ball (n + 1) S j) s) g := by
    refine Eq.trans ?_ (le.global_integrand_eq_pureTensor_equalRank f (fun _ => 1) (fun x => a (EqualRankIntegral.eI x)) s g)
    simp only [wk, finprod_one, mul_one, RankinSelbergTheory.pureTensor₃, EqualRankIntegral.inf_lr]; rfl
  simp only [eB] at eI hi
  by_cases A0 : A s = 0
  · simp [eI, A0, pW]
  obtain ⟨q, hq, eq⟩ := le.euler Eu s (f := A s) (fun ne => by
    obtain ⟨r, hr⟩ := LocalIntegrandEulerProduct.ex_pt (le.FF_almostEverywhereSpherical s) ne
    have eA (x) : A s x = _ := eq_div_of_mul_eq hr (eB (x, r)).symm
    refine ⟨?_, fun u hu x => ?_⟩
    · rw [funext eA]
      exact ((((W_cont (CMBaseChange.conj L E.δ).1 h.cont 1).comp (CMBaseChange.cmp K L E (n + 1)).1).mul
        ((sb.1.1.comp lr_cont).mul (ad_cpow_cont s))).comp (Continuous.prodMk_left r)).div_const _
    · have U := unitriangular_of_archimedean_unipotent hu
      rw [eA, eA, show ((u * x, r) : G K (n + 1)) = (u, 1) * (x, r) by simp, whittaker_unipotent_invariant E h U, C2.lr_N n.succ_pos _ U, ad_N _ U]) hi A0
  have h1 : HasProd (fun v => if v ∈ S then b v else 1) (∏ v ∈ S, if v ∈ S then b v else 1) :=
    hasProd_prod_of_ne_finset_one fun _ hv => if_neg hv
  rw [Finset.prod_congr rfl fun _ hv => if_pos hv] at h1
  rw [eI, eq, hq.unique ((h1.mul hp).congr_fun fun v => ?_)]; · ring
  unfold factor ball; split_ifs with hv
  · have := hb v (F v) (le.cw v) (fun u hu g => by simpa using le.nw v u hu g) (lev v hv) 0 s
    rw [zero_add] at this
    refine Eq.trans ?_ this
    simp only [PsiE, LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral, mul_one, sub_zero]; rfl
  · rw [one_mul]

theorem HasRes.level {S : Finset (Pl K)} {F y} (h : HasRes (n := n) S F y) :
    ∀ᶠ j in atTop, ∀ v ∈ S, ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin (n + 1)) j, ∀ g, F v (g * κ) = F v g :=
  S.eventually_all.2 fun v _ => by
    obtain ⟨m, -, hm⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.eventually_iff.1 (h.lev v)
    exact (eventually_ge_atTop m).mono fun j hj κ hκ => hm (SymplecticTransfer.principalCongruenceSubgroupGL_anti hj hκ)

theorem cross (d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D₁ μ₁) {S : Finset (Pl K)} {f : ArchimedeanGL₃ K (n + 1) → ℂ} {φ φ' : G L (n + 1) → ℂ} {F F' y y'}
    (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (h' : RankinSelbergTheory.IsSmoothBoundedCuspidal φ') (cen : ∀ (t : ℝ) x, φ (scA (aI t) * x) = φ x) (cen' : ∀ (t : ℝ) x, φ' (scA (aI t) * x) = φ' x)
    (r : HasRes S F y) (r' : HasRes S F' y') (wk : ∀ g, PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) = pW f F g)
    (wk' : ∀ g, PartialWhittakerCoefficient (χa E.δ) 1 φ' (E.ι g) = pW f F' g) :
    (∫ x in D₁, φ (E.ι x.1) ∂μ₁) * y' = (∫ x in D₁, φ' (E.ι x.1) ∂μ₁) * y := by
  obtain ⟨j, hj, l, l'⟩ := ((eventually_gt_atTop 0).and (r.level.and r'.level)).exists
  obtain ⟨Ψ, H⟩ := exists_arch E d₁ S hj f
  obtain ⟨I, dI, I1, eI⟩ := H φ F y h cen r l wk
  obtain ⟨I', dI', I1', eI'⟩ := H φ' F' y' h' cen' r' l' wk'
  obtain ⟨Y, aY, Y1, pY⟩ := r.res
  obtain ⟨Y', aY', Y1', pY'⟩ := r'.res
  obtain ⟨x, hx⟩ := ev_lR.1 (show ∀ᶠ s in lR, I s * Y' s = I' s * Y s by
    filter_upwards [eI, eI', pY, pY'] with s a a' b b'
    rw [a _ b, a' _ b']; ring)
  rw [← I1, ← I1', ← Y1, ← Y1']
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := {s : ℂ | 1 ≤ s.re}) (z₀ := ((|x| + 1 : ℝ) : ℂ))
    (fun s hs => (dI.analyticAt s).mul (aY' s hs)) (fun s hs => (dI'.analyticAt s).mul (aY s hs))
    (convex_halfSpace_re_ge 1).isPreconnected (by simp)
    (eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ((le_abs_self x).trans_lt (lt_add_one _))) hx)
    (by simp)

end ArtinSoluble.X.A12.Per
