import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.RootExchange
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Asymptotics
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP CP Cusp)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal PartialWhittakerCoefficient χb pW Adm)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace TwoVectorContinuationBounds

def subOneMulZeta (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem subOneMulZeta_of_ne_one {s : ℂ} (h : s ≠ 1) : subOneMulZeta s = (s - 1) * riemannZeta s := if_neg h

theorem differentiableAt_subOneMulZeta {s : ℂ} (h : s ≠ 1) : DifferentiableAt ℂ subOneMulZeta s := by
  have h1 : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with z hz
  exact subOneMulZeta_of_ne_one hz

theorem differentiable_subOneMulZeta : Differentiable ℂ subOneMulZeta := by
  intro s
  by_cases h : s = 1
  · subst h
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ subOneMulZeta z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_subOneMulZeta hz
    have hc : ContinuousAt subOneMulZeta 1 := by
      rw [continuousAt_iff_punctured_nhds]
      have : subOneMulZeta 1 = 1 := if_pos rfl
      rw [this]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (subOneMulZeta_of_ne_one hz).symm
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · exact differentiableAt_subOneMulZeta h

theorem hp_open : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem hp_conn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected

theorem zd_of {E Z e E₁ Q : ℂ → ℂ} {c : ℂ} {X : ℝ} (dE : Differentiable ℂ E) (dZ : DifferentiableOn ℂ Z {s | 0 < s.re})
    (de : Differentiable ℂ e) (dE₁ : Differentiable ℂ E₁) (dQ : Differentiable ℂ Q) (hQ : ∀ s : ℂ, s.re ≠ 1 → Q s ≠ 0)
    (h : ∀ s : ℂ, X < s.re → Q s * E s = s * subOneMulZeta s * c * Z s * e s * E₁ s) : IsZetaDivisibleInStrip E := by
  intro s₀ p₀ p₁
  set U : Set ℂ := {s | 0 < s.re} with hU
  have dl : DifferentiableOn ℂ (fun s => Q s * E s) U := (dQ.mul dE).differentiableOn
  have dr : DifferentiableOn ℂ (fun s => s * subOneMulZeta s * c * Z s * e s * E₁ s) U :=
    ((((differentiable_id.mul differentiable_subOneMulZeta).mul_const c).differentiableOn.mul dZ).mul de.differentiableOn).mul dE₁.differentiableOn
  have al := dl.analyticOnNhd hp_open
  have ar := dr.analyticOnNhd hp_open
  set z : ℂ := ((max X 1 + 1 : ℝ) : ℂ) with hz
  have zr : z.re = max X 1 + 1 := by simp [hz]
  have zU : z ∈ U := by
    show 0 < z.re
    rw [zr]; have := le_max_right X 1; linarith
  have ev : (fun s => Q s * E s) =ᶠ[𝓝 z] fun s => s * subOneMulZeta s * c * Z s * e s * E₁ s := by
    have : {s : ℂ | X < s.re} ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      show X < z.re
      rw [zr]; have := le_max_left X 1; linarith)
    filter_upwards [this] with s hs using h s hs
  have eq := al.eqOn_of_preconnected_of_eventuallyEq ar hp_conn zU ev
  have s₀U : s₀ ∈ U := p₀
  have Q0 : Q s₀ ≠ 0 := hQ s₀ p₁.ne
  have s1 : s₀ ≠ 1 := fun e => by simp [e] at p₁
  have cZ : ContinuousAt Z s₀ := (dZ.differentiableAt (hp_open.mem_nhds s₀U)).continuousAt
  have cH : ContinuousAt (fun s => s * (s - 1) * c * Z s * e s * E₁ s / Q s) s₀ := by
    refine ContinuousAt.div ?_ dQ.continuous.continuousAt Q0
    exact ((((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul continuousAt_const).mul cZ).mul
      de.continuous.continuousAt).mul dE₁.continuous.continuousAt
  have bo := cH.isBigO_one ℂ
  refine ((bo.mul (isBigO_refl riemannZeta (𝓝 s₀))).trans (by simpa using isBigO_refl riemannZeta (𝓝 s₀))).congr' ?_ (by rfl)
  filter_upwards [hp_open.mem_nhds s₀U, eventually_ne_nhds s1, dQ.continuous.continuousAt.eventually_ne Q0] with s a b q
  have := eq a
  simp only at this
  rw [subOneMulZeta_of_ne_one b] at this
  have s1' : Q s ≠ 0 := q
  field_simp
  linear_combination -this

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem hasSharpGauge_zero (w₀ : RP K) : HasSharpGauge₂ (n := n) w₀ 0 := fun ε _ N => ⟨0, fun x k _ => by simp⟩

theorem hasSharpGauge_mul_const {w₀ : RP K} {f g : ArchimedeanGL₃ K n → ℂ} (c : ℂ) (hf : HasSharpGauge₂ w₀ f) (e : ∀ x, g x = f x * c) : HasSharpGauge₂ w₀ g := fun ε hε N => by
  obtain ⟨C, hC⟩ := hf ε hε N
  refine ⟨C * ‖c‖, fun x k hk => ?_⟩
  rw [e, norm_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC x k hk) (norm_nonneg _)

theorem pure_fix {w₀ : RP K} {b : Bool} {π : Cusp K (Fin n)} {φ w W} (hP : Pure b π φ w W)
    (hg : ∀ y, HasSharpGauge₂ w₀ fun g => PartialWhittakerCoefficient (χb K b) 1 φ (g, y)) : ∃ w₁, Pure b π φ w₁ W ∧ HasSharpGauge₂ w₀ w₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  by_cases h : pW w W = 0
  · refine ⟨0, ⟨h1, h2, h3, ?_, continuous_zero, fun u _ g => by simp⟩, hasSharpGauge_zero w₀⟩
    rw [h4, h]
    funext g
    simp [pW]
  · obtain ⟨g, hg₀⟩ := Function.ne_iff.1 h
    refine ⟨w, ⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
    set d : ℂ := ∏ᶠ v, W v (AutomorphicRepresentationsGL.Loc.cp v g.2) with hd
    have d0 : d ≠ 0 := fun e => hg₀ (by simp [pW, ← hd, e])
    refine hasSharpGauge_mul_const d⁻¹ (hg g.2) fun x => ?_
    rw [h4]
    simp only [pW]
    rw [← hd]
    field_simp

end TwoVectorContinuationBounds

theorem TwoVectorContinuationBounds.pureTensorZetaDivisibility_of_unfolding (h1 : UnfoldingPureTensors) (h2 : FiniteIntegralsEntireMultiple) (h3 : ArchimedeanIntegralHolomorphic) (h4 : GaugeG) (h5 : SmoothVectorsInfinitesimalChar) : PureTensorZetaDivisibility := by
  intro K _ _ n w₀ μ DP π φ φ' w w' W W' Φ Φv E hn one hμ hP ni pu pu' hΦ hC
  obtain ⟨u, ⟨P, Pd, ε, J, E₁, Q, dE₁, dQ, hQ, hL⟩, im⟩ := ni
  have ud := u.dual
  have hb : RankinSelbergTheory.HeckeEigenvalueBound.bar π = π.dual := RankinSelbergTheory.HeckeEigenvalueBound.bar_dual RankinSelbergTheory.Main.conjugateRankinSelbergEntire₂ RankinSelbergTheory.Main.facEx hn u
  have st : star φ' ∈ π.1 := RankinSelbergTheory.HeckeEigenvalueBound.mem_bar.1 (by rw [hb]; exact pu'.1)
  have iv := RankinSelbergTheory.L2.inv K n φ' pu'.2.1
  have sst : IsSmoothBoundedCuspidal (star φ') := iv.2.1
  have g1 : ∀ y, HasSharpGauge₂ w₀ fun g => PartialWhittakerCoefficient (χb K true) 1 φ (g, y) := fun y =>
    h4 K n w₀ φ _ true y one pu.2.1 (h5 K n π w₀ hn u φ pu.1 pu.2.1) im
  have g2 : ∀ y, HasSharpGauge₂ w₀ fun g => PartialWhittakerCoefficient (χb K false) 1 φ' (g, y) := fun y ε hε N => by
    obtain ⟨C, hC⟩ := h4 K n w₀ (star φ') _ true y one sst (h5 K n π w₀ hn u _ st sst) im ε hε N
    refine ⟨C, fun x k hk => ?_⟩
    have e := (iv.2.2.2 false (((AutomorphicRepresentationsGL.jR w₀) (tor x * k)).1, y)).2
    refine le_trans (le_of_eq ?_) (hC x k hk)
    simp only [Bool.not_false] at e
    show ‖PartialWhittakerCoefficient (χb K false) 1 φ' (((AutomorphicRepresentationsGL.jR w₀) (tor x * k)).1, y)‖ = ‖PartialWhittakerCoefficient (χb K true) 1 (star φ') (((AutomorphicRepresentationsGL.jR w₀) (tor x * k)).1, y)‖
    rw [e, RCLike.norm_conj]
  obtain ⟨w₁, p1, gw⟩ := TwoVectorContinuationBounds.pure_fix pu g1
  obtain ⟨w₂, p2, gw'⟩ := TwoVectorContinuationBounds.pure_fix pu' g2
  obtain ⟨⟨ν, hν⟩, -⟩ := RankinSelbergTheory.L1.sec K n
  obtain ⟨c, x₀, hU⟩ := h1 K n μ DP ν π π.dual φ φ' w₁ w₂ W W' Φ Φv hn hμ hP hν u ud p1 p2 hΦ
  obtain ⟨e, x₁, de, hF⟩ := h2 K n π π.dual W W' Φv P Pd ε hn u ud p1.2.2.1 p2.2.2.1 hΦ J
  have dZ := h3 K n w₀ ν w₁ w₂ Φ hn one hν p1.2.2.2.2.1 p2.2.2.2.2.1 p1.2.2.2.2.2 p2.2.2.2.2.2 gw gw'
  obtain ⟨x₂, hl⟩ := hL
  refine TwoVectorContinuationBounds.zd_of hC.1 dZ de dE₁ dQ hQ (X := max (max x₀ x₁) (max x₂ 1)) (c := c) fun s hs => ?_
  have a0 : x₀ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
  have a1 : x₁ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
  have a2 : x₂ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have a3 : 1 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  obtain ⟨a, ha, hz⟩ := hl s a2
  have j := hU s a0 _ (hF s a1 a ha)
  have s1 : s ≠ 1 := fun e => by simp [e] at a3
  rw [hC.2 s a3, j, TwoVectorContinuationBounds.subOneMulZeta_of_ne_one s1]
  linear_combination -(s * (s - 1) * c * (∫ h, zI w₁ w₂ Φ s h ∂ν) * e s) * hz
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
theorem finiteIntegralsEntireMultiple_holds : FiniteIntegralsEntireMultiple := by
  intro K _ _ n π π' W W' Φ P Pd ε hn u u' hW hW' hΦ J
  obtain ⟨D⟩ := C4.exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ hn hn u u'
  have h1 : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => C4.ψt v ▸ hW.1 v
  have h2 : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => C4.ψf v ▸ hW'.1 v
  have e := ((hW.2.and hW'.2).and hΦ.2).and D.S.finite_toSet.compl_mem_cofinite
  have k := fun v (hv : v ∉ e.toFinset) => not_not.1 fun z => hv ((Set.Finite.mem_toFinset e).2 z)
  let D' : C4.Dat π π' := ⟨e.toFinset, D.α, D.β, D.C, W, W', D.g, D.g', fun v h => D.u v (k v h).2,
    fun v h => D.h v (k v h).2, fun v h => D.h' v (k v h).2, fun v h => D.b v (k v h).2, fun v h => D.b' v (k v h).2,
    fun v h => ⟨h1 v, cs_of_fix (D.g v) (D.h v (k v h).2) (D.u v (k v h).2) (h1 v) (k v h).1.1.1.1 (k v h).1.1.1.2⟩,
    fun v h => ⟨h2 v, cs_of_fix (D.g' v).inv (D.h' v (k v h).2) (unram_inv (D.u v (k v h).2)) (h2 v) (k v h).1.1.2.1
      (k v h).1.1.2.2⟩⟩
  choose E hE using fun v => (C4.le_eq (J v)).1.2.1 _ ⟨W v, h1 v, W' v, h2 v, Φ v, hΦ.1 v, rfl⟩
  have dE := fun v => (quot_ent (hE v)).1
  obtain ⟨_, y, -, hy⟩ := (D.ep hn hn J).1
  obtain ⟨x, hx⟩ := ev_lR.1 ((D'.unramified_zetaIntegral_mul_eval_eq_one hn J).and ((ev_lR.2 ⟨y, hy⟩).and
    ((eventually_all_finset e.toFinset).2 fun v _ => (quot_iff.1 (hE v)).2)))
  refine ⟨fun s => ∏ v ∈ e.toFinset, E v s, x, by fun_prop, fun s hs a ha => ?_⟩
  obtain ⟨p, q, r⟩ := hx s hs
  rw [mul_comm]
  refine C4.hp_mod (f := fun v => ((P v).eval (Xs v s))⁻¹) ha (fun v hv => ?_) fun v hv => ?_
  · have := q.2.1 v
    rw [r v hv]; field_simp
  · rw [(k v hv).1.2]
    exact eq_inv_of_mul_eq_one_left (p v hv).1
theorem unfoldingPureTensors_holds : UnfoldingPureTensors := by
  intro K _ _ n μ DP ν π π' φ φ' w w' W W' Φ Φv hn hμ hDP hν hu hu' ⟨φm, hφ, hW, eφ, wc, wN⟩ ⟨φm', hφ', hW', eφ', wc', wN'⟩ hΦ
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hEc⟩ := LocalIntegrandEulerProduct.euler_ex Eu.euler hμ hDN hν
  obtain ⟨z₁, z1, hz₁⟩ := id hu
  obtain ⟨z₂, z2, hz₂⟩ := id hu'
  have Dl := le_adm hn (Main.facEx K n π true hn hu).1 (Main.facEx K n π' false hn hu').1 hW hW' hΦ
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (PhF Φv) := (D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lb, Mb, -, hb⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂
  obtain ⟨L, L0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  refine ⟨c, 1, fun s hs a ha => ?_⟩
  let ρ : G K n → ℂ := fun g => pureTensor₃ Φ (PhF Φv) (lr g) * (ad g : ℂ) ^ s
  have ρc : Continuous ρ := ((Φ.continuous.comp (EqualRankIntegral.inf_cont.comp C2.lr_cont)).mul
    (hb.cont.comp (EqualRankIntegral.fin_cont.comp C2.lr_cont))).mul (ad_cpow_cont s)
  have ρP : IsMirabolicRationalInvariant ρ := fun γ hγ g => by simp only [ρ, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
  have ρN : IsAdelicUnipotentInvariant ρ := fun u h g => by simp only [ρ, C2.lr_N hn u h g, C2.ad_N u h g]
  have fi : ∀ (ψ : G K n → ℂ) (z : ℂ), IsSmoothBoundedCuspidal ψ → z.re = 0 → (∀ (τ : ℝ) g, ψ (scA (aI τ) * g) = Complex.exp (z * τ) * ψ g) →
      ∫⁻ g in DP, ‖ψ g‖ₑ ^ 2 * ‖ρ g‖ₑ ∂μ ≠ ∞ := fun ψ z h z0 hc => by
    obtain ⟨U, Uo, Uf⟩ := h.lev
    obtain ⟨k, C, hJ⟩ := auxiliary_statement_holds₂ (D.jl A2.decay) hn hμ hDP Uo L0 hs
    obtain ⟨B, hB⟩ := h.bd k
    obtain ⟨m, C', -, b⟩ := hten k
    obtain ⟨B', hB'⟩ := D.exists_schwartzSeminormsBounded m Φ
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => ?_)).trans
      (hJ.sq h Uf hB z0 hc (b Φ B' hB').1))
    simp only [ρ]
    rw [enorm_mul, ← ofReal_norm (((ad g : ℝ) : ℂ) ^ s), norm_cpow_ad, mul_assoc]
  obtain ⟨-, hI, heq⟩ := C2.chain K n (χb K true) μ DP DN φ φ' (fun g => ‖ρ g‖ₑ) (fun g => ‖ρ g‖ₑ) ρ hn (L2.ps_χb true)
    hμ hDP hDN hφ.cont hφ'.cont (pInv_of_SC hφ) (pInv_of_SC hφ') (.inl (C2.mirabolicCuspidal_of_cusp (L2.ps_χb _) hφ.toCu)) ρc.enorm.measurable
    ρc.enorm.measurable ρc.measurable (fun γ h g => congrArg enorm (ρP γ h g)) (fun γ h g => congrArg enorm (ρP γ h g)) ρP
    (fun γ h g => congrArg enorm (ρN γ h g)) (fun γ h g => congrArg enorm (ρN γ h g)) ρN (fun g => (sq _).le)
    (fi φ z₁ hφ z1 (hz₁ φ φm)) (fi φ' z₂ hφ' z2 (hz₂ φ' φm'))
  have key : (fun g => PartialWhittakerCoefficient (χb K true) 1 φ g * PartialWhittakerCoefficient (χb K true)⁻¹ 1 φ' g * ρ g) = pW (zI w w' Φ s) (LocalRankinSelbergIntegrand W W' Φv s) := by
    funext g
    have := Dl.global_integrand_eq_pureTensor_equalRank w w' (fun x => Φ (eI x)) s g
    rw [← L2.χb_not, Bool.not_true, eφ, eφ']
    simp only [ρ, pureTensor₃, inf_lr]
    refine this.trans (congrArg (fun f => pW f _ g) (funext fun x => ?_))
    simp only [zI, eI, mul_assoc]
  rw [key] at hI heq
  refine heq.trans (Dl.euler' hEc s (fun _ => ⟨(wc.mul wc').mul ((Φ.continuous.comp continuous_archimedeanLastRow).mul
    ((ad_cpow_cont s).comp (continuous_id.prodMk continuous_const))), fun u h x => ?_⟩) hI a ha)
  show w (u * x) * w' (u * x) * (Φ (eI (u * x)) * (adI (u * x) : ℂ) ^ s) = w x * w' x * (Φ (eI x) * (adI x : ℂ) ^ s)
  rw [wN u h, wN' u h, archimedeanLastRow_unipotent_mul h x hn, LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul h]
  linear_combination (w x * w' x * (Φ (eI x) * (adI x : ℂ) ^ s)) * LocalIntegrandEulerProduct.archimedeanCharacter_true_mul_false u
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightTranslate_pureTensor (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (g : G K n) :
    SymplecticTransfer.rt g (pW w W) = pW (rtO g.1 w) fun v => SymplecticTransfer.rt (cp v g.2) (W v) := funext fun h => by
  simp only [SymplecticTransfer.rt, pW, rtO, Prod.fst_mul, Prod.snd_mul, map_mul]
theorem adm_rightTranslate {b} {π : Cusp K (Fin n)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : Adm b π W) (a : GF K n) :
    Adm b π fun v => SymplecticTransfer.rt (cp v a) (W v) := by
  refine ⟨fun v => RankinSelbergTheory.rightTranslate_mem_whittakerModel (h.1 v) _, (h.2.and (eventually_localComponent_mem_integral₂ a)).mono fun v c => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := c
  refine ⟨?_, fun k hk g => ?_⟩
  · simp only [SymplecticTransfer.rt, one_mul]
    have := h2 _ h3 1
    rw [one_mul] at this
    exact this.trans h1
  · simp only [SymplecticTransfer.rt]
    rw [mul_assoc, h2 _ (mul_mem hk h3), h2 _ h3]
theorem whittaker_rightTranslate₂ (χ) (k : ℕ) (g : G K n) (φ : G K n → ℂ) : PartialWhittakerCoefficient χ k (SymplecticTransfer.rt g φ) = SymplecticTransfer.rt g (PartialWhittakerCoefficient χ k φ) := funext fun h => by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
theorem pure_rightTranslate {b} {π : Cusp K (Fin n)} {ψ w W} (h : Pure b π ψ w W) (g : G K n) :
    Pure b π (SymplecticTransfer.rt g ψ) (rtO g.1 w) fun v => SymplecticTransfer.rt (cp v g.2) (W v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := (SimpleTraceFormula.soft K n).lgI
  refine ⟨π.rinv _ _ h1, RankinSelbergTheory.L2.smoothCuspidal_rightTranslate h2 g, adm_rightTranslate h3 _, ?_, h5.comp (continuous_mul_const _), fun u hu x => ?_⟩
  · rw [whittaker_rightTranslate₂, h4, rightTranslate_pureTensor]
  · simp only [rtO, mul_assoc, h6 u hu]
theorem test_of {υ : ArchimedeanGL₃ K n → ℂ} (h : SmI υ) : ∃ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a ∧ ∀ x, a (rI x) = υ x := by
  obtain ⟨hs, Φ, hΦ, e⟩ := h
  let L : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n →ₗ[ℝ] (RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ) :=
    { toFun := fun M => (fun w i j => M.1 w i j, fun w i j => M.2 w i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨fun M => Φ (fun w i j => M.1 w i j, fun w i j => M.2 w i j),
    ⟨hΦ.comp (LinearMap.toContinuousLinearMap L).contDiff, ?_⟩, fun x => (e x).symm⟩
  have : (fun g => (fun M : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n => Φ (fun w i j => M.1 w i j, fun w i j => M.2 w i j))
      ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r g)) = υ := funext fun x => (e x).symm
  rw [this]; exact hs
section cv
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n → ℂ}
theorem continuous_archimedeanConv (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {w : ArchimedeanGL₃ K n → ℂ} (hw : Continuous w) :
    Continuous (cvO ν a w) := by
  have := (SimpleTraceFormula.soft K n).lgI
  have c := continuous_parametric_integral_of_continuous (μ := ν) (f := fun h x => a (rI x) * w (h * x))
    (s := tsupport fun x : ArchimedeanGL₃ K n => a (rI x))
    (by
      refine ((RankinSelbergTheory.S1.tcc t).comp continuous_snd).mul (hw.comp (continuous_fst.mul continuous_snd))) (RankinSelbergTheory.S1.tcs t)
  convert c using 2 with h
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  simp [image_eq_zero_of_notMem_tsupport hx]
theorem isUnipotentEquivariant_archimedeanConv {b} (w : ArchimedeanGL₃ K n → ℂ) (hw : IsUnipotentEquivariant₂ b w) : IsUnipotentEquivariant₂ b (cvO ν a w) := fun u hu g => by
  simp only [cvO, mul_assoc, hw u hu, mul_left_comm _ (cb b u), integral_const_mul]
theorem pure_archimedeanConv (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {b} {π : Cusp K (Fin n)} (hu : π.Unitary) {ψ w W}
    (h : Pure b π ψ w W) : Pure b π (lift (cvO ν a) ψ) (cvO ν a w) W := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have g := RankinSelbergTheory.S1.goodOp_convolution (ν := ν) t
  exact ⟨g.mem π hu _ h1 h2, g.sc _ h2, h3, by rw [g.wk _ _ _ (RankinSelbergTheory.RootExchange₂.ps_b b) h2, h4, RankinSelbergTheory.RankinSelbergArchimedeanGL2.lift_pureWhittaker g],
    continuous_archimedeanConv t h5, isUnipotentEquivariant_archimedeanConv _ h6⟩
end cv
end DedekindConjecture.pureTensorSpan
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N in
theorem dense_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
    {𝒩 : Set (Subgroup H)} {σ P : Submodule ℂ (H → ℂ)} (hσ : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (le : P ≤ σ) (hP : IsRightInvariantSpace P) (ne : P ≠ ⊥) {φ} (hφ : φ ∈ σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ₁ ∈ P, (eLpNorm (φ - φ₁) 2 (μ.restrict D)).toReal ≤ ε := by
  have c := hσ.1
  set Q := back c (fwd c P) with hQ
  have ci := back_closed c hD (fwd_ci c hD hP)
  have PQ : P ≤ Q := fun ψ hψ => (mem_back c ⟨ψ, le hψ⟩).2 (Submodule.le_topologicalClosure _ ⟨⟨ψ, le hψ⟩, hψ, rfl⟩)
  have e : Q = σ := (hσ.2.2 Q (back_le c _) ci).resolve_left fun h => ne (le_bot_iff.1 (h ▸ PQ))
  have m : jH c ⟨φ, hφ⟩ ∈ fwd c P := (mem_back c ⟨φ, hφ⟩).1 (show φ ∈ Q by rw [e]; exact hφ)
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε hε
  refine ⟨ψ.1, hψ, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding] at d
  exact d.le
theorem lc_sum {Y X : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Y)
    [IsFiniteMeasureOnCompacts m] (F : Y → X → ℂ) (hF : IsLocallyConstant F) {C : Set Y} (hC : IsCompact C)
    (h0 : ∀ y ∉ C, F y = 0) : ∃ (R : Finset (X → ℂ)) (c : (X → ℂ) → ℂ), (∀ f ∈ R, ∃ y, F y = f) ∧
      ∀ x, ∫ y, F y x ∂m = ∑ f ∈ R, c f * f x := by
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun y => F ⁻¹' {F y}) (fun y => hF _) (fun y _ => mem_iUnion.2 ⟨y, rfl⟩)
  let V := (T.image F).erase 0
  have hV : ∀ y, F y ≠ 0 → F y ∈ V := fun y hy => by
    have yC : y ∈ C := by_contra fun h => hy (h0 y h)
    obtain ⟨t, ht, e⟩ := mem_iUnion₂.1 (hT yC)
    refine Finset.mem_erase.2 ⟨hy, Finset.mem_image.2 ⟨t, ht, ?_⟩⟩
    exact (show F y = F t from e).symm
  have hms : ∀ f, MeasurableSet (F ⁻¹' {f}) := fun f => (hF _).measurableSet
  have hm : ∀ f ∈ V, m (F ⁻¹' {f}) < ⊤ := fun f hf => by
    refine (measure_mono fun y hy => ?_).trans_lt hC.measure_lt_top
    by_contra h
    have : f = 0 := (show F y = f from hy).symm.trans (h0 y h)
    exact (Finset.mem_erase.1 hf).1 this
  refine ⟨V, fun f => (m.real (F ⁻¹' {f}) : ℂ), fun f hf => ?_, fun x => ?_⟩
  · obtain ⟨t, -, e⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hf).2
    exact ⟨t, e⟩
  have e : (fun y => F y x) = fun y => ∑ f ∈ V, (F ⁻¹' {f}).indicator (fun _ => f x) y := funext fun y => by
    by_cases h : F y = 0
    · rw [h, Finset.sum_eq_zero]
      · rfl
      · intro f hf
        have : y ∉ F ⁻¹' {f} := fun hy => (Finset.mem_erase.1 hf).1 ((show F y = f from hy).symm.trans h)
        exact indicator_of_notMem this _
    · rw [Finset.sum_eq_single (F y)]
      · rw [indicator_of_mem (show y ∈ F ⁻¹' {F y} from rfl)]
      · intro f _ hf
        have : y ∉ F ⁻¹' {f} := fun hy => hf (show F y = f from hy).symm
        exact indicator_of_notMem this _
      · exact fun hn => (hn (hV y h)).elim
  rw [e, integral_finsetSum _ fun f hf => ?_]
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [integral_indicator_const _ (hms f), Complex.real_smul]
  · exact (integrable_indicator_iff (hms f)).2 (integrableOn_const (hm f hf).ne)
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
theorem prod_int {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B]
    [MeasurableSpace B] [LG B] (ν : Measure A) [ν.IsHaarMeasure] (m : Measure B) [m.IsHaarMeasure]
    [M : MeasurableSpace (A × B)] [BorelSpace (A × B)] (μ : Measure (A × B)) [μ.IsHaarMeasure] :
    ∃ k : ℂ, ∀ f : A × B → ℂ, Continuous f → HasCompactSupport f → ∫ x, f x ∂μ = k * ∫ y, ∫ x, f (x, y) ∂ν ∂m := by
  have h : M = Prod.instMeasurableSpace := by
    rw [@BorelSpace.measurable_eq (A × B) _ M _, @BorelSpace.measurable_eq (A × B) _ Prod.instMeasurableSpace _]
  subst h
  refine ⟨(Measure.haarScalarFactor μ (ν.prod m) : ℝ), fun f c s => ?_⟩
  refine (congrArg (fun q => ∫ x, f x ∂q) (Measure.isMulLeftInvariant_eq_smul μ (ν.prod m))).trans ?_
  rw [integral_smul_nnreal_measure, integral_prod_symm _ (c.integrable_of_hasCompactSupport s)]
  simp [NNReal.smul_def]
theorem hasCompactSupport_prod_mul_mul {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {a : A → ℂ} {b : B → ℂ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) (f : A × B → ℂ) :
    HasCompactSupport fun x : A × B => a x.1 * b x.2 * f x := by
  refine HasCompactSupport.intro (ha.isCompact.prod hb.isCompact) fun x hx => ?_
  by_cases h1 : x.1 ∈ tsupport a
  · have h2 : x.2 ∉ tsupport b := fun h2 => hx ⟨h1, h2⟩
    simp [image_eq_zero_of_notMem_tsupport h2]
  · simp [image_eq_zero_of_notMem_tsupport h1]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isLocallyConstant_rightTranslate {ψ : G K n → ℂ} (h : IsSmoothBoundedCuspidal ψ) : IsLocallyConstant fun y : GF K n => SymplecticTransfer.rt ((1, y) : G K n) ψ := by
  obtain ⟨U, hU, hf⟩ := h.lev
  have := (SimpleTraceFormula.soft K n).lgF
  refine (IsLocallyConstant.iff_exists_open _).2 fun y₀ => ⟨{y | y₀⁻¹ * y ∈ U}, hU.preimage (continuous_const.mul continuous_id),
    by simp [U.one_mem], fun y hy => funext fun g => ?_⟩
  have := hf _ hy (g * ((1, y₀) : G K n))
  simp only [SymplecticTransfer.rt]
  rw [← this, mul_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)
theorem csup {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (hυ : HasCompactSupport υ) (hu : HasCompactSupport u) (f : G K n → ℂ) :
    HasCompactSupport fun x : G K n => υ x.1 * u x.2 * f x :=
  have := (SimpleTraceFormula.soft K n).lgI.toT2Space
  have := (SimpleTraceFormula.soft K n).lgF.toT2Space
  hasCompactSupport_prod_mul_mul hυ hu f
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
theorem integral_product_translate_mem_submodule {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B]
    [MeasurableSpace B] [LG B] (ν : Measure A) [ν.IsHaarMeasure] (m : Measure B) [m.IsHaarMeasure]
    [M : MeasurableSpace (A × B)] [BorelSpace (A × B)] (μ : Measure (A × B)) [μ.IsHaarMeasure] {a : A → ℂ} {u : B → ℂ}
    {ψ : A × B → ℂ} (ac : Continuous a) (as : HasCompactSupport a) (hu : IsLocallyConstantCompactSupport₂ u) (hψ : Continuous ψ)
    (T : B → A × B → ℂ) (hT : ∀ y g, T y g = ∫ x, a x * ψ (g * (x, y)) ∂ν) (hl : IsLocallyConstant T)
    (P : Submodule ℂ (A × B → ℂ)) (hP : ∀ y, T y ∈ P) :
    (fun g => ∫ x, a x.1 * u x.2 * ψ (g * x) ∂μ) ∈ P := by
  obtain ⟨k, hk⟩ := prod_int ν m μ
  let F : B → A × B → ℂ := fun y => u y • T y
  have hloc : IsLocallyConstant F := hu.1.comp₂ hl fun c f => c • f
  obtain ⟨R, cf, hR, e⟩ := lc_sum m F hloc hu.2.isCompact fun y hy => by
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have key : (fun g => ∫ x, a x.1 * u x.2 * ψ (g * x) ∂μ) = k • ∑ f ∈ R, cf f • f := funext fun g => by
    have c1 : Continuous fun x : A × B => a x.1 * u x.2 * ψ (g * x) :=
      ((ac.comp continuous_fst).mul (hu.1.continuous.comp continuous_snd)).mul
        (hψ.comp (continuous_const.mul continuous_id))
    rw [hk _ c1 (hasCompactSupport_prod_mul_mul as hu.2 _)]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    rw [← e g]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [F, Pi.smul_apply, smul_eq_mul, hT]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  rw [key]
  refine P.smul_mem _ (P.sum_mem fun f hf' => P.smul_mem _ ?_)
  obtain ⟨y, rfl⟩ := hR f hf'
  exact P.smul_mem _ (hP y)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem Rf_tf_mem_span_pure {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)} (hu : π.Unitary) {b} {υ : ArchimedeanGL₃ K n → ℂ}
    {u : GF K n → ℂ} (hυ : SmI υ) (hf : IsLocallyConstantCompactSupport₂ u) {ψ w W} (h : Pure b π ψ w W) :
    RightConvolution₄ μ (tf υ u) ψ ∈ Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W} := by
  have hs := SimpleTraceFormula.soft K n
  have l1 : LG (ArchimedeanGL₃ K n) := hs.lgI
  let _ : MeasurableSpace (GF K n) := borel _
  have l2 : LG (GF K n) := hs.lgF
  obtain ⟨a, t, ea⟩ := test_of hυ
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  let m : Measure (GF K n) := Measure.haar
  exact integral_product_translate_mem_submodule ν m μ (hs.smoothInverse υ hυ).1 hυ.1 hf h.2.1.cont (fun y => lift (cvO ν a) (SymplecticTransfer.rt ((1, y) : G K n) ψ))
    (fun y g => by
      rw [RankinSelbergTheory.S1.lift_convolution]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [SymplecticTransfer.rt, ea]
      rw [mul_assoc g, show (((x, 1) : G K n) * (1, y)) = (x, y) from Prod.ext (by simp) (by simp)])
    ((isLocallyConstant_rightTranslate h.2.1).comp (lift (cvO ν a))) _
    fun y => Submodule.subset_span ⟨_, _, pure_archimedeanConv t hu (pure_rightTranslate h _)⟩
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp RP CP)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG Gam AdelicUnipotentRadicals Triv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightConvolution_add₂ {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (hυ : SmI υ) (hf : IsLocallyConstantCompactSupport₂ u)
    {f f' : G K n → ℂ} (c : Continuous f) (c' : Continuous f') :
    RightConvolution₄ μ (tf υ u) (f + f') = RightConvolution₄ μ (tf υ u) f + RightConvolution₄ μ (tf υ u) f' := funext fun g => by
  have hs := SimpleTraceFormula.soft K n
  have := hs.lgA
  have := hs.lgI
  have := hs.lgF
  have hc := (hs.smoothInverse υ hυ).1
  have int : ∀ f : G K n → ℂ, Continuous f → Integrable (fun x => tf υ u x * f (g * x)) μ := fun f c =>
    (((hc.comp continuous_fst).mul (hf.1.continuous.comp continuous_snd)).mul
      (c.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (csup hυ.1 hf.2 _)
  simp only [RightConvolution₄, Pi.add_apply, mul_add]
  exact integral_add (int f c) (int f' c')
theorem ex_pure (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) (b) : ∃ φ w W, Pure b π φ w W ∧ φ ≠ 0 := by
  obtain ⟨-, si, w, wc, w1, wn, fac⟩ := RankinSelbergTheory.Main.facEx K n π b hn hu
  obtain ⟨W, a, h1⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := b) (π := π) fun v => by
    cases b
    · exact RankinSelbergTheory.C4.ψf v ▸ (RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v).inv
    · exact RankinSelbergTheory.C4.ψt v ▸ RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v
  obtain ⟨φ, m, s, e⟩ := fac π hu si W a
  refine ⟨φ, w, W, ⟨m, s, a, e, wc, wn⟩, fun e0 => ?_⟩
  have := congrFun e ((1, 1) : G K n)
  rw [RankinSelbergTheory.RankinSelbergArchimedeanGL2.pW_inl_of_apply_one w h1, w1, e0] at this
  simp [RankinSelbergTheory.PartialWhittakerCoefficient] at this
end pureTensorSpan
open pureTensorSpan in
theorem smoothedPureTensorsDense_holds : SmoothedPureTensorsDense := fun K _ _ n c μ D π b υ u h0 ht hυ hu φ hφ ε hε => by
  obtain ⟨hn, hc, hμ, hD⟩ := h0
  have hs := SimpleTraceFormula.soft K n
  have := hs.lgA
  have := hs.cnt c
  have := hs.uhA μ hμ
  have br := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  have rep : SymplecticTransfer.CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D π.1 := (br.1 _).2 ⟨π, rfl, ht⟩
  have un := br.2.1 π ht
  set P := Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W} with hP
  have le : P ≤ π.1 := Submodule.span_le.2 fun ψ ⟨w, W, h⟩ => h.1
  have rP : SymplecticTransfer.IsRightInvariantSpace P := fun g f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => obtain ⟨w, W, h⟩ := h; exact Submodule.subset_span ⟨_, _, pure_rightTranslate h g⟩
    | zero => exact P.zero_mem
    | add x y _ _ a b => exact P.add_mem a b
    | smul t x _ a => exact P.smul_mem t a
  have ne : P ≠ ⊥ := by
    obtain ⟨φ₀, w, W, h, z⟩ := ex_pure hn un b
    exact fun e => z ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.subset_span ⟨w, W, h⟩))
  obtain ⟨φ₁, m, d⟩ := dense_of rep hD le rP ne hφ hε
  refine ⟨φ₁, le m, d, ?_⟩
  have key : ∀ f ∈ P, Continuous f ∧ RightConvolution₄ μ (tf υ u) f ∈ P := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => obtain ⟨w, W, h⟩ := h; exact ⟨h.2.1.cont, Rf_tf_mem_span_pure hμ un hυ hu h⟩
    | zero =>
      have e : RightConvolution₄ μ (tf υ u) 0 = 0 := funext fun g => by simp [RightConvolution₄]
      exact ⟨continuous_const, by rw [e]; exact P.zero_mem⟩
    | add x y _ _ a b => exact ⟨a.1.add b.1, rightConvolution_add₂ hμ hυ hu a.1 b.1 ▸ P.add_mem a.2 b.2⟩
    | smul t x _ a =>
      refine ⟨a.1.const_smul t, ?_⟩
      have e : RightConvolution₄ μ (tf υ u) (t • x) = t • RightConvolution₄ μ (tf υ u) x := funext fun g => by
        simp only [RightConvolution₄, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul]
      exact e ▸ P.smul_mem t a.2
  exact (key _ m).2
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
theorem uni {u : ArchimedeanGL₃ K n} (hu : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u) : SymplecticTransfer.UniT (LocalHarmonicAnalysis.FlathNumberField.jG ((u, 1) : G K n)) := fun a b l =>
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (hu.1 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]))
    (fun w => (hu.2 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]))
    ((SymplecticTransfer.UniT.one a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
def e (w : RP K) (g : RealGeneralLinearGroup n) : ArchimedeanGL₃ K n := (AutomorphicRepresentationsGL.jR w g).1
theorem e_mul (w : RP K) (a b : RealGeneralLinearGroup n) : e w (a * b) = e w a * e w b := by simp [e]
theorem eq_e (h : One w) (x : ArchimedeanGL₃ K n) : e w (x.1 w) = x :=
  Prod.ext (funext fun v => by
    obtain rfl := h.1 v
    simp [e, RankinSelbergTheory.H.R.jR_apply₂]) (funext fun v => (h.2.false v).elim)
theorem e_cont (h : One w) : Continuous (e w : RealGeneralLinearGroup n → ArchimedeanGL₃ K n) := by
  have : (e w : RealGeneralLinearGroup n → ArchimedeanGL₃ K n) = fun g : RealGeneralLinearGroup n => ((Pi.mulSingle w g, 1) : ArchimedeanGL₃ K n) := rfl
  rw [this]
  refine Continuous.prodMk (continuous_pi fun v => ?_) continuous_const
  obtain rfl := h.1 v
  simp only [Pi.mulSingle_eq_same]
  exact continuous_id
theorem e_N (h : One w) {u : RealGeneralLinearGroup n} (hu : SymplecticTransfer.UniT u) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular (e w u : ArchimedeanGL₃ K n) :=
  ⟨fun v => by
    obtain rfl := h.1 v
    simpa [e, RankinSelbergTheory.H.R.jR_apply₂] using hu, fun v => (h.2.false v).elim⟩
theorem archimedeanAbsDet_embedding (g : RealGeneralLinearGroup n) : adI (e w g : ArchimedeanGL₃ K n) = ‖g.val.det‖ := RankinSelbergTheory.H.R.ad_jR_eq_norm_det w g
theorem transfer (hO : One w) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {H : ArchimedeanGL₃ K n → ℂ} (hc : Continuous H)
    (hN : ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g)
    (hi : Integrable (fun g : RealGeneralLinearGroup n => H (e w g)) (ArchimedeanWhittakerTheory.GodementSections.νS ℝ n)) : Integrable H ν := by
  obtain ⟨c, hc'⟩ := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.asmMe ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds K n ν hν
  have key := (hc' (fun _ g => H (e w g)) (fun _ _ => 1)
    (fun v => ⟨hc.comp (e_cont hO), fun u hu g => by rw [e_mul, hN _ (e_N hO hu)]⟩)
    (fun v => (hO.2.false v).elim)).2 (fun v => hi) (fun v => (hO.2.false v).elim)
  have : Subsingleton (RP K) := ⟨fun a b => (hO.1 a).trans (hO.1 b).symm⟩
  refine key.congr (.of_forall fun x => ?_)
  show (∏ v, H (e w (x.1 v))) * ∏ v, (1 : ℂ) = H x
  rw [Fintype.prod_subsingleton _ w, eq_e hO]
  simp
end DedekindConjecture.PureTensorZetaConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
def Hab (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) (a b : ℝ) (h : ArchimedeanGL₃ K n) : ℝ :=
  ‖W h‖ * ‖W' h‖ * ‖Φ (RankinSelbergTheory.inf (lr (K := K) (h, 1)))‖ * (adI h ^ a + adI h ^ b)
theorem inf_lr_cont : Continuous fun h : ArchimedeanGL₃ K n => RankinSelbergTheory.inf (lr (K := K) (h, 1)) :=
  RankinSelbergTheory.EqualRankIntegral.inf_cont.comp (RankinSelbergTheory.C2.lr_cont.comp (continuous_id.prodMk continuous_const))
theorem Hab_nn (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) (a b : ℝ) (h : ArchimedeanGL₃ K n) : 0 ≤ Hab W W' Φ a b h := by
  have := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h
  unfold Hab; positivity
theorem Hab_cont {W W' : ArchimedeanGL₃ K n → ℂ} {Φ : ArchimedeanRowVector K (Fin n) → ℂ} {a b : ℝ} (cW : Continuous W) (cW' : Continuous W')
    (cΦ : Continuous Φ) : Continuous (Hab W W' Φ a b) :=
  ((cW.norm.mul cW'.norm).mul (cΦ.comp inf_lr_cont).norm).mul
    ((RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun x => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne').add
      (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun x => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'))
theorem Hab_N (hn : 0 < n) {W W' : ArchimedeanGL₃ K n → ℂ} {Φ : ArchimedeanRowVector K (Fin n) → ℂ} {a b : ℝ} (nW : IsUnipotentEquivariant₂ true W) (nW' : IsUnipotentEquivariant₂ false W')
    (u : ArchimedeanGL₃ K n) (hu : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : Hab W W' Φ a b (u * g) = Hab W W' Φ a b g := by
  have e1 : lr (K := K) (u * g, 1) = lr (K := K) (g, 1) := by
    have := RankinSelbergTheory.C2.lr_N (F := K) hn ((u, 1) : G K n) (uni hu) (g, 1)
    simpa using this
  simp only [Hab, nW u hu, nW' u hu, norm_mul, ArchimedeanWhittakerTheory.Jac.norm_unipotentCharacter, one_mul, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu, e1]
theorem last_row (hn : 0 < n) (k : RealGeneralLinearGroup n) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) :
    ∃ j, 1 / (n : ℝ) ≤ |k.val ⟨n - 1, by omega⟩ j| := by
  set l : Fin n := ⟨n - 1, by omega⟩
  have h1 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  have h2 : ∑ j, k.val l j ^ 2 = 1 := by
    have := congr_fun (congr_fun h1 l) l
    simpa [Matrix.mul_apply, sq] using this
  by_contra hall
  push Not at hall
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨l⟩
  have h3 : ∑ j, k.val l j ^ 2 < ∑ j : Fin n, (1 / (n : ℝ)) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (hall j) (abs_nonneg _) two_ne_zero
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : ∑ j : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [h2, h4, lt_div_iff₀ n0] at h3
  linarith
theorem norm_lr (hn : 0 < n) (hO : One w) (t : Fin n → ℝ) (k : RealGeneralLinearGroup n) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) :
    Real.exp (t ⟨n - 1, by omega⟩) / n ≤ ‖RankinSelbergTheory.inf (lr (K := K) (e w (tor t * k), 1))‖ := by
  obtain ⟨j, hj⟩ := last_row hn k hk
  set v := RankinSelbergTheory.inf (lr (K := K) (e w (tor t * k), 1)) with hv
  have e1 : (v j).1 w = (tor t * k).val ⟨n - 1, by omega⟩ j := by
    show (lr ((e w (tor t * k), 1) : G K n) j).1.1 w = _
    rw [RankinSelbergTheory.H.R.lr_w w hn]
    simp [e, RankinSelbergTheory.H.R.jR_apply₂]
  have e2 : (tor t * k).val ⟨n - 1, by omega⟩ j = Real.exp (t ⟨n - 1, by omega⟩) * k.val ⟨n - 1, by omega⟩ j := by
    show (diagonal (fun i => Real.exp (t i)) * k.val) _ j = _
    rw [diagonal_mul]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.exp (t ⟨n - 1, by omega⟩) / n = Real.exp (t ⟨n - 1, by omega⟩) * (1 / n) := by ring
    _ ≤ Real.exp (t ⟨n - 1, by omega⟩) * |k.val ⟨n - 1, by omega⟩ j| := by gcongr
    _ = ‖(v j).1 w‖ := by rw [e1, e2, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖(v j).1‖ := norm_le_pi_norm _ w
    _ ≤ ‖v j‖ := norm_fst_le _
    _ ≤ ‖v‖ := norm_le_pi_norm v j
theorem schwartz_polynomial_decay_bound (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ M * ‖Φ x‖ ≤ C := by
  refine ⟨2 ^ M * (Finset.Iic (M, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0)) le_rfl le_rfl Φ x
  simpa using this
theorem norm_det_torus_mul_orthogonal (t : Fin n → ℝ) (k : RealGeneralLinearGroup n) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) :
    ‖(tor t * k).val.det‖ = Real.exp (∑ i, t i) := by
  have h := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := ℝ) (n := n) ⟨k, hk⟩
  have h' : ‖k.val.det‖ = 1 := by simpa using congrArg NNReal.toReal h
  rw [Units.val_mul, det_mul, norm_mul, h', mul_one]
  show ‖(diagonal fun i => Real.exp (t i)).det‖ = _
  rw [det_diagonal, ← Real.exp_sum, Real.norm_of_nonneg (Real.exp_pos _).le]
end DedekindConjecture.PureTensorZetaConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
def GaussianDecayMajorant (ε : ℝ) (N M : ℕ) (a b : ℝ) (t : Fin n → ℝ) : ℝ := gau ε N t ^ 2 *
  (1 + ∑ i with i.val + 1 = n, Real.exp (t i)) ^ (-(M : ℝ)) * (Real.exp (a * ∑ i, t i) + Real.exp (b * ∑ i, t i))
theorem sum_last (hn : 0 < n) (t : Fin n → ℝ) :
    ∑ i with i.val + 1 = n, Real.exp (t i) = Real.exp (t ⟨n - 1, by omega⟩) := by
  rw [Finset.sum_filter, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp; omega
  · intro b _ hb
    have : ¬ (b.val + 1 = n) := fun e => hb (Fin.ext (by simp; omega))
    simp [this]
  · simp
theorem phi_le (hn : 0 < n) (hO : One w) (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) {C₃ : ℝ} {M : ℕ}
    (h₃ : ∀ x, (1 + ‖x‖) ^ M * ‖Φ x‖ ≤ C₃) (t : Fin n → ℝ) (k : RealGeneralLinearGroup n) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) :
    ‖Φ (RankinSelbergTheory.inf (lr (K := K) (e w (tor t * k), 1)))‖ ≤
      (n : ℝ) ^ M * C₃ * (1 + ∑ i with i.val + 1 = n, Real.exp (t i)) ^ (-(M : ℝ)) := by
  have hv := norm_lr (K := K) hn hO t k hk
  set v := RankinSelbergTheory.inf (lr (K := K) (e w (tor t * k), 1))
  rw [sum_last hn]
  set L := Real.exp (t ⟨n - 1, by omega⟩) with hL
  have L0 : 0 < L := Real.exp_pos _
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hb : 1 + L ≤ n * (1 + ‖v‖) := by
    have : L ≤ n * ‖v‖ := (div_le_iff₀' n0).1 hv
    nlinarith
  have key : (1 + L) ^ M * ‖Φ v‖ ≤ (n : ℝ) ^ M * C₃ := calc
    _ ≤ (n * (1 + ‖v‖)) ^ M * ‖Φ v‖ := by gcongr
    _ = (n : ℝ) ^ M * ((1 + ‖v‖) ^ M * ‖Φ v‖) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact h₃ v
  have p : 0 < (1 + L) ^ M := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ p]
  linarith
theorem ad_pow (t : Fin n → ℝ) (k : RealGeneralLinearGroup n) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (a : ℝ) :
    adI (e w (tor t * k) : ArchimedeanGL₃ K n) ^ a = Real.exp (a * ∑ i, t i) := by
  rw [archimedeanAbsDet_embedding, norm_det_torus_mul_orthogonal t k hk, ← Real.exp_mul, mul_comm]
theorem Hab_le (hn : 0 < n) (hO : One w) {W W' : ArchimedeanGL₃ K n → ℂ} (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (a b : ℝ) {ε : ℝ} (N M : ℕ)
    (hε : 0 < ε) (gW : HasSharpGauge₂ w W) (gW' : HasSharpGauge₂ w W') : ∃ C : ℝ, ∀ t, ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n),
      Hab W W' Φ a b (e w (tor t * k)) ≤ C * GaussianDecayMajorant ε N M a b t := by
  obtain ⟨C₁, h₁⟩ := gW ε hε N
  obtain ⟨C₂, h₂⟩ := gW' ε hε N
  obtain ⟨C₃, c₃, h₃⟩ := schwartz_polynomial_decay_bound Φ M
  refine ⟨C₁ * C₂ * ((n : ℝ) ^ M * C₃), fun t k hk => ?_⟩
  have a₁ : ‖W (e w (tor t * k))‖ ≤ _ := h₁ t k hk
  have a₂ : ‖W' (e w (tor t * k))‖ ≤ _ := h₂ t k hk
  have a₃ := phi_le hn hO Φ h₃ t k hk
  have p₁ := (norm_nonneg _).trans a₁
  have p₂ := (norm_nonneg _).trans a₂
  have p₃ := (norm_nonneg _).trans a₃
  have E0 : 0 ≤ Real.exp (a * ∑ i, t i) + Real.exp (b * ∑ i, t i) := by positivity
  rw [Hab, ad_pow t k hk, ad_pow t k hk, GaussianDecayMajorant]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul a₁ a₂ (norm_nonneg _) p₁) a₃ (norm_nonneg _)
    (mul_nonneg p₁ p₂)) E0).trans (le_of_eq ?_)
  ring
theorem Dt_coe_eq_tor (t : Fin n → ℝ) : (ArchimedeanWhittakerTheory.GodementSections.G1.ExpDiagonalMatrix t : RealGeneralLinearGroup n) = tor t := Units.ext (by
  show diagonal _ = diagonal _
  simp)
theorem Dn_eq (t : Fin n → ℝ) : ArchimedeanWhittakerTheory.GodementSections.G4.SolvableMeasureDensity ℝ n t =
    ENNReal.ofReal (Real.exp (-2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * t i)) := by
  simp [ArchimedeanWhittakerTheory.GodementSections.G4.SolvableMeasureDensity, AutomorphicRepresentationsGL.rhoB, LocalHarmonicAnalysis.Lr.dk]
theorem int_νS (hn : 0 < n) (hO : One w) {W W' : ArchimedeanGL₃ K n → ℂ} (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (a b : ℝ) {ε : ℝ} (N M : ℕ)
    (hε : 0 < ε) (cW : Continuous W) (cW' : Continuous W') (gW : HasSharpGauge₂ w W) (gW' : HasSharpGauge₂ w W')
    (hI : Integrable fun x : Fin n → ℝ => gau ε N x ^ 2 * Real.exp (-2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i) *
      (1 + ∑ i with i.val + 1 = n, Real.exp (x i)) ^ (-(M : ℝ)) * (Real.exp (a * ∑ i, x i) + Real.exp (b * ∑ i, x i))) :
    Integrable (fun g : RealGeneralLinearGroup n => ((Hab W W' Φ a b (e w g) : ℝ) : ℂ)) (ArchimedeanWhittakerTheory.GodementSections.νS ℝ n) := by
  obtain ⟨C, hC⟩ := Hab_le hn hO Φ a b N M hε gW gW'
  have c : Continuous fun g : RealGeneralLinearGroup n => ((Hab W W' Φ a b (e w g) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Hab_cont cW cW' Φ.continuous).comp (e_cont hO))
  refine ⟨c.aestronglyMeasurable, ?_⟩
  show ∫⁻ g, ‖((Hab W W' Φ a b (e w g) : ℝ) : ℂ)‖ₑ ∂ArchimedeanWhittakerTheory.GodementSections.νS ℝ n < ∞
  rw [ArchimedeanWhittakerTheory.GodementSections.G4.lint_νS c.enorm.measurable]
  set m := LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) Set.univ with hm'
  have mt : m ≠ ∞ := by
    have := LocalHarmonicAnalysis.Lr.A.hmK (𝕜 := ℝ) (n := n)
    exact (isCompact_univ.measure_lt_top).ne
  have hI' := (hI.const_mul C).lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) (lt_of_eq_of_lt (lintegral_mul_const' _ _ mt) (ENNReal.mul_lt_top hI' mt.lt_top))
  have inner : ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖((Hab W W' Φ a b (e w (ArchimedeanWhittakerTheory.GodementSections.G1.ExpDiagonalMatrix t * k.1)) : ℝ) : ℂ)‖ₑ ∂LocalHarmonicAnalysis.Lr.hm _ ≤
      ENNReal.ofReal (C * GaussianDecayMajorant ε N M a b t) * m := calc
    _ ≤ ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (C * GaussianDecayMajorant ε N M a b t) ∂LocalHarmonicAnalysis.Lr.hm _ := lintegral_mono fun k => by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Hab_nn _ _ _ _ _ _), Dt_coe_eq_tor]
      exact ENNReal.ofReal_le_ofReal (hC t k.1 k.2)
    _ = _ := by rw [lintegral_const]
  refine (mul_le_mul_right inner _).trans (le_of_eq ?_)
  rw [Dn_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  simp only [GaussianDecayMajorant]; ring
end DedekindConjecture.PureTensorZetaConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
theorem norm_zetaIntegrand_le_of_mem_strip (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) (h : ArchimedeanGL₃ K n) :
    ‖zI W W' Φ s h‖ ≤ Hab W W' Φ a b h := by
  have p := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h
  have q : adI h ^ s.re ≤ adI h ^ a + adI h ^ b := by
    have pa : 0 ≤ adI h ^ a := by positivity
    have pb : 0 ≤ adI h ^ b := by positivity
    rcases le_total 1 (adI h) with c | c
    · linarith [Real.rpow_le_rpow_of_exponent_le c hb]
    · linarith [Real.rpow_le_rpow_of_exponent_ge p c ha]
  rw [zI, Hab, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p, ← mul_assoc]
  gcongr
theorem int_ν (hn : 0 < n) (hO : One w) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {W W' : ArchimedeanGL₃ K n → ℂ}
    (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (cW : Continuous W) (cW' : Continuous W') (nW : IsUnipotentEquivariant₂ true W) (nW' : IsUnipotentEquivariant₂ false W')
    (gW : HasSharpGauge₂ w W) (gW' : HasSharpGauge₂ w W') (h : IwasawaRankinSelbergConvergence) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Integrable (Hab W W' Φ a b) ν := by
  obtain ⟨ε, N, M, hε, hI⟩ := h n a b hn ha hab
  have := transfer hO hν (H := fun x => ((Hab W W' Φ a b x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (Hab_cont cW cW' Φ.continuous))
    (fun u hu g => by simp only [Hab_N hn nW nW' u hu]) (int_νS hn hO Φ a b N M hε cW cW' gW gW' hI)
  exact this.re
end DedekindConjecture.PureTensorZetaConvergence
namespace DedekindConjecture
open PureTensorZetaConvergence
theorem archimedeanIntegralHolomorphic_of_convergence (h : IwasawaRankinSelbergConvergence) : ArchimedeanIntegralHolomorphic := by
  intro K _ _ n w ν W W' Φ hn hO hν cW cW' nW nW' gW gW'
  refine RankinSelbergTheory.holo_int (isOpen_lt continuous_const Complex.continuous_re) (fun x s _ => ?_) (fun s _ => ?_) (fun s₀ hs => ?_)
  · have p : ((adI x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold zI
    exact ((differentiableAt_id.const_cpow (.inl p)).const_mul _).const_mul _
  · exact Continuous.aestronglyMeasurable ((cW.mul cW').mul
      ((Φ.continuous.comp inf_lr_cont).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.cpow_cont s)))
  · have h0 : 0 < s₀.re := hs
    refine ⟨Hab W W' Φ (s₀.re / 2) (s₀.re + 1), int_ν hn hO hν Φ cW cW' nW nW' gW gW' h (by linarith) (by linarith),
      {s | s₀.re / 2 < s.re ∧ s.re < s₀.re + 1}, ?_, .of_forall fun x s hs' => norm_zetaIntegrand_le_of_mem_strip W W' Φ hs'.1.le hs'.2.le x⟩
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨show s₀.re / 2 < s₀.re by linarith, show s₀.re < s₀.re + 1 by linarith⟩
end DedekindConjecture
end
end
