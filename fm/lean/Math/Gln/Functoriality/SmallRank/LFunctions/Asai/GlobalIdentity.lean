import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.AdelicCharacters
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiGlobalIdentity
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)
theorem dec (hC : Cmp) (hn : 0 < n) {Ψ : ArchimedeanRowVector L (Fin n) → G L n → ℂ} {a} (k : KirillovKernel.KirillovKernelFamily Ψ a) (d : G L n) (N M : ℕ) :
    ∃ C : ℝ, ∀ y (g : G K n), ‖Ψ y (E.ι g * d)‖ ≤ C * (1 + ‖y‖) ^ (-(M : ℝ)) * m1 g ^ N := by
  obtain ⟨U, hU, hf⟩ := k.lev
  obtain ⟨kd, Cd, hd⟩ := A2.decay L n (KirillovKernel.cU U d) N hn (KirillovKernel.isOpen_conjugateLevel hU d)
  obtain ⟨β, hβ⟩ := k.tr d kd M
  refine ⟨|Cd| * β, fun y g => ?_⟩
  have e1 := hd (SymplecticTransfer.rt d (Ψ y)) _ (L2.smoothCuspidal_rightTranslate (k.sc y) d) (KirillovKernel.fix_tr (hf y) d) (hβ y) (E.ι g)
  have b0 := RankinSelbergTheory.A1.RightDerivativesBounded.nn (hβ y)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have m0 : 0 ≤ m1 (E.ι g) := le_min zero_le_one (le_min (normalizedMinimalVector_pos _).le (normalizedMinimalVector_pos _).le)
  have c5 := ((hC K L E n).2.2.2.2.1 g).2.2 hn
  have l : m1 (E.ι g) ≤ m1 g := min_le_min_left _ (min_le_min c5.1 c5.2)
  refine (show _ ≤ Cd * _ * m1 (E.ι g) ^ N from e1).trans ?_
  rw [mul_assoc |Cd|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) b0) (pow_le_pow_left₀ m0 l N) (pow_nonneg m0 N)
    (mul_nonneg (abs_nonneg _) b0)
end AsaiGlobalIdentity
open AsaiGlobalIdentity RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy in
set_option maxHeartbeats 800000 in
theorem globP (h : DominatedFamilyContinuation) : FlickerIntegralContinuation := by
  intro K L _ _ _ _ _ E n π z z0 hz μ DN hμ dN Ω hΩ
  have hn := n.succ_pos
  have u : π.Unitary := ⟨z, z0, hz⟩
  obtain ⟨f, T, a, fc, f1, fN, fS, Tg, a0, ac, as, TW, Tb⟩ := A1.kirillovKernelEqualRank_holds L (n + 1) true hn Ω hΩ
  refine ⟨f, ⟨fc, f1, fN, fS⟩, fun W Φ hW hΦ => ?_⟩
  obtain ⟨w, -, w1, -, fa⟩ := (facEx L (n + 1) π true hn u).2.2
  obtain ⟨φ, φm, hφ, eφ⟩ := fa π u (facEx L (n + 1) π true hn u).2.1 W hW
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ArchimedeanRowVector L (Fin (n + 1)) → G L (n + 1) → ℂ, Ψ = fun y => lift (T 0 y) φ := ⟨_, rfl⟩
  have hk : KirillovKernel.KirillovKernelFamily Ψ (fun y x => a y x) := hΨ ▸
    { joint := (TW 0 φ hφ).1
      sc := fun y => (Tg 0 y).sc φ hφ
      lev := let ⟨U, hU, h⟩ := hφ.lev; ⟨U, hU, fun y => LocalIntegrandEulerProduct.fix_lift h⟩
      sem := fun k M => by
        obtain ⟨k', N, C, h⟩ := Tb k M
        obtain ⟨B, hB⟩ := hφ.bd k'
        refine ⟨C * (1 + |(0 : ℝ)|) ^ N * B, fun y => ?_⟩
        have := h 0 y φ B hφ hB
        rwa [show C * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B = C * (1 + |(0 : ℝ)|) ^ N * B * (1 + ‖y‖) ^ (-(M : ℝ)) by ring] at this
      ja := ac
      ab := EqualRankIntegral.ab_of as }
  have Ψm : ∀ y, Ψ y ∈ π.1 := fun y => hΨ ▸ (Tg 0 y).mem π u φ φm hφ
  have wA : ∀ h r, PartialWhittakerCoefficient (χK L) 1 (AK' Ψ fun y x => a y x) (h, r) = f h * PartialWhittakerCoefficient (χK L) 1 φ (1, r) := fun h r => by
    have := (TW 0 φ hφ).2 h r
    have e : AK' Ψ (fun y x => a y x) = fun g => ∫ y, lift (T 0 y) φ g * a y (inf (lr g)) ∂μI L (Fin (n + 1)) := hΨ ▸ rfl
    rw [e]
    simpa [χb] using this
  obtain ⟨DP, dP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 n
  let μ₁ : Measure (G1 K (Fin (n + 1))) := Measure.haar
  have h₁ : μ₁.IsHaarMeasure := inferInstance
  obtain ⟨D₁, d₁⟩ := (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj K L E (n + 1) μ₁ h₁).1 (n + 1)
  have d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D₁ μ₁ := RankinSelbergTheory.AdelicCharacters.Γtop (K := K) (n := n + 1) ▸ d₁
  obtain ⟨c1, c2, -⟩ := CMBaseChange.cmp K L E (n + 1)
  have sb := (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lt, Lt0, hten⟩ := pureTensor_bound_of_seminorms sb
  set d : G L (n + 1) := (E.D _)⁻¹ with hd
  have ad1 : ad d = 1 := by rw [hd, Emb.D, ← map_inv, ad_rat]
  obtain ⟨I, dI, eI, zI⟩ := h K (n + 1) μ DP μ₁ D₁ (ArchimedeanRowVector L (Fin (n + 1))) (μI L _) (fun y g => Ψ y (E.ι g * d))
    (fun y => pureTensor₃ (pb E d (a y)) (pf Φ)) z Lt hn hμ dP h₁ d₁ Lt0 z0
    (hk.joint.comp (continuous_fst.prodMk ((c1.comp continuous_snd).mul continuous_const)))
    ((ac.comp (continuous_fst.prodMk (((ll E d).continuous_of_finiteDimensional.comp EqualRankIntegral.inf_cont).comp continuous_snd))).mul
      ((sb.1.continuous.comp EqualRankIntegral.fin_cont).comp continuous_snd))
    (fun y γ g => by simp only [map_mul, c2, mul_assoc, (hk.sc y).inv])
    (fun y τ g => by simp only [map_mul, AsC.ι_sc, AsC.iA_aI, mul_assoc, hz _ (Ψm y)])
    (fun y => ⟨sb_of_schwartzBruhat_tensor _ sb, by
      have e : inf (0 : AdelicRowVector K (Fin (n + 1))) = 0 := rfl
      simp only [pureTensor₃, e, schwartz_pullback_apply, map_zero, a0, zero_mul]⟩)
    (fun k => by
      obtain ⟨m, C₂, -, h2⟩ := hten k
      obtain ⟨m', C₁, -, h1⟩ := schwartz_seminorm_bound_clm (pb E d) m
      obtain ⟨C₃, N, h3⟩ := exists_seminorm_polynomial_bound as m'
      set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector L (Fin (n + 1))) + 1
      obtain ⟨C, hC⟩ := dec E CMBaseChange.cmp hn hk d k (N + r)
      refine ⟨fun y => C₂ * (C₁ * (C₃ * (1 + ‖y‖) ^ N)), fun y => C * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)), ?_,
        fun y => ⟨hC y, h2 _ _ (h1 _ _ (h3 y))⟩⟩
      refine ((y_int (K := L) (n := n + 1) r (by omega)).const_mul (C * C₂ * C₁ * C₃)).congr (.of_forall fun y => ?_)
      beta_reduce
      rw [← KirillovKernel.one_add_norm_rpow_neg_add_mul y N r, Real.rpow_natCast]; ring)
  have e : ∀ g : G K (n + 1), ∫ y, Ψ y (E.ι g * d) * pureTensor₃ (pb E d (a y)) (pf Φ) (lr g) ∂μI L _ =
      AK' Ψ (fun y x => a y x) (E.ι g * d) * pf Φ (fin (lr g)) := fun g => by
    simp only [AK', pureTensor₃, schwartz_pullback_apply, lr_ιd, ← mul_assoc, integral_mul_const]
  simp only [e] at eI
  refine ⟨I, dI, fun s hs hi => ?_, fun ne => ?_⟩
  · rw [(eI s hs).2, asai_unfolding_identity E CMBaseChange.cmp CMBaseChange.conj (asaiUnfolding_of_averagedFourierExpansion CMBaseChange.cmp CMBaseChange.conj CMBaseChange.step (CMBaseChange.averagedFourierExpansion_of CMBaseChange.cmp CMBaseChange.conj) (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj)) u μ hμ dN dP
      hW hΦ w1 eφ hk.A_cont (hk.A_P hn) hk.rest wA s (eI s hs).1 hi]
  · obtain ⟨y, hy⟩ := not_forall.1 (mt zI ne)
    exact ⟨μ₁, D₁, h₁, d₁, SymplecticTransfer.rt d (Ψ y), rightTranslate_mem_cusp_of_absDet_eq_one hz (Ψm y) ad1, L2.smoothCuspidal_rightTranslate (hk.sc y) d, hy⟩
end CyclicBaseChange.A
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergUnfolding
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.MirabolicNormOneGroup
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem unfolding_step_integrable_and_integral_eq {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (e : H →* G K (n + 1)) (μ' : Measure H) (μ : Measure (GG K n)) (hc : IsClosedEmbedding e)
    (hG : G1 K (Fin (n + 1)) ≤ e.range) (hμ' : μ'.IsHaarMeasure) (hμ : μ.IsHaarMeasure) :
    ∃ ν : Measure (G K (n + 1)), ∀ j ≤ n, ∀ D' D, IsFundamentalDomain ((ΓR K (n + 1) j).comap e) D' μ' → IsNormOneFundamentalDomain j μ D →
      ∀ (Y : Type) [Group Y] [MeasurableSpace Y] (τ : Measure Y) [SFinite τ] (F : G K (n + 1) × Y → ℂ), Measurable F →
      (∀ γ ∈ ΓR K (n + 1) j, ∀ g y, F (γ * g, y) = F (g, y)) →
      Integrable (fun p : H × Y => F (e p.1, p.2)) ((μ'.restrict D').prod τ) →
      (∀ᵐ x ∂ν, Integrable (fun q : (GG K n × AdelicRowVector K (Fin n)) × Y => F (uu q.1.2 * em n.le_succ q.1.1.1 * x, q.2))
        (((μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n)))).prod τ)) ∧
      ∫ p, F (e p.1, p.2) ∂(μ'.restrict D').prod τ = ∫ x, ∫ q : (GG K n × AdelicRowVector K (Fin n)) × Y,
        F (uu q.1.2 * em n.le_succ q.1.1.1 * x, q.2)
        ∂((μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n)))).prod τ ∂ν := by
  obtain ⟨ν, hν, hsec⟩ := sec_th hc hG μ' μ
  have me : MeasurableEmbedding e := hc.measurableEmbedding
  refine ⟨ν.map e, fun j hj D' D hD' hD Y _ _ τ _ F hF hFi hI => ?_⟩
  have mθ : Measurable fun p : GG K n × AdelicRowVector K (Fin n) => (ΘN hc hG p).1 :=
    (continuous_subtype_val.comp (ΘN hc hG).continuous).measurable
  have hρ : (μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))) ≪ μ.prod (μV K (Fin n)) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  haveI : Countable ((ΓR K (n + 1) j).comap e) := Function.Injective.countable
    (f := fun γ => (⟨e γ.1, γ.2⟩ : ΓR K (n + 1) j))
    fun a b h => Subtype.ext (hc.injective (congrArg (fun x : ΓR K (n + 1) j => x.1) h))
  haveI : IsTopologicalGroup H := inferInstance
  haveI : SecondCountableTopology H := hc.isInducing.secondCountableTopology
  have mT : Measurable fun y : H × (GG K n × AdelicRowVector K (Fin n)) => (ΘN hc hG y.2).1 * y.1 :=
    (mθ.comp measurable_snd).mul measurable_fst
  have key : ∀ f : H → ℝ≥0∞, Measurable f → (∀ γ ∈ (ΓR K (n + 1) j).comap e, ∀ x, f (γ * x) = f x) →
      ∫⁻ x, f x ∂μ'.restrict D' = ∫⁻ y, f ((ΘN hc hG y.2).1 * y.1)
        ∂ν.prod ((μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n)))) := fun f hf hi => by
    rw [RankinSelbergTheory.MirabolicNormOneGroup.lintegral_fundamentalDomain_unfold_quotient mθ hρ hsec (fun φ hφ => hfd hc hG hj hD hφ) hD' hf hi]
    exact (lintegral_prod (fun y : H × (GG K n × AdelicRowVector K (Fin n)) => f ((ΘN hc hG y.2).1 * y.1)) (hf.comp mT).aemeasurable).symm
  set ρ := (μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))) with hρd
  have mT2 : Measurable fun w : H × ((GG K n × AdelicRowVector K (Fin n)) × Y) => (((ΘN hc hG w.2.1).1 * w.1, w.2.2) : H × Y) :=
    ((mθ.comp (measurable_fst.comp measurable_snd)).mul measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have key2 : ∀ f : H × Y → ℝ≥0∞, Measurable f → (∀ γ ∈ ((ΓR K (n + 1) j).comap e).prod (⊥ : Subgroup Y), ∀ x, f (γ * x) = f x) →
      ∫⁻ x, f x ∂(μ'.restrict D').prod τ = ∫⁻ w, f ((ΘN hc hG w.2.1).1 * w.1, w.2.2) ∂ν.prod (ρ.prod τ) := fun f hf hi => by
    have g1 := key (fun x => ∫⁻ y, f (x, y) ∂τ) hf.lintegral_prod_right' (fun γ a x => by
      refine lintegral_congr fun y => ?_
      have := hi (γ, 1) ⟨a, by simp⟩ (x, y)
      simpa using this)
    rw [lintegral_prod _ hf.aemeasurable, g1,
      lintegral_prod (fun w : H × ((GG K n × AdelicRowVector K (Fin n)) × Y) => f ((ΘN hc hG w.2.1).1 * w.1, w.2.2)) (hf.comp mT2).aemeasurable,
      lintegral_prod (fun y : H × (GG K n × AdelicRowVector K (Fin n)) => ∫⁻ y₁, f ((ΘN hc hG y.2).1 * y.1, y₁) ∂τ)
        (hf.lintegral_prod_right'.comp mT).aemeasurable]
    refine lintegral_congr fun x => ?_
    exact (lintegral_prod (fun w : (GG K n × AdelicRowVector K (Fin n)) × Y => f ((ΘN hc hG w.1).1 * x, w.2))
      ((hf.comp (((mθ.comp measurable_fst).mul_const x).prodMk measurable_snd)).aemeasurable)).symm
  have mF' : Measurable fun p : H × Y => F (e p.1, p.2) :=
    hF.comp (((me.measurable).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨i1, i2⟩ := bochner_integral_eq_of_lintegral_invariant_eq (Γ := ((ΓR K (n + 1) j).comap e).prod (⊥ : Subgroup Y)) mT2 key2 (F := fun p : H × Y => F (e p.1, p.2)) mF'
    (fun γ a x => by
      obtain ⟨a1, a2⟩ := a
      have : γ.2 = 1 := a2
      show F (e (γ.1 * x.1), γ.2 * x.2) = _
      rw [map_mul, this, one_mul]; exact hFi _ a1 _ _) hI
  have ex : ∀ (p : GG K n × AdelicRowVector K (Fin n)) (x : H), e ((ΘN hc hG p).1 * x) = uu p.2 * em n.le_succ p.1.1 * e x := fun p x => by
    rw [map_mul, e_ΘN]; rfl
  simp only [ex] at i1 i2
  refine ⟨me.ae_map_iff.2 i1.prod_right_ae, ?_⟩
  rw [i2, integral_prod _ i1, me.integral_map]
end CyclicBaseChange.BumpFriedbergUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergFourierExpansion
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
open SymplecticTransfer (eA)
variable {K : Type} [Field K] [NumberField K] {a b k n m : ℕ}
theorem maj (l : n < m) (hn : 0 < n) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) : ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ h,
    ‖PartialWhittakerCoefficient (χK K) n φ (em l.le h)‖ ≤ C * small2 h ^ N * wt M N (lr h) := by
  obtain ⟨L, L0, -, H⟩ := partialWhittakerCoefficient_weight_majorant (fourierCoefficientMajorant_of_decay RankinSelbergTheory.A2.decay) l true hn hφ
  exact ⟨L, L0, by simpa [χb] using H⟩
theorem c_sum' (l : n < m) (hn : 0 < n) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    {γ : {ξ : Fin n → K // ξ ≠ 0} → GL (Fin n) K} (hγ : ∀ ξ, eA n K ᵥ* (γ ξ).val = ξ.1) (h : G K n) :
    Summable fun ξ => ‖PartialWhittakerCoefficient (χK K) n φ (em l.le (rationalToAdelicGL₄ K _ (γ ξ) * h))‖ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M, M0, H⟩ := maj l hn hφ
  obtain ⟨N, hN⟩ := exists_nat_gt (nd K (Fin n))
  obtain ⟨C, C0, hC⟩ := H N
  obtain ⟨c, -, hc⟩ := th_bd hN
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => (hC _).trans_eq ?_)
    ((hc M 1 _ h M0 (bd_wt M N)).1.mul_left (C * small2 h ^ N))
  simp only [small2, ad_G, dd_ratG_mul, dd'_rat, lr_rat, hγ, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]
theorem W_exp (l : n < m) (hn : 0 < n) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    {γ : {ξ : Fin n → K // ξ ≠ 0} → GL (Fin n) K} (hγ : ∀ ξ, eA n K ᵥ* (γ ξ).val = ξ.1) (g : G K n) (x : AdelicRowVector K (Fin n)) :
    PartialWhittakerCoefficient (χK K) (n + 1) φ (em (show n + 1 ≤ m from l) (uu x * em n.le_succ g)) =
      ∑' ξ, χK K (rv ξ.1 ⬝ᵥ x) * PartialWhittakerCoefficient (χK K) n φ (em l.le (rationalToAdelicGL₄ K _ (γ ξ) * g)) := by
  have hχ : IsNondegenerateAdeleCharacter (χK K) := psK
  set y : AdelicRowVector K (Fin n) := ((jG g)⁻¹).val *ᵥ x with hy
  have xa : (jG g).val *ᵥ y = x := by
    rw [hy, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have e0 : em (show n + 1 ≤ m from l) (uu x * em n.le_succ g) = em l.le g * (yk l y).1 := by
    rw [map_mul, blockEmbedding_unipotentColumn l, em_em, blockEmbedding_mul_columnUnipotent l, xa]
  have s := RankinSelbergTheory.L2.smoothCuspidal_rightTranslate hφ (yk l y).1
  have e := expand hχ s.toCu hn l (γ := γ) (fun ξ i => by rw [← eA_vecMul_eq_last_row hn (γ ξ).val, hγ]) g
    (c_sum' l hn s hγ _).of_norm
  rw [e0, ← RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, ← e]
  refine tsum_congr fun ξ => ?_
  rw [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, partialWhittakerCoefficient_mul_columnUnipotent hχ (pa_of_au hφ.toAu) l, lr_rat, hγ, act, ← dotProduct_mulVec]
  exact congrArg (fun z => χK K (rv ξ.1 ⬝ᵥ z) * _) xa
def eq (q : Fin n → K) (u : AdelicRowVector K (Fin n)) : ℂ := χK K (rv q ⬝ᵥ u)
theorem eq_add (q : Fin n → K) (x y) : eq q (x + y) = eq q x * eq q y := by
  simp only [eq]
  rw [dotProduct_add, AddChar.map_add_eq_mul]
theorem eq_rat (q ξ : Fin n → K) : eq q (rv ξ) = 1 := by
  have : rv q ⬝ᵥ rv ξ = φK K (q ⬝ᵥ ξ) := by simp [rv, dotProduct, map_sum]
  rw [eq, this]
  exact psK.rat _
theorem eq_nrm (q : Fin n → K) (u) : ‖eq q u‖ = 1 := psK.nrm _
theorem eq_cont (q : Fin n → K) : Continuous (eq q) :=
  psK.cont.comp (continuous_const.dotProduct continuous_id)
theorem eq_zero (u : AdelicRowVector K (Fin n)) : eq (0 : Fin n → K) u = 1 := by
  have : rv (0 : Fin n → K) ⬝ᵥ u = 0 := by simp [rv, dotProduct]
  rw [eq, this, AddChar.map_zero_eq_one]
theorem eq_ne {q : Fin n → K} (h : q ≠ 0) : ∃ y, eq q y ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h0 : φK K (q i) ≠ 0 := fun e => hi ((map_eq_zero_iff _ (φK K).injective).1 e)
  obtain ⟨t, ht⟩ : ∃ t, χK K (t * φK K (q i)) ≠ 1 := by
    by_contra! c
    exact h0 (psK.nd _ c)
  refine ⟨Pi.single i t, ?_⟩
  rwa [eq, dotProduct_single, mul_comm]
theorem I_ne {q : Fin n → K} (h : q ≠ 0) : ∫ u in AdelicVectorFundamentalDomain K (Fin n), eq q u ∂μV K (Fin n) = 0 := by
  obtain ⟨y, hy⟩ := eq_ne h
  exact orth_gen _ (eq_add q) (eq_rat q) hy
theorem I_zero : ∫ u in AdelicVectorFundamentalDomain K (Fin n), eq (0 : Fin n → K) u ∂μV K (Fin n) = 1 := by
  simp only [eq_zero, integral_const, probReal_univ, one_smul]
theorem dot_σ (σ : Fin b ⊕ Fin a ≃ Fin k) (ξ : Fin k → K) (u : AdelicRowVector K (Fin a)) :
    rv ξ ⬝ᵥ (fun r => Sum.elim 0 u (σ.symm r)) = rv (fun i => ξ (σ (.inr i))) ⬝ᵥ u := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
  simp [rv]
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergFourierExpansion
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters BumpFriedbergFourierExpansion
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
open SymplecticTransfer (eA)
theorem averagedFourierExpansion_of_interleaving (hE : InterleavingExists) (hM : CmM) (hG : CmG) (hS : CmS) : AveragedFourierExpansion₂ := by
  intro K _ _ a b k m σ σ' l φ γ hσ hσ' hb hφ hγ h h'
  have hk : k = b + a := (hE.2 _ _ _ σ' hσ').1
  have hk0 : 0 < k := by omega
  obtain ⟨γ0, h0, -⟩ := exists_mirabolic_coset_representatives (F := K) hk0
  let j : {ξ : Fin b → K // ξ ≠ 0} → {ξ : Fin k → K // ξ ≠ 0} := fun ξ =>
    ⟨fun r => Sum.elim ξ.1 0 (σ'.symm r), fun e => ξ.2 (funext fun i => by simpa using congrFun e (σ' (.inl i)))⟩
  have ji : Function.Injective j := fun x y e =>
    Subtype.ext (funext fun i => by simpa [j] using congrFun (congrArg Subtype.val e) (σ' (.inl i)))
  let J : {ξ : Fin b → K // ξ ≠ 0} → GL (Fin k) K := fun ξ => BlockEmbedding σ' (γ ξ) (1 : GL (Fin a) K)
  let γ' := Function.extend j J γ0
  have e1 : ∀ ξ, γ' (j ξ) = J ξ := fun ξ => ji.extend_apply _ _ _
  have hγ' : ∀ ξ, eA k K ᵥ* (γ' ξ).val = ξ.1 := fun ξ => by
    by_cases hξ : ∃ ξ0, j ξ0 = ξ
    · obtain ⟨ξ0, rfl⟩ := hξ
      rw [e1, ((hM K b a k σ' hσ').2.2.1 (γ ξ0) 1).2 hb, hγ]
    · rw [show γ' ξ = γ0 ξ from Function.extend_apply' _ _ _ hξ]
      exact h0 ξ
  set g : G K k := AdelicBlockEmbedding σ' h' h with hg
  let c := fun ξ => PartialWhittakerCoefficient (χK K) k φ (em l.le (rationalToAdelicGL₄ K _ (γ' ξ) * g))
  let q : {ξ : Fin k → K // ξ ≠ 0} → Fin a → K := fun ξ i => ξ.1 (σ' (.inr i))
  have cs : Summable fun ξ => ‖c ξ‖ := c_sum' l hk0 hφ hγ' _
  have e0 : ∀ u, PartialWhittakerCoefficient (χK K) (k + 1) φ (em l (AdelicBlockEmbedding σ (uu u * em a.le_succ h) h')) = ∑' ξ, eq (q ξ) u * c ξ := fun u => by
    obtain ⟨-, hmul, -⟩ := hG K (a + 1) b (k + 1) σ hσ
    have : AdelicBlockEmbedding σ (uu u * em a.le_succ h) h' = uu (fun r => Sum.elim 0 u (σ'.symm r)) * em k.le_succ g := by
      rw [← (hS K a b k σ σ' hσ hσ').2 u, hg, ← (hS K a b k σ σ' hσ hσ').1 h h', ← hmul, one_mul]
    rw [this, W_exp l hk0 hφ hγ']
    refine tsum_congr fun ξ => ?_
    rw [dot_σ]
    rfl
  have e2 : ∫ u in AdelicVectorFundamentalDomain K (Fin a), PartialWhittakerCoefficient (χK K) (k + 1) φ (em l (AdelicBlockEmbedding σ (uu u * em a.le_succ h) h')) ∂μV K (Fin a) =
      ∑' ξ, (∫ u in AdelicVectorFundamentalDomain K (Fin a), eq (q ξ) u ∂μV K (Fin a)) * c ξ := by
    simp only [e0]
    rw [← integral_tsum_of_summable_integral_norm]
    · simp only [integral_mul_const]
    · exact fun ξ => .of_bound ((eq_cont _).mul continuous_const).aestronglyMeasurable ‖c ξ‖
        (.of_forall fun u => by simp [eq_nrm])
    · simpa [eq_nrm] using cs
  have e3 : Function.support (fun ξ : {ξ : Fin k → K // ξ ≠ 0} => (∫ u in AdelicVectorFundamentalDomain K (Fin a), eq (q ξ) u ∂μV K (Fin a)) * c ξ) ⊆
      Set.range j := fun ξ hξ => by
    by_contra hr
    refine hξ ?_
    have q0 : q ξ ≠ 0 := fun z => hr ⟨⟨fun i => ξ.1 (σ' (.inl i)), fun w => ξ.2 (funext fun r => by
      obtain ⟨s, rfl⟩ := σ'.surjective r
      rcases s with i | i
      · exact congrFun w i
      · exact congrFun z i)⟩, Subtype.ext (funext fun r => by
      obtain ⟨s, rfl⟩ := σ'.surjective r
      rcases s with i | i
      · simp [j]
      · simpa [j] using (congrFun z i).symm)⟩
    show (∫ u in AdelicVectorFundamentalDomain K (Fin a), eq (q ξ) u ∂μV K (Fin a)) * c ξ = 0
    rw [I_ne q0, zero_mul]
  rw [e2, ← ji.tsum_eq e3]
  refine tsum_congr fun ξ => ?_
  have q0 : q (j ξ) = 0 := funext fun i => by simp [q, j]
  rw [q0, I_zero, one_mul]
  obtain ⟨-, hmul, -, hrat, -⟩ := hG K b a k σ' hσ'
  have : rationalToAdelicGL₄ K _ (J ξ) * g = AdelicBlockEmbedding σ' (rationalToAdelicGL₄ K _ (γ ξ) * h') h := by
    rw [hg, ← hrat, map_one, ← hmul, one_mul]
  simp only [c, e1, this]
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergFourierExpansion
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters AsaiHolomorphy
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
open SymplecticTransfer (eA)
variable {K : Type} [Field K] [NumberField K] {a b k m : ℕ}
theorem W_bd (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (l : k < m) (ha : 0 < a) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {γ : {ξ : Fin a → K // ξ ≠ 0} → GL (Fin a) K}, (∀ ξ, eA a K ᵥ* (γ ξ).val = ξ.1) → ∀ (h : G K a) (h' : G K b),
      ad h = 1 → ad h' = 1 → Summable (fun ξ => ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ ξ) * h) h'))‖) ∧
      ∑' ξ, ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ ξ) * h) h'))‖ ≤ B := by
  have : NeZero a := ⟨ha.ne'⟩
  have hk0 : 0 < k := by have := (hE.2 a b k σ hσ).1; omega
  obtain ⟨M, M0, H⟩ := maj l hk0 hφ
  obtain ⟨N, hN⟩ := exists_nat_gt (nd K (Fin a))
  obtain ⟨C, C0, hC'⟩ := H N
  obtain ⟨c, c0, hc⟩ := th_bd hN
  obtain ⟨-, -, -, -, -, HG, HW, -⟩ := hG K a b k σ hσ
  refine ⟨C * (c * 1 * (M : ℝ) ^ (N : ℝ)), by positivity, fun {γ} hγ h h' h1 h2 => ?_⟩
  have dp : 0 < mv h := mv_pos h
  obtain ⟨s, t, -⟩ := hc M 1 _ h M0 (bd_wt M N)
  have pt : ∀ ξ, ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ ξ) * h) h'))‖ ≤ C * mv h ^ N * ‖((wt M N (act (rv ξ.1) h) : ℝ) : ℂ)‖ := fun ξ => by
    set g := rationalToAdelicGL₄ K _ (γ ξ) * h with hg
    have g1 : ad g = 1 := by rw [hg, ad_G, h1]
    obtain ⟨a1, -, -, -, a2, a3, -⟩ := HG g h'
    have a5 : ad (AdelicBlockEmbedding σ g h') = 1 := by rw [a1, g1, h2, one_mul]
    have sm : small2 (AdelicBlockEmbedding σ g h') ≤ mv h := by
      have : small2 (AdelicBlockEmbedding σ g h') ≤ dd (AdelicBlockEmbedding σ g h') := by
        simp only [small2, a5, inv_one, max_self, one_pow, mul_one]
        exact (min_le_right _ _).trans (min_le_left _ _)
      refine this.trans ?_
      rw [dd, pj_eq_self_of_ad_eq_one a5]
      exact (a3 ha).trans (by rw [hg, mv_rat])
    refine (hC' _).trans ?_
    rw [a2 ha, HW, hg, lr_rat, hγ, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]
    have := small2_nonneg hk0 (AdelicBlockEmbedding σ g h')
    have := wt_nonneg M N (act (rv ξ.1) h)
    gcongr
  have s2 := s.mul_left (C * mv h ^ N)
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pt s2, ?_⟩
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pt s2).tsum_le_tsum pt s2).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ C * mv h ^ N * (c * 1 * (M : ℝ) ^ (N : ℝ) * mv h ^ (-(N : ℝ))) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg dp.le]
      simp only [Real.rpow_natCast]
      field_simp
theorem W_inv (hE : InterleavingExists) (hM : CmM) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (l : k < m) (ha : 0 < a) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    (δ : G K a) (d : δ ∈ ΓR K a (a - 1)) (z : G K a) (y : G K b) :
    PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (δ * z) y)) = PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ z y)) := by
  have hk0 : 0 < k := by have := (hE.2 a b k σ hσ).1; omega
  obtain ⟨γ0, r0, rfl⟩ := d
  obtain ⟨-, hmul, -, hrat, -⟩ := hG K a b k σ hσ
  have hm := hM K a b k σ hσ
  have row : BlockEmbedding σ γ0 (1 : GL (Fin b) K) ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp k (k - 1) K := by
    refine (lastBasisVector_vecMul_eq_iff hk0).1 ?_
    have e1 := (hm.2.2.1 γ0 1).2 ha
    have e2 := (hm.2.2.1 1 1).2 ha
    rw [hm.2.1, Units.val_one, vecMul_one] at e2
    rw [e1, (lastBasisVector_vecMul_eq_iff ha).2 r0, e2]
    simp
  have e : AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ γ0 * z) y = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ0 1) * AdelicBlockEmbedding σ z y := by
    rw [← hrat, map_one, ← hmul, one_mul]
  have w := W_row (F := K) psK (pa_of_au hφ.toAu) (k := k - 1) (by omega) (emb_row l.le row) (em l.le (AdelicBlockEmbedding σ z y))
  rw [show k - 1 + 1 = k by omega] at w
  show PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ γ0 * z) y)) = _
  rw [e, map_mul, em_rat]
  exact w
theorem W_in (hE : InterleavingExists) (hM : CmM) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (l : k < m) (ha : 0 < a) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    {μ : Measure (GG K a)} (hμ : μ.IsHaarMeasure) {D D1 : Set (GG K a)} (hD : IsNormOneFundamentalDomain (a - 1) μ D)
    (d1 : IsFundamentalDomain ((ΓR K a a).comap (G1 K (Fin a)).subtype) D1 μ) {B : ℝ} {γ : {ξ : Fin a → K // ξ ≠ 0} → GL (Fin a) K}
    (c2 : SymplecticTransfer.AbstractUnfolding.RepsOf ((ΓR K a a).comap (G1 K (Fin a)).subtype) ((ΓR K a (a - 1)).comap (G1 K (Fin a)).subtype) fun ξ => LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG (γ ξ))
    (HB : ∀ (z : GG K a) (y : GG K b), Summable (fun ξ => ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ ξ) * z.1) y.1))‖) ∧
      ∑' ξ, ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ ξ) * z.1) y.1))‖ ≤ B)
    (y : GG K b) (zy : Continuous fun x : GG K a => PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ x.1 y.1))) :
    ∫⁻ x in D, ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ x.1 y.1))‖ₑ ∂μ ≤ ENNReal.ofReal B * μ D1 := by
  rw [RankinSelbergTheory.C2.lintegral_unfolding_fundamentalDomain d1 hD (Subgroup.comap_mono (ΓR_le (a.sub_le 1))) c2
    (f := fun x => ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ x.1 y.1))‖ₑ) zy.measurable.enorm fun δ d z => ?_]
  · rw [← setLIntegral_const]
    refine lintegral_mono fun z => ?_
    obtain ⟨s, t⟩ := HB z y
    simp only [← ofReal_norm]
    show ∑' i, ENNReal.ofReal ‖PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ (γ i) * z.1) y.1))‖ ≤ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s]
    exact ENNReal.ofReal_le_ofReal t
  · exact congrArg _ (W_inv hE hM hG hσ l ha hφ δ.1 d z.1 y.1)
theorem W_c {σ : Fin a ⊕ Fin b ≃ Fin k} (l : k < m) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    (hc : Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2) :
    Continuous fun p : GG K a × GG K b => PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ p.1.1 p.2.1)) := by
  have z2 : Continuous fun p : GG K a × GG K b => ((p.1.1, p.2.1) : G K a × G K b) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have z3 : Continuous fun p : GG K a × GG K b => AdelicBlockEmbedding σ p.1.1 p.2.1 := by
    simpa only [Function.comp_def] using hc.comp z2
  have z4 : Continuous fun p : GG K a × GG K b => em l.le (AdelicBlockEmbedding σ p.1.1 p.2.1) := (em_cont l.le).comp z3
  exact (W_cont psK hφ.cont k).comp z4
theorem int_of {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X × Y → ℂ} {ν : Measure X} {ν' : Measure Y}
    [SFinite ν] [SFinite ν'] (hf : Measurable f) {c : ℝ≥0∞} (hc : c < ⊤) (h' : ν' univ < ⊤)
    (inner : ∀ y, ∫⁻ x, ‖f (x, y)‖ₑ ∂ν ≤ c) : Integrable f (ν.prod ν') := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hf.enorm.aemeasurable]
  refine (lintegral_mono inner).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hc h'
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergFourierExpansion
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters AsaiHolomorphy BumpFriedbergFourierExpansion
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK GG psK)
theorem intZ (hE : InterleavingExists) (hM : CmM) (hG : CmG) : IntZ := by
  intro K _ _ a b k σ hσ μ μ' D D' m l φ hμ hμ' ha hφ hD hD'
  obtain ⟨γ, c1, c2⟩ := exists_coset_representatives_normOne (K := K) ha
  obtain ⟨D1, -, h1⟩ := L2.exists_fd ((ΓR K a a).comap (G1 K (Fin a)).subtype)
  have d1 := h1 μ
  have fin : μ D1 < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K a μ D1 hμ (Γtop (K := K) (n := a) ▸ d1)).1
  have fin' : μ' D' < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K b μ' D' hμ' (Γtop (K := K) (n := b) ▸ hD')).1
  obtain ⟨B, B0, HB⟩ := W_bd hE hG hσ l ha hφ
  have zc := W_c l hφ (hG K a b k σ hσ).1
  have inner := fun y : GG K b => W_in hE hM hG hσ l ha hφ hμ hD d1 c2
    (fun z y => HB c1 z.1 y.1 (mem_normOneSubgroup.1 z.2) (mem_normOneSubgroup.1 y.2)) y (by simpa only [Function.comp_def, id_eq] using zc.comp (continuous_id.prodMk (continuous_const (y := y))))
  exact int_of zc.measurable (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin) (by simpa using fin') inner
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergUnfolding
open CyclicBaseChange.BumpFriedbergIntegral AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange CMBaseChange.AsaiHolomorphy RankinSelbergTheory.C2 LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct)
section mat
variable {A : Type} [CommRing A] {a b k : ℕ}
theorem blockMatrix_val_apply (σ : Fin a ⊕ Fin b ≃ Fin k) (g : GL (Fin a) A) (g' : GL (Fin b) A) (x y) :
    (BlockEmbedding σ g g').val (σ x) (σ y) = fromBlocks g.val 0 0 g'.val x y := by
  simp [BlockEmbedding, reindex_apply]
theorem rows_J {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) {j j' : ℕ} (hj : ∀ i : Fin a, j ≤ (σ (.inl i)).val → j' ≤ i.val)
    {γ : GL (Fin a) A} (h : Rows j' γ.val) : Rows j (BlockEmbedding σ γ 1).val := by
  intro r c hr hc
  obtain ⟨x, rfl⟩ := σ.surjective r
  obtain ⟨y, rfl⟩ := σ.surjective c
  rw [blockMatrix_val_apply]
  rcases x with x | x <;> rcases y with y | y
  · have h1 := hσ.1 x; have h2 := hσ.1 y
    have := h x y (hj x hr) (by omega)
    simp only [fromBlocks_apply₁₁, this]
    simp
  · simp
  · simp
  · simp [Matrix.one_apply, eq_comm]
end mat
variable {K : Type} [Field K] [NumberField K] {a b k m n : ℕ}
def wf (σ : Fin a ⊕ Fin b ≃ Fin k) (χ₁ χ₂ : Hecke K) (j : ℕ) (l : k ≤ m) (φ : G K m → ℂ) (p : G K a × G K b) : ℂ :=
  PartialWhittakerCoefficient (χK K) j φ (em l (AdelicBlockEmbedding σ p.1 p.2)) * (cD χ₁ p.1 * cD χ₂ p.2)
theorem cDf (hE : InterleavingExists) (hG : CmG) (χ : Hecke K) (n : ℕ) : Continuous (cD χ : G K n → ℂ) ∧
    (∀ g h : G K n, cD χ (g * h) = cD χ g * cD χ h) ∧ (∀ γ, cD χ (rationalToAdelicGL₄ K (Fin n) γ) = 1) ∧
    ∀ u : G K n, SymplecticTransfer.UniT (jG u) → cD χ u = 1 := by
  obtain ⟨σ, hσ⟩ := hE.1 n n (Or.inl rfl)
  have := (hG K n n (n + n) σ hσ).2.2.2.2.2.2.2.2 χ
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
theorem J_mul (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (g h : G K a) (g' h' : G K b) :
    AdelicBlockEmbedding σ (g * h) (g' * h') = AdelicBlockEmbedding σ g g' * AdelicBlockEmbedding σ h h' := (hG K a b k σ hσ).2.1 g h g' h'
theorem J_rat (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (γ : GL (Fin a) K) :
    AdelicBlockEmbedding σ (rationalToAdelicGL₄ K (Fin a) γ) (1 : G K b) = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ 1) := by
  have := (hG K a b k σ hσ).2.2.2.1 γ 1
  rwa [map_one] at this
theorem W_inv (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) {j : ℕ} (l : k ≤ m) {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ)
    (hj : j + 1 ≤ m) {γ : GL (Fin a) K} (hr : Rows j (BlockEmbedding σ γ 1).val) (g : G K a) (g' : G K b) :
    PartialWhittakerCoefficient (χK K) (j + 1) φ (em l (AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ γ * g) g')) = PartialWhittakerCoefficient (χK K) (j + 1) φ (em l (AdelicBlockEmbedding σ g g')) := by
  have e := J_mul hG hσ (rationalToAdelicGL₄ K _ γ) g (1 : G K b) g'
  rw [one_mul] at e
  rw [e, J_rat hG hσ, map_mul, em_rat]
  exact W_row psK (pa_of_au s.toAu) hj (emb_row l (show BlockEmbedding σ γ 1 ∈ rowGrp k j K from hr)) _
theorem wf_cont (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (χ₁ χ₂ : Hecke K) (j) (l : k ≤ m) {φ : G K m → ℂ}
    (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : Continuous (wf σ χ₁ χ₂ j l φ) := by
  have c := (hG K a b k σ hσ).1
  refine ((C2.W_cont psK s.cont j).comp ((em_cont l).comp c)).mul
    (((cDf hE hG χ₁ a).1.comp continuous_fst).mul ((cDf hE hG χ₂ b).1.comp continuous_snd))
theorem cD_uu_mul_em (hE : InterleavingExists) (hG : CmG) (χ : Hecke K) (u : AdelicRowVector K (Fin n)) (g : G K n) : cD χ (uu u * em n.le_succ g) = cD χ g := by
  have un : SymplecticTransfer.UniT (jG (uu u)) := jG_unipotent u ▸ LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _
  rw [(cDf hE hG χ _).2.1, (cDf hE hG χ _).2.2.2 _ un, one_mul]
  simp only [cD, det_em]
theorem sumElim_zero_dotProduct_lastBasis {σ' : Fin b ⊕ Fin a ≃ Fin k} (hσ' : IsInterleaving σ') (hb : 0 < b) (u : AdelicRowVector K (Fin a)) :
    (fun r => Sum.elim (0 : Fin b → AdeleRingProduct K) u (σ'.symm r)) ⬝ᵥ SymplecticTransfer.eA k (AdeleRingProduct K) = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [SymplecticTransfer.eA]
  split_ifs with e
  · have : σ' (.inl ⟨b - 1, by omega⟩) = r := Fin.ext (by have := hσ'.1 ⟨b - 1, by omega⟩; simp only at this; omega)
    simp [← this]
  · simp
theorem W_one (hG : CmG) (hS : CmS) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k} (hσ : IsInterleaving σ) (hσ' : IsInterleaving σ')
    (hb : 0 < b) (hk : 1 ≤ k) (l : k < m) {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (u) (g : G K a) (y : G K b) :
    PartialWhittakerCoefficient (χK K) 1 φ (em (show k + 1 ≤ m from l) (AdelicBlockEmbedding σ (uu u * em a.le_succ g) y)) = PartialWhittakerCoefficient (χK K) 1 φ (em l.le (AdelicBlockEmbedding σ' y g)) := by
  obtain ⟨s1, s2⟩ := hS K a b k σ σ' hσ hσ'
  have e := J_mul hG hσ (uu u) (em a.le_succ g) (1 : G K b) y
  rw [one_mul, s2, s1] at e
  rw [e, map_mul, em_em, embed_unipotent l, C2.W_V psK (pa_of_au s.toAu) (adelicColumnRadical_anti hk (yk_mem_VV l _)), superdiagonalSum_columnUnipotent₂, sumElim_zero_dotProduct_lastBasis hσ' hb, AddChar.map_zero_eq_one, one_mul]
section meas
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
def prodRightCommMeasurableEquiv : X × (Y × Z) ≃ᵐ (X × Z) × Y :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm
theorem mp3 (A : Measure X) (P : Measure Z) (T : Measure Y) [SFinite A] [SFinite P] [SFinite T] :
    MeasurePreserving (prodRightCommMeasurableEquiv : X × (Y × Z) ≃ᵐ (X × Z) × Y) (A.prod (T.prod P)) ((A.prod P).prod T) :=
  ((measurePreserving_prodAssoc A P T).symm _).comp ((MeasurePreserving.id A).prod Measure.measurePreserving_swap)
theorem integral_prod_prod_swap {A : Measure X} {P : Measure Z} {T : Measure Y} [SFinite A] [SFinite P] [SFinite T] {f : (X × Z) × Y → ℂ}
    (h : Integrable f ((A.prod P).prod T)) : ∫ q, f q ∂(A.prod P).prod T = ∫ x, ∫ y, ∫ z, f ((x, z), y) ∂P ∂T ∂A := by
  have i := (mp3 A P T).integrable_comp_of_integrable h
  rw [← (mp3 A P T).integral_comp' f, integral_prod (fun x => f (prodRightCommMeasurableEquiv x)) i]
  refine integral_congr_ae ?_
  filter_upwards [i.prod_right_ae] with x hx
  exact integral_prod _ hx
theorem measurePreserving_swap_drop_middle (A : Measure X) (P : Measure Z) (T : Measure Y) [SFinite A] [IsProbabilityMeasure P] [SFinite T] :
    MeasurePreserving (fun q : (X × Z) × Y => (q.2, q.1.1)) ((A.prod P).prod T) (T.prod A) :=
  Measure.measurePreserving_swap.comp ((measurePreserving_fst (μ := A) (ν := P)).prod (MeasurePreserving.id T))
end meas
instance sub0 : Subsingleton (GG K 0) := ⟨fun x y => Subtype.ext (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Subsingleton.elim _ _))⟩
theorem fd0 {j} {μ : Measure (GG K 0)} {D} (h : IsNormOneFundamentalDomain j μ D) : μ.restrict D = μ :=
  Measure.restrict_eq_self_of_ae_mem (h.ae_covers.mono fun x ⟨g, hg⟩ => by rwa [Subsingleton.elim (g • x) x] at hg)
end CyclicBaseChange.BumpFriedbergUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergUnfolding
open CyclicBaseChange.BumpFriedbergIntegral AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange CMBaseChange.AsaiHolomorphy RankinSelbergTheory.C2 LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {a b k m n : ℕ}
theorem wf_top (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (ha : 0 < a) (χ₁ χ₂ : Hecke K) (l : k ≤ m)
    {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) {γ : GL (Fin a) K} (hγ : γ ∈ rowGrp a (a - 1) K) (g : G K a) (y : G K b) :
    wf σ χ₁ χ₂ k l φ (rationalToAdelicGL₄ K _ γ * g, y) = wf σ χ₁ χ₂ k l φ (g, y) := by
  have hk : 0 < k := Nat.zero_lt_of_lt (σ (.inl ⟨0, ha⟩)).isLt
  have := W_inv hG hσ (j := k - 1) l s (by omega) (γ := γ)
    (rows_J hσ (fun i h => by have := hσ.1 i; omega) hγ) g y
  rw [show k - 1 + 1 = k by omega] at this
  simp only [wf, this, (cDf hE hG χ₁ a).2.1, (cDf hE hG χ₁ a).2.2.1, one_mul]
theorem wf_low (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (ha : 0 < a) (χ₁ χ₂ : Hecke K) (l : k ≤ m)
    {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) {γ : GL (Fin a) K} (hγ : γ ∈ rowGrp a 0 K) (g : G K a) (y : G K b) :
    wf σ χ₁ χ₂ 1 l φ (rationalToAdelicGL₄ K _ γ * g, y) = wf σ χ₁ χ₂ 1 l φ (g, y) := by
  have hk : 0 < k := Nat.zero_lt_of_lt (σ (.inl ⟨0, ha⟩)).isLt
  have := W_inv hG hσ (j := 0) l s (by omega) (γ := γ) (rows_J hσ (fun i h => Nat.zero_le _) hγ) g y
  simp only [wf, zero_add] at this ⊢
  simp only [this, (cDf hE hG χ₁ a).2.1, (cDf hE hG χ₁ a).2.2.1, one_mul]
theorem exD (μ : Measure (GG K n)) (j) : ∃ D, IsNormOneFundamentalDomain j μ D := by
  obtain ⟨D, -, h⟩ := L2.exists_fd ((ΓR K n j).comap (G1 K (Fin n)).subtype)
  exact ⟨D, h μ⟩
theorem left (hE : InterleavingExists) (hG : CmG) (hP : CyclicBaseChange.BumpFriedbergIntegral.AveragedFourierExpansion₂) (hI : CyclicBaseChange.BumpFriedbergIntegral.IntZ) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k}
    (hσ : IsInterleaving σ) (hσ' : IsInterleaving σ') (hb : 0 < b) {χ₁ χ₂ : Hecke K} (u₁ : IsUnitaryHeckeCharacter₃ χ₁) (u₂ : IsUnitaryHeckeCharacter₃ χ₂) (l : k < m) {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ)
    {μ : Measure (GG K a)} {μ' : Measure (GG K b)} (hm : μ.IsHaarMeasure) (hm' : μ'.IsHaarMeasure) {Da D' D1}
    (dA : IsNormOneFundamentalDomain a μ Da) (d' : IsNormOneFundamentalDomain b μ' D') (d1 : IsNormOneFundamentalDomain (b - 1) μ' D1)
    (hF : Integrable (fun q : (GG K a × AdelicRowVector K (Fin a)) × GG K b => wf σ χ₁ χ₂ (k + 1) l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1))
      (((μ.restrict Da).prod ((μV K (Fin a)).restrict (AdelicVectorFundamentalDomain K (Fin a)))).prod (μ'.restrict D'))) :
    ∫ q : (GG K a × AdelicRowVector K (Fin a)) × GG K b, wf σ χ₁ χ₂ (k + 1) l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1)
      ∂((μ.restrict Da).prod ((μV K (Fin a)).restrict (AdelicVectorFundamentalDomain K (Fin a)))).prod (μ'.restrict D') =
    ∫ p : GG K b × GG K a, wf σ' χ₂ χ₁ k l.le φ (p.1.1, p.2.1) ∂(μ'.restrict D1).prod (μ.restrict Da) := by
  have cW := wf_cont hE hG hσ' χ₂ χ₁ k l.le s
  have cp : Continuous fun p : GG K b × GG K a => wf σ' χ₂ χ₁ k l.le φ (p.1.1, p.2.1) :=
    cW.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have iW : Integrable (fun p : GG K b × GG K a => wf σ' χ₂ χ₁ k l.le φ (p.1.1, p.2.1)) ((μ'.restrict D1).prod (μ.restrict Da)) := by
    have i := hI K b a k σ' hσ' μ' μ D1 Da m l φ hm' hm hb s d1 dA
    refine i.norm.mono' cp.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [wf, norm_mul, cD, u₁ _, u₂ _, mul_one, le_refl]
  rw [integral_prod_prod_swap hF, integral_prod_symm _ iW]
  refine integral_congr_ae ?_
  filter_upwards [iW.prod_left_ae] with h hh
  obtain ⟨γ, ha, hr⟩ := exists_coset_representatives_normOne (K := K) hb
  have e := setIntegral_eq_setIntegral_tsum d' d1 (Subgroup.comap_mono (ΓR_le (b.sub_le 1))) hr (f := fun y : GG K b => wf σ' χ₂ χ₁ k l.le φ (y.1, h.1))
    (cp.comp (continuous_id.prodMk continuous_const)).measurable (fun δ d z => by
      obtain ⟨γ', hγ', e⟩ := (show δ.1 ∈ ΓR K b (b - 1) from d)
      have := wf_top hE hG hσ' hb χ₂ χ₁ l.le s hγ' z.1 h.1
      show wf σ' χ₂ χ₁ k l.le φ (δ.1 * z.1, h.1) = _
      rw [← e]; exact this) hh
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have t : ∀ i, wf σ' χ₂ χ₁ k l.le φ ((rG (γ i) * y).1, h.1) =
      PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ' (rationalToAdelicGL₄ K _ (γ i) * y.1) h.1)) * (cD χ₁ h.1 * cD χ₂ y.1) := fun i => by
    show wf σ' χ₂ χ₁ k l.le φ (rationalToAdelicGL₄ K _ (γ i) * y.1, h.1) = _
    simp only [wf, (cDf hE hG χ₂ b).2.1, (cDf hE hG χ₂ b).2.2.1, one_mul, mul_comm (cD χ₂ y.1)]
  simp only [t]
  rw [tsum_mul_right]
  simp only [wf, cD_uu_mul_em hE hG]
  rw [integral_mul_const, hP K a b k m σ σ' l φ γ hσ hσ' hb s ha h.1 y.1]
theorem right (hE : InterleavingExists) (hG : CmG) (hS : CmS) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k}
    (hσ : IsInterleaving σ) (hσ' : IsInterleaving σ') (hb : 0 < b) (χ₁ χ₂ : Hecke K) (l : k < m) {φ : G K m → ℂ} (s : RankinSelbergTheory.IsSmoothBoundedCuspidal φ)
    {μ : Measure (GG K a)} {μ' : Measure (GG K b)} (hm : μ.IsHaarMeasure) (hm' : μ'.IsHaarMeasure) (D0 DN' : Set _)
    (hB : Integrable (fun q : (GG K a × AdelicRowVector K (Fin a)) × GG K b => wf σ χ₁ χ₂ 1 l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1))
      (((μ.restrict D0).prod ((μV K (Fin a)).restrict (AdelicVectorFundamentalDomain K (Fin a)))).prod (μ'.restrict DN'))) :
    Integrable (fun p : GG K b × GG K a => wf σ' χ₂ χ₁ 1 l.le φ (p.1.1, p.2.1)) ((μ'.restrict DN').prod (μ.restrict D0)) ∧
    ∫ q : (GG K a × AdelicRowVector K (Fin a)) × GG K b, wf σ χ₁ χ₂ 1 l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1)
      ∂((μ.restrict D0).prod ((μV K (Fin a)).restrict (AdelicVectorFundamentalDomain K (Fin a)))).prod (μ'.restrict DN') =
    ∫ p : GG K b × GG K a, wf σ' χ₂ χ₁ 1 l.le φ (p.1.1, p.2.1) ∂(μ'.restrict DN').prod (μ.restrict D0) := by
  have hk : 1 ≤ k := Nat.zero_lt_of_lt (σ' (.inl ⟨0, hb⟩)).isLt
  have cp : Continuous fun p : GG K b × GG K a => wf σ' χ₂ χ₁ 1 l.le φ (p.1.1, p.2.1) :=
    (wf_cont hE hG hσ' χ₂ χ₁ 1 l.le s).comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have e : (fun q : (GG K a × AdelicRowVector K (Fin a)) × GG K b => wf σ χ₁ χ₂ 1 l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1)) =
      (fun p : GG K b × GG K a => wf σ' χ₂ χ₁ 1 l.le φ (p.1.1, p.2.1)) ∘ fun q => (q.2, q.1.1) := funext fun q => by
    simp only [wf, Function.comp, cD_uu_mul_em hE hG, W_one hG hS hσ hσ' hb hk l s, mul_comm (cD χ₁ _)]
  have M := measurePreserving_swap_drop_middle (μ.restrict D0) ((μV K (Fin a)).restrict (AdelicVectorFundamentalDomain K (Fin a))) (μ'.restrict DN')
  rw [e] at hB ⊢
  refine ⟨(M.integrable_comp cp.aestronglyMeasurable).1 hB, ?_⟩
  rw [← M.map_eq, integral_map M.measurable.aemeasurable (by rw [M.map_eq]; exact cp.aestronglyMeasurable)]
  rfl
end CyclicBaseChange.BumpFriedbergUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergUnfolding
open CyclicBaseChange.BumpFriedbergIntegral AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange CMBaseChange.AsaiHolomorphy RankinSelbergTheory.C2 LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {a b k m n : ℕ}
variable (K) in
def U (k : ℕ) : Prop := ∀ (a b : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k) (χ₁ χ₂ : Hecke K) (m : ℕ) (l : k < m) (φ : G K m → ℂ)
  (μ : Measure (GG K a)) (μ' : Measure (GG K b)) DP D' DN DN', IsInterleaving σ → 0 < a → IsUnitaryHeckeCharacter₃ χ₁ → IsUnitaryHeckeCharacter₃ χ₂ → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → μ.IsHaarMeasure →
  μ'.IsHaarMeasure → IsNormOneFundamentalDomain (a - 1) μ DP → IsNormOneFundamentalDomain b μ' D' → IsNormOneFundamentalDomain 0 μ DN → IsNormOneFundamentalDomain 0 μ' DN' →
  Integrable (fun p : GG K a × GG K b => wf σ χ₁ χ₂ 1 l.le φ (p.1.1, p.2.1)) ((μ.restrict DN).prod (μ'.restrict DN')) →
  ∫ p : GG K a × GG K b, wf σ χ₁ χ₂ k l.le φ (p.1.1, p.2.1) ∂(μ.restrict DP).prod (μ'.restrict D') =
    ∫ p : GG K a × GG K b, wf σ χ₁ χ₂ 1 l.le φ (p.1.1, p.2.1) ∂(μ.restrict DN).prod (μ'.restrict DN')
theorem gen (hE : InterleavingExists) (hG : CmG) (hS : CmS) (hP : CyclicBaseChange.BumpFriedbergIntegral.AveragedFourierExpansion₂) (hI : CyclicBaseChange.BumpFriedbergIntegral.IntZ) (hU : U K k) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)}
    {σ' : Fin b ⊕ Fin a ≃ Fin k} (hσ : IsInterleaving σ) (hσ' : IsInterleaving σ') {χ₁ χ₂ : Hecke K} (u₁ : IsUnitaryHeckeCharacter₃ χ₁) (u₂ : IsUnitaryHeckeCharacter₃ χ₂)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (e : H →* G K (a + 1)) (μH : Measure H) (μ' : Measure (GG K b)) (he : IsClosedEmbedding e)
    (hr : G1 K (Fin (a + 1)) ≤ e.range) (hμ : μH.IsHaarMeasure) (hm' : μ'.IsHaarMeasure) {DP DN D' DN'}
    (dP : IsFundamentalDomain ((ΓR K (a + 1) a).comap e) DP μH) (dN : IsFundamentalDomain ((ΓR K (a + 1) 0).comap e) DN μH)
    (d' : IsNormOneFundamentalDomain b μ' D') (dn' : IsNormOneFundamentalDomain 0 μ' DN') {F B : G K (a + 1) × GG K b → ℂ} (mF : Measurable F) (mB : Measurable B)
    (iF : ∀ γ ∈ ΓR K (a + 1) a, ∀ g y, F (γ * g, y) = F (g, y)) (iB : ∀ γ ∈ ΓR K (a + 1) 0, ∀ g y, B (γ * g, y) = B (g, y))
    (nF : Integrable (fun p : H × GG K b => F (e p.1, p.2)) ((μH.restrict DP).prod (μ'.restrict D')))
    (nB : Integrable (fun p : H × GG K b => B (e p.1, p.2)) ((μH.restrict DN).prod (μ'.restrict DN')))
    (h : ∀ x, ∃ (m : ℕ) (l : k + 1 ≤ m) (φ : G K m → ℂ) (c : ℂ), c ≠ 0 ∧ RankinSelbergTheory.IsSmoothBoundedCuspidal φ ∧ ∀ u (g : GG K a) (y : GG K b),
      F (uu u * em a.le_succ g.1 * x, y) = c * wf σ χ₁ χ₂ (k + 1) l φ (uu u * em a.le_succ g.1, y.1) ∧
      B (uu u * em a.le_succ g.1 * x, y) = c * wf σ χ₁ χ₂ 1 l φ (uu u * em a.le_succ g.1, y.1)) :
    ∫ p, F (e p.1, p.2) ∂(μH.restrict DP).prod (μ'.restrict D') = ∫ p, B (e p.1, p.2) ∂(μH.restrict DN).prod (μ'.restrict DN') := by
  let μ : Measure (GG K a) := Measure.haar
  have hm : μ.IsHaarMeasure := inferInstance
  have := hm'
  obtain ⟨ν, k'⟩ := unfolding_step_integrable_and_integral_eq e μH μ he hr hμ hm
  choose D hD using exD μ
  obtain ⟨ifF, eF⟩ := k' a le_rfl DP (D a) dP (hD a) (GG K b) (μ'.restrict D') F mF iF nF
  obtain ⟨ifB, eB⟩ := k' 0 a.zero_le DN (D 0) dN (hD 0) (GG K b) (μ'.restrict DN') B mB iB nB
  rw [eF, eB]
  refine integral_congr_ae ((ifF.and ifB).mono fun x hx => ?_)
  obtain ⟨hF, hB⟩ := hx
  obtain ⟨m, l, φ, c, c0, s, Q⟩ := h x
  rcases b.eq_zero_or_pos with rfl | hb
  · obtain ⟨e1, e2⟩ := hE.2 _ _ _ σ hσ
    obtain rfl : a = 0 := by omega
    obtain rfl : k = 0 := by omega
    rw [fd0 d', fd0 dn']
    exact integral_congr_ae (.of_forall fun q => (Q _ _ _).1.trans (Q _ _ _).2.symm)
  have eF' : (fun q : (GG K a × AdelicRowVector K (Fin a)) × GG K b => F (uu q.1.2 * em a.le_succ q.1.1.1 * x, q.2)) =
      fun q => c * wf σ χ₁ χ₂ (k + 1) l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1) := funext fun q => (Q _ _ _).1
  have eB' : (fun q : (GG K a × AdelicRowVector K (Fin a)) × GG K b => B (uu q.1.2 * em a.le_succ q.1.1.1 * x, q.2)) =
      fun q => c * wf σ χ₁ χ₂ 1 l φ (uu q.1.2 * em a.le_succ q.1.1.1, q.2.1) := funext fun q => (Q _ _ _).2
  rw [eF'] at hF
  rw [eB'] at hB
  simp only [eF', eB']
  have iF' := hF.const_mul c⁻¹
  have iB' := hB.const_mul c⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ c0, one_mul] at iF' iB'
  obtain ⟨D1, d1⟩ := exD μ' (b - 1)
  obtain ⟨r1, r2⟩ := right hE hG hS hσ hσ' hb χ₁ χ₂ l s hm hm' (D 0) DN' iB'
  rw [integral_const_mul, integral_const_mul, left hE hG hP hI hσ hσ' hb u₁ u₂ l s hm hm' (hD a) d' d1 iF', r2,
    hU b a σ' χ₂ χ₁ m l φ μ' μ D1 (D a) DN' (D 0) hσ' hb u₂ u₁ s hm' hm d1 (hD a) dn' (hD 0) r1]
theorem u_succ (hE : InterleavingExists) (hG : CmG) (hS : CmS) (hP : CyclicBaseChange.BumpFriedbergIntegral.AveragedFourierExpansion₂) (hI : CyclicBaseChange.BumpFriedbergIntegral.IntZ) (hU : U K k) : U K (k + 1) := by
  intro a b σ χ₁ χ₂ m l φ μ μ' DP D' DN DN' hσ ha u₁ u₂ s hm hm' dP d' dN dn' i
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨e1, e2⟩ := hE.2 _ _ _ σ hσ
  obtain rfl : k = b + a := by omega
  obtain ⟨σ', hσ'⟩ := hE.1 b a (by omega)
  have cW := fun j => wf_cont hE hG hσ χ₁ χ₂ j l.le s
  have cI : Continuous fun p : G K (a + 1) × GG K b => ((p.1, p.2.1) : G K (a + 1) × G K b) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have ni : ∀ j (x : G K (a + 1)) (g : G K (a + 1)) (y : G K b), wf σ χ₁ χ₂ j l.le φ (g * x, y) =
      cD χ₁ x * wf σ χ₁ χ₂ j l.le (SymplecticTransfer.rt (em l.le (AdelicBlockEmbedding σ x 1)) φ) (g, y) := fun j x g y => by
    have e := J_mul hG hσ g x y (1 : G K b)
    rw [mul_one] at e
    simp only [wf, e, map_mul, (cDf hE hG χ₁ _).2.1, RankinSelbergTheory.PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
    ring
  refine gen hE hG hS hP hI hU hσ hσ' u₁ u₂ (G1 K (Fin (a + 1))).subtype μ μ' isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal (by simp) hm hm'
    dP dN d' dn' (F := fun p => wf σ χ₁ χ₂ (b + a + 1) l.le φ (p.1, p.2.1)) (B := fun p => wf σ χ₁ χ₂ 1 l.le φ (p.1, p.2.1))
    ((cW _).comp cI).measurable ((cW _).comp cI).measurable
    (by
      rintro _ ⟨γ, a', rfl⟩ g y
      exact wf_top hE hG hσ a.succ_pos χ₁ χ₂ l.le s a' g y.1)
    (by
      rintro _ ⟨γ, a', rfl⟩ g y
      exact wf_low hE hG hσ a.succ_pos χ₁ χ₂ l.le s a' g y.1)
    ?_ i fun x => ⟨m, l.le, _, cD χ₁ x, ?_, RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s (em l.le (AdelicBlockEmbedding σ x 1)), fun u g y => ⟨ni _ _ _ _, ni _ _ _ _⟩⟩
  · have i' := hI K (a + 1) b (b + a + 1) σ hσ μ μ' DP D' m l φ hm hm' a.succ_pos s dP d'
    refine i'.norm.mono' (((cW _).comp cI).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [wf, norm_mul, cD, u₁ _, u₂ _, mul_one]
    exact le_rfl
  · exact Units.ne_zero _
theorem u_all (hE : InterleavingExists) (hG : CmG) (hS : CmS) (hP : CyclicBaseChange.BumpFriedbergIntegral.AveragedFourierExpansion₂) (hI : CyclicBaseChange.BumpFriedbergIntegral.IntZ) (k : ℕ) : U K k := by
  induction k with
  | zero =>
    intro a b σ χ₁ χ₂ m l φ μ μ' DP D' DN DN' hσ ha
    exact (σ (.inl ⟨0, ha⟩)).elim0
  | succ k ih => exact u_succ hE hG hS hP hI ih
def tH : Hecke K := ⟨1, continuous_const, fun _ => rfl⟩
theorem cD_tH (g : G K n) : cD (tH (K := K)) g = 1 := by simp [cD, tH]
theorem uT : IsUnitaryHeckeCharacter₃ (tH (K := K)) := fun x => by simp [tH]
theorem lr_ad (u) (g : GG K a) : lr (uu u * em a.le_succ g.1) = lr 1 ∧ ad (uu u * em a.le_succ g.1) = 1 := by
  have un : SymplecticTransfer.UniT (jG (uu u)) := jG_unipotent u ▸ LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _
  constructor
  · rw [lr_N a.succ_pos _ un]
    funext j
    simp only [lr, rationalVector_lastBasisVector, RankinSelbergTheory.act, eA_vecMul_eq_last_row a.succ_pos]
    show (jG (em _ g.1)).val _ j = _
    rw [toAdelicGL_blockEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), map_one]
  · rw [ad_N _ un, ad, det_em]; exact mem_normOneSubgroup.1 g.2
end CyclicBaseChange.BumpFriedbergUnfolding
open CyclicBaseChange.BumpFriedbergUnfolding in
theorem CyclicBaseChange.BumpFriedbergIntegral.bumpFriedberg_unfolding_of_fourierExpansion (hE : CyclicBaseChange.BumpFriedbergIntegral.InterleavingExists) (hM : CyclicBaseChange.BumpFriedbergIntegral.CmM) (hG : CyclicBaseChange.BumpFriedbergIntegral.CmG) (hS : CyclicBaseChange.BumpFriedbergIntegral.CmS) (hP : CyclicBaseChange.BumpFriedbergIntegral.AveragedFourierExpansion₂) (hI : CyclicBaseChange.BumpFriedbergIntegral.IntZ) : CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergUnfolding₂ := by
  intro K _ _ a b k σ χ μ μ' DP DN D' DN' F B hσ uχ hm hm' dP dN d' dn' mF mB iF iB nF nB h
  obtain ⟨e1, e2⟩ := hE.2 _ _ _ σ hσ
  obtain rfl : k = b + a := by omega
  obtain ⟨σ', hσ'⟩ := hE.1 b a (by omega)
  refine gen hE hG hS hP hI (u_all hE hG hS hP hI _) hσ hσ' (χ₁ := tH) (χ₂ := χ) uT uχ (MonoidHom.id _) μ μ' .id (fun x _ => ⟨x, rfl⟩) hm hm'
    (by rw [Subgroup.comap_id]; exact dP) (by rw [Subgroup.comap_id]; exact dN) d' dn' mF mB (fun γ a g y => iF y γ a g)
    (fun γ a g y => iB y γ (RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 (RankinSelbergTheory.Eu.ΓR_le a)) g) nF nB fun x => ?_
  obtain ⟨φ, s, q⟩ := h x
  refine ⟨b + a + 1, le_rfl, φ, 1, one_ne_zero, s, fun u g y => ?_⟩
  obtain ⟨c1, c2⟩ := lr_ad u g
  obtain ⟨f1, f2⟩ := q _ y c1 c2
  rw [f1, f2]
  simp only [wf, CMBaseChange.AsaiHolomorphy.em_self, RankinSelbergTheory.C2.W_top, cD_tH, one_mul, and_self]
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.SymmSquareLocalExactness
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.InfinityTypeSeparation CMBaseChange.ArchimedeanSeparation
theorem cnt {S : Multiset (ℤ × ℂ)} (f : ℤ × ℂ → ℂ) (y : ℂ) (p : ℤ × ℂ) (h : ∀ x ∈ S, (y = f x ↔ p = x)) :
    (S.map f).count y = S.count p := by
  rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
  congr 1
  exact Multiset.filter_congr h
theorem re_h (u : ℂ) (n : ℕ) : (u + (n : ℂ) / 2).re = u.re + n / 2 := by simp
theorem im_h (u : ℂ) (n : ℕ) : (u + (n : ℂ) / 2).im = u.im := by simp
theorem parameter_eq_of_shifted_multisets_eq {ι : Type} [Fintype ι] (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, x.2.re = 0)
    (hY : ∀ i, ∀ x ∈ Y i, x.2.re = 0) (H : ∀ a : ι → ℤ, (sh a X).map yv = (sh a Y).map yv) (i : ι) : X i = Y i := by
  ext ⟨l, z⟩
  by_cases hz : z.re = 0
  swap
  · rw [Multiset.count_eq_zero_of_notMem fun m => hz (hX i _ m), Multiset.count_eq_zero_of_notMem fun m => hz (hY i _ m)]
  obtain ⟨L, hL⟩ : ∃ L, L = gammaWeightBound X Y := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = l.natAbs + 2 * L + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (n : ℤ) - l = 2 * c := ⟨((n : ℤ) - l) / 2, by omega⟩
  let a : ι → ℤ := Function.update 0 i c
  have key : ∀ Z : ι → Multiset (ℤ × ℂ), (∀ j, ∀ x ∈ Z j, x.2.re = 0 ∧ x.1.natAbs ≤ L) →
      ((sh a Z).map yv).count (z + (n : ℂ) / 2) = (Z i).count (l, z) := fun Z hZ => by
    have e : (sh a Z).map yv = ∑ j, (Z j).map fun x => yv (x.1 + 2 * a j, x.2) := by
      simp only [sh]
      rw [← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
      rfl
    rw [e, Multiset.count_sum', Finset.sum_eq_single i]
    · refine cnt _ _ _ fun x hx => ?_
      obtain ⟨h1, h2⟩ := hZ i x hx
      have ai : a i = c := by simp [a]
      rw [ai]
      constructor
      · intro e
        have er := congrArg Complex.re e
        have ei := congrArg Complex.im e
        simp only [yv] at er ei
        rw [re_h, re_h, hz, h1] at er
        rw [im_h, im_h] at ei
        have e3 : (n : ℝ) = ((x.1 + 2 * c).natAbs : ℕ) := by linarith
        have e4 : n = (x.1 + 2 * c).natAbs := by exact_mod_cast e3
        have e5 : x.1 = l := by omega
        exact Prod.ext e5.symm (Complex.ext (by rw [hz, h1]) ei)
      · rintro rfl
        have : l + 2 * c = n := by omega
        simp only [yv]
        rw [this]
        simp
    · intro j _ hj
      refine Multiset.count_eq_zero_of_notMem fun m => ?_
      obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 m
      have aj : a j = 0 := by simp [a, hj]
      obtain ⟨h1, h2⟩ := hZ j x hx
      rw [aj] at e
      have er := congrArg Complex.re e
      simp only [yv, mul_zero, add_zero] at er
      rw [re_h, re_h, hz, h1] at er
      have e3 : ((x.1.natAbs : ℕ) : ℝ) = n := by linarith
      have e4 : x.1.natAbs = n := by exact_mod_cast e3
      omega
    · simp
  have := congrArg (Multiset.count (z + (n : ℂ) / 2)) (H a)
  rw [key X fun j x m => ⟨hX j x m, hL ▸ natAbs_weight_le_bound (.inl m)⟩, key Y fun j x m => ⟨hY j x m, hL ▸ natAbs_weight_le_bound (.inr m)⟩] at this
  exact this
theorem co_ex (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) {k : Fld} [NumberField k] [IsCMField k] (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (W : IsWeakTensorProduct₂ X Z B) (tB : ∀ w, ∀ x ∈ complexPlaceParameters B w, x.2.re = 0) (tX : ∀ w, ∀ x ∈ complexPlaceParameters X w, x.2.re = 0)
    (tZ : ∀ w, ∀ x ∈ complexPlaceParameters Z w, x.2.re = 0) (w : CP k) : complexPlaceParameters B w = projectionDatum X Z w := by
  have tP : ∀ w, ∀ x ∈ projectionDatum X Z w, x.2.re = 0 := fun w x hx => by
    obtain ⟨p, hp, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    simp [tX w p hp, tZ w q hq]
  have ok : ∀ (a : CP k → ℤ) (Y : CP k → Multiset (ℤ × ℂ)), (∀ w, ∀ x ∈ Y w, x.2.re = 0) → RealPartsLeHalfWeight (sh a Y) := fun a Y h x hx => by
    obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
    show 2 * |y.2.re| ≤ _
    rw [h w y hy]
    simp
  refine parameter_eq_of_shifted_multisets_eq (complexPlaceParameters B) (projectionDatum X Z) tB tP (fun a => ?_) w
  obtain ⟨μ, uμ, hUH, hμ⟩ := ex_mu a
  obtain ⟨D, hD, e⟩ := nu_gam In M X Z B uX uZ W μ uμ hUH a hμ
  exact CMBaseChange.ArchimedeanSeparation.core2 (ok a _ tB) (ok a _ tP) hD e
end CyclicBaseChange.A.SymmSquareLocalExactness
end
end
