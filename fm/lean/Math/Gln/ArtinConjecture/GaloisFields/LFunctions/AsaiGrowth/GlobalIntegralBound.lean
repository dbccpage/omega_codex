import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.VerticalStripBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a12_as
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)

def GlobalIntegralLinearGrowth : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (π : Cusp L (Fin (n + 1))) (z : ℂ), z.re = 0 → Cen π.1 z →
  ∀ (μ : Measure (G K (n + 1))) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L (n + 1)),
  ∃ f, IsKirillovTestFunction Ω f ∧ ∀ W (Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ), Adm true π W → AdmΦ Φ → ∃ I : ℂ → ℂ,
    Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ →
      I s = (nd K (Fin (n + 1)) * (s - 1) + z) * ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ) ∧
    (I (1 - z / nd K (Fin (n + 1))) ≠ 0 → CyclicBaseChange.A.Per E π) ∧
    ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖I s‖ ≤ C * (1 + ‖s‖)

open CyclicBaseChange.A CyclicBaseChange.A.AsaiGlobalIdentity RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy in
set_option maxHeartbeats 800000 in
theorem globPg : GlobalIntegralLinearGrowth := by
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
  obtain ⟨I, dI, eI, zI, gI⟩ := jFg K (n + 1) μ DP μ₁ D₁ (ArchimedeanRowVector L (Fin (n + 1))) (μI L _) (fun y g => Ψ y (E.ι g * d))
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
  refine ⟨I, dI, fun s hs hi => ?_, fun ne => ?_, gI⟩
  · rw [(eI s hs).2, asai_unfolding_identity E CMBaseChange.cmp CMBaseChange.conj (asaiUnfolding_of_averagedFourierExpansion CMBaseChange.cmp CMBaseChange.conj CMBaseChange.step (CMBaseChange.averagedFourierExpansion_of CMBaseChange.cmp CMBaseChange.conj) (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj)) u μ hμ dN dP
      hW hΦ w1 eφ hk.A_cont (hk.A_P hn) hk.rest wA s (eI s hs).1 hi]
  · obtain ⟨y, hy⟩ := not_forall.1 (mt zI ne)
    exact ⟨μ₁, D₁, h₁, d₁, SymplecticTransfer.rt d (Ψ y), rightTranslate_mem_cusp_of_absDet_eq_one hz (Ψm y) ad1, L2.smoothCuspidal_rightTranslate (hk.sc y) d, hy⟩

end ArtinGaloisProofs.a12_as
