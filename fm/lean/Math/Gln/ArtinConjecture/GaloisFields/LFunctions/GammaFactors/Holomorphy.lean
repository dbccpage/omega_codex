import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UniformConstants
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂

def StarRk : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form),
  (base T).rank ((base T).star π) = (base T).rank π

theorem q_pos {k : Fld} [NumberField k] (u : RamanujanSelberg.Pl k) : (0 : ℝ) < RamanujanSelberg.q u := by
  have := q_two (LocalCorrespondence.lf u)
  show (0 : ℝ) < ((LocalCorrespondence.lf u).q : ℝ)
  exact_mod_cast (by omega : 0 < (LocalCorrespondence.lf u).q)

theorem q_conj {k : Fld} [NumberField k] [IsCMField k] (u : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjOf u) = RamanujanSelberg.q u := by
  unfold RamanujanSelberg.q
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem gamHol9_of (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hSt : StarRk) : ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHol9 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHol9
  intro hRB hRP hGU
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc _ g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  beta_reduce
  unfold ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB
  intro W i μ _ f _ _ _ v c t _
  have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
  have hθ : 0 < th R := by unfold th; positivity
  have hrk : ∀ b, (base T).rank (c.2.1 b) ≤ R := fun b =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (c.2.2.le.trans hrR)
  have hrk' : ∀ b, (base T).rank ((base T).star (c.2.1 b)) ≤ R := fun b =>
    (hSt k k' L K hS T (c.2.1 b)).le.trans (hrk b)
  have hB := hRB k k' L K hS T R
  refine ⟨fun h a ε rr hL S' hPt σ₁ σb σ₂ h1 h2 hTr ω E _ _ hDual hp => ?_,
    fun h a ε rr hL S' hPt σ' h1 ω E _ _ hp => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qs v h).D
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hN1 := hR.1 σ₁ h1 Φ hΦ
    have hN2 := hR.2 σb σ₂ h2 hTr Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos (g.Qs v h).w).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).2) (fun b α hα => hB _ (hrk b) (g.Qs v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₁).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2N := good_of_form hN2.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).2)
      (fun b α hα => (hB _ (hrk b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₂).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN2.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (conjOf (g.Qs v h).w)) α hα).trans_eq (by rw [q_conj, q_conj]))
    obtain ⟨B₁, hB₁⟩ := fac_pack hθ hL hGU (g.Qs v h).D σ₁ (hgen.1 σ₁ h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨B₂, hB₂⟩ := fac_pack hθ hL hGU (g.Qs v h).Dm σ₂ (hgen.2 σb σ₂ h2 hTr).1 Φ hΦ g2N g2D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    have hfm : AEStronglyMeasurable E.f E.μ := by
      have h0 := (E.integ 1 1).aestronglyMeasurable
      have e : (fun o => E.f o * E.W₁ o 1 * E.W₂ o 1) = E.f :=
        funext fun o => by rw [(E.one o).1, (E.one o).2, mul_one, mul_one]
      rwa [e] at h0
    obtain ⟨Cf, hCf⟩ := E.fb
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
        ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)‖ ≤ B₁ K * B₂ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_smul (W.ζ i v) (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ₁ o) _ hc hnm (E.temp a ε rr hL o).1 hU
      have F2 := hB₂ K hK (E.τ₂ o) _ (by rw [Multiset.card_map, hc]) (norm_inv_eq_one_and_ne_zero_of_norm_eq_one _ hnm).1 (E.temp a ε rr hL o).2
        (F1.2.2 (E.τ₂ o) (hDual o))
      refine ⟨F1.1.mul F2.1, fun s hs => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (F1.2.1 s hs) (F2.2.1 s hs) (norm_nonneg _) ((norm_nonneg _).trans (F1.2.1 s hs))
    exact integral_strip E.μ E.f hfm Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ₁ σ₂ (1 / 2 + s)).aestronglyMeasurable) (B₁ K * B₂ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qi v h).Dx
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hN1 := hR.1 σ' h1 Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos _).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).2)
      (fun b α hα => hB _ (hrk b) (g.Qi v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qi v h).w) r σ').IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qi v h).w) α hα).trans_eq (by rw [q_conj]))
    obtain ⟨B₁, hB₁⟩ := fac_pack hθ hL hGU (g.Qi v h).Dx σ' (hgen.1 σ' h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    obtain ⟨Cf, hCf⟩ := E.fmeas.2
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s))
        (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s)‖ ≤ B₁ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_one (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ o) _ hc hnm (E.temp a ε rr hL o) hU
      exact ⟨F1.1, F1.2.1⟩
    exact integral_strip E.μ E.f E.fmeas.1.aestronglyMeasurable Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ' (1 / 2 + s)).aestronglyMeasurable) (B₁ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)


end ArtinGaloisProofs.GammaFactorHolomorphy₂
