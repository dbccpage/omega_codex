import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.AbsoluteConvergenceReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}


def dir (X : Setup K N) (x : X.H) : X.H := ‖x‖⁻¹ • x

def Ray (X : Setup K N) (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) : Set X.Z :=
  {z | z.1 ∈ X.cone ∧ dir X z.1 ∈ C ∧ z.2 ∈ ((QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N)))}

def DeterminantSlab₃ (X : Setup K N) : Set X.Z := {z | 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1}

def TermNormSumLeftDensity : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q),
  X.Closed true η' → X.Closed false η → ∀ φ, X.IsTest φ → ∀ (s : ℂ) (g : GL (Fin N) K) (z z'' : X.Z),
  z.1 ∈ X.cone → z''.1 ∈ X.cone →
  ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N) * ∑' l, ‖term X φ η' η s l ((X.act g z.1, iK K N g • z.2), z'')‖ₑ =
    ∑' l, ‖term X φ η' η s l (z, z'')‖ₑ

def LatticeSumCompactBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q),
  X.Closed true η' → X.Closed false η → ∀ φ, X.IsTest φ → ∀ (C' C : Set X.H) (A' A : Finset (FiniteAdelicGeneralLinear₂ K N)),
  IsCompact C' → C' ⊆ X.cone → IsCompact C → C ⊆ X.cone → ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  ∫⁻ w in (Ray X C' A' ∩ DeterminantSlab₃ X) ×ˢ Ray X C A, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ) < ⊤

def TruncatedTermNormSum (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) : ENNReal := ∑' l, ‖(Ccc X).indicator (term X φ η' η s l) w‖ₑ

lemma compactDirections_Sp_eq (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) (hw : w ∈ Ccc X) : TruncatedTermNormSum X φ η' η s w = ∑' l, ‖term X φ η' η s l w‖ₑ :=
  tsum_congr fun l => by rw [Set.indicator_of_mem hw]

lemma compactDirections_Sp_zero (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) (hw : w ∉ Ccc X) : TruncatedTermNormSum X φ η' η s w = 0 := by
  unfold TruncatedTermNormSum
  simp only [Set.indicator_of_notMem hw, enorm_zero, tsum_zero]

lemma Sp_measurability_of_kerCont (hC : Cnt) (hK : KerCont) (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q')
    (η : X.ValuedDifferentialForm X.q) (hη' : X.Closed true η') (hη : X.Closed false η) (s : ℂ) : Measurable (TruncatedTermNormSum X φ η' η s) := by
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hcont : ∀ l q q', ContinuousOn (fun p : X.H × X.H => term X φ η' η s l ((p.1, q), (p.2, q')))
      (X.cone ×ˢ X.cone) := by
    intro l q q'
    have hk := hK K N X l (fun x => η' x q.out) (fun x => η x q'.out) (hη'.smooth q.out).continuousOn
      (hη.smooth q'.out).continuousOn
    show ContinuousOn (fun p : X.H × X.H => ((X.m (p.2, q') / X.m (p.1, q) : ℝ) : ℂ) ^ s *
      (φ (q.out⁻¹ * iK K N l * q'.out).val * X.ker p.1 p.2 l (η' p.1 q.out) (η p.2 q'.out))) _
    exact (ratio_cont X s q q').mul (continuousOn_const.mul hk)
  exact Measurable.ennreal_tsum fun l => (measurable_indicator_of_continuousOn₂ X hc _ (hcont l)).enorm

lemma fold (hQL : QuotientUnfoldingLintegral) (X : Setup K N) (D : Set X.Z) (hFD : X.IsStrictFundamentalDomain D) (E : Set X.Z) (hE : MeasurableSet E)
    (hEc : ∀ z ∈ E, z.1 ∈ X.cone) (F : X.Z → ENNReal) (hF : Measurable F)
    (hinv : ∀ (g : GL (Fin N) K) (z : X.Z), z.1 ∈ X.cone →
      ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N) * F (X.act g z.1, iK K N g • z.2) = F z)
    (hsupp : ∀ z ∈ D, F z ≠ 0 → ∃ g : GL (Fin N) K, (X.act g z.1, iK K N g • z.2) ∈ E) :
    ∫⁻ z in D, F z ∂X.μ ≤ ∫⁻ z in E, F z ∂X.μ := by
  have h1 := hQL K N X D hFD (E.indicator F) (hF.indicator hE)
  have h2 : ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, E.indicator F z ∂X.μ = ∫⁻ z in E, F z ∂X.μ := by
    rw [lintegral_indicator hE, Measure.restrict_restrict hE]
    congr 2
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, hEc z h⟩⟩
  rw [← h2, h1]
  refine lintegral_mono_ae ((ae_restrict_iff' hFD.1).2 (Eventually.of_forall fun z hz => ?_))
  by_cases h0 : F z = 0
  · rw [h0]; exact bot_le
  obtain ⟨g, hg⟩ := hsupp z hz h0
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum g)
  rw [Set.indicator_of_mem hg, hinv g z (hFD.2.1 z hz)]

lemma cone_smul (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) {t : ℝ} (ht : 0 < t) : t • x ∈ X.cone := by
  intro σ
  have h : hm ((t • x) σ) = t • hm (x σ) := by
    rw [Pi.smul_apply, hermitianMatrix_smul_eq]
    ext a b
    simp [Complex.real_smul]
  rw [h]
  exact (hx σ).smul ht

lemma zero_not_cone (X : Setup K N) : (0 : X.H) ∉ X.cone := by
  intro h0
  obtain ⟨σ0⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hΦ : ∃ σ, σ ∈ X.Φ := by
    by_cases h : σ0 ∈ X.Φ
    · exact ⟨σ0, h⟩
    · exact ⟨_, not_not.1 (fun h' => h ((X.typ σ0).2 h'))⟩
  obtain ⟨σ, hσ⟩ := hΦ
  have hp := h0 ⟨σ, hσ⟩
  have hz : hm ((0 : X.H) ⟨σ, hσ⟩) = 0 := by
    ext a b; simp [hm]
  rw [hz] at hp
  have i : Fin N := ⟨0, X.pos⟩
  have := hp.2 (x := Finsupp.single i (1 : ℂ)) (by simp)
  simp at this

lemma dir_smul (X : Setup K N) (x : X.H) {t : ℝ} (ht : 0 < t) : dir X (t • x) = dir X x := by
  unfold dir
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

lemma isCompact_dir_image_and_subset_cone (X : Setup K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    IsCompact (dir X '' C) ∧ dir X '' C ⊆ X.cone := by
  refine ⟨hC.image_of_continuousOn ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := fun h => zero_not_cone X (h ▸ hCc hx)
    exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_id).continuousWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h => zero_not_cone X (h ▸ hCc hx)
    exact cone_smul X (hCc hx) (inv_pos.2 (norm_pos_iff.2 hx0))

end ArtinGaloisProofs.ThetaIntegralUnfolding
