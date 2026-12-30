import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovFourierDecay

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace KirillovConstruction
open DerivativeWords Fam
open SmoothVectorOrbitMap (Bump ht kirillovFourierIntegral)
open scoped RealInnerProductSpace

def Bd (ρ : ℕ → ℕ) (C : ℕ → ℝ) (φ φ' : AdelicBoundedContinuous k (m + 1)) : Prop := ∀ r t A, ‖t‖ ≤ 1 → IsSobolevNormLe (ρ r) t A φ → IsSobolevNormLe r t (C r * A) φ'
def One {Y : Type} (e : Y → Y → ℝ) (c : Y → GL (Fin (m + 1)) (EE k)) (b : Y → ℂ) (τ : Y → ArchimedeanMatrix₂ k (m + 1)) : Prop :=
  ∃ ρ C, ∀ V w, Spc V → w ∈ V → IsSmoothVector₃ w → ∃ w' ∈ V, IsSmoothVector₃ w' ∧ Bd ρ C w w' ∧
    ∀ (l : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ) x, (∀ u, ∀ v ∈ V, l (pE k _ (c u) v) = 𝐞 (e u x) • l v) → l w' = b x • l (orb w (τ x))

variable [AdeleTopologyProperties k] (H : St_lie k) (N : SobolevNormRules k)
include H
theorem wd_le (L : List (ArchimedeanMatrix₂ k (m + 1))) : ∃ K, 0 ≤ K ∧ ∀ ψ A, IsSmoothVector₃ ψ → IsSobolevNormLe L.length 1 A ψ → ‖wd L ψ‖ ≤ K * A := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨1, zero_le_one, fun ψ A _ h => (norm_le_of_sobolevBound h).trans_eq (one_mul A).symm⟩
  | append_singleton L X ih =>
    obtain ⟨K, K0, hK⟩ := ih
    refine ⟨K * ‖X‖, by positivity, fun ψ A s h => ?_⟩
    rw [List.length_append] at h
    have := wordNormBound_deriv H s h X
    rw [lastDiag_one, one_mul] at this
    rw [wd_app, mul_assoc]
    exact hK _ _ ((H.sm _ _ s).1 _) this

include N
theorem ki {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {c : X → GL (Fin (m + 1)) (EE k)} {b : X → ℂ} {τ : X → ArchimedeanMatrix₂ k (m + 1)} {K : ℝ} (c1 : Continuous c) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖))
    (c3 : ∀ u, IsUnipotentFromRow m (c u)) (hb : Bump b τ) (hP : ∀ x, dl 0 * (τ x - 1) = τ x - 1) : One (fun u x => ⟪u, x⟫) c b τ := by
  let d := Module.finrank ℝ X + 1
  choose C C0 hC using fun r => decay H hP N (2 * r + d) r b hb
  have iq : Integrable fun u : X => ((1 + ‖u‖) ^ d)⁻¹ := (integrable_one_add_norm (r := (d : ℝ)) (by simp [d])).congr
    (.of_forall fun u => by simp only; rw [Real.rpow_neg (by positivity), Real.rpow_natCast])
  refine ⟨fun r => r + (2 * r + d), fun r => (∫ u : X, ((1 + ‖u‖) ^ d)⁻¹) * (K ^ (2 * r) * C r), fun V w hV hw s => ?_⟩
  have a2 : ∀ g, ∀ v ∈ V, RightTranslationOperator₂ (jE g) v ∈ V := fun g v h => (hV.2 v h).2 g
  have s0 := fun u => (sm volume H (bump_eb hb u) s).1
  have s1 := fun u => (H.sm _ _ (s0 u)).2.1 (c u)
  have bd : ∀ r t A u, ‖t‖ ≤ 1 → IsSobolevNormLe (r + (2 * r + d)) t A w →
      IsSobolevNormLe r t (((1 + ‖u‖) ^ d)⁻¹ * (K ^ (2 * r) * C r * A)) (RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w)) := fun r t A u ht a L l1 l2 => by
    have := N.mv m r t _ _ (c u) (smoothVector_smul₃ H (s0 u) _) ht (.inl (c3 u)) (hC r w t A u s ht a) L l1 l2
    rw [map_smul, wd_smul H (s1 u), norm_smul, norm_real, Real.norm_of_nonneg (by positivity), pow_add, mul_assoc] at this
    have n0 : 0 ≤ nm (c u) := by unfold nm; positivity
    have n1 : nm (c u) ≤ K * (1 + ‖u‖) := le_trans (show ‖(c u).val‖ + ‖(c u).inv‖ ≤ 1 + ‖(c u).val‖ + ‖(c u).inv‖ by linarith) (c2 u)
    rw [le_inv_mul_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n0 n1 _) (mul_nonneg (C0 r) (nonneg_of_sobolevBound a))).trans_eq ?_
    rw [mul_pow]; ring
  have it : ∀ L, Integrable fun u => wd L (RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w)) := fun L => by
    obtain ⟨A, hA⟩ := N.ex m (L.length + (2 * L.length + d)) w s
    obtain ⟨J, -, hJ⟩ := wd_le H L
    refine ((iq.mul_const _).const_mul J).mono' ?_ (.of_forall fun u => hJ _ _ (s1 u) (bd _ 1 A u ?_ hA))
    · have c4 := Units.continuous_val.comp c1
      have := cont (β := fun z : X × X => eb z.1 b z.2) (F := fun z => wd L (orb w ((c z.1).val * τ z.2)))
        (Continuous.mul (by simp only [lu, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]; fun_prop) (hb.1.continuous.comp continuous_snd))
        fun z hz => by
          have hz := hb.2.2 _ (tsupport_comp_subset_preimage b continuous_snd (tsupport_mul_subset_right hz))
          exact ContinuousAt.comp (g := fun y => wd L (orb w y)) (at_unit ((H.sm _ w s).2.2 L) ((c z.1).isUnit.mul hz.1) 0).continuousAt
            ((c4.comp continuous_fst).continuousAt.mul (ContinuousAt.comp (g := τ) (hz.2 0).continuousAt continuousAt_snd))
      refine (this.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr (.of_forall fun u => ?_)
      have b1 : Bump b fun x => (c u).val * τ x := ⟨hb.1, hb.2.1, fun x hx =>
        ⟨(c u).isUnit.mul (hb.2.2 x hx).1, fun r => contDiffAt_const.mul ((hb.2.2 x hx).2 r)⟩⟩
      refine ((sm volume H (bump_eb b1 u) s).2 L).symm.trans (congrArg _ ?_)
      rw [fam, fam, ← ContinuousLinearMap.integral_comp_comm _ (integrable_bump_smul_orb volume (bump_eb hb u) s)]
      refine congrArg _ (funext fun x => ?_)
      have := SmoothVectorOrbitMap.orb_mul (pE k _) w (c u) 1 (τ x)
      rw [map_one, Units.val_one, mul_one] at this
      rw [map_smul]
      exact congrArg _ this
    · exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp⟩
  obtain ⟨i1, i2⟩ := H.int _ X volume _ s1 it
  refine ⟨_, SmoothVectorOrbitMap.int_mem V hV.1 fun u => a2 _ _ (mem volume hV hw), i1, fun r t A ht a L l1 l2 => ?_, fun l x e => ?_⟩
  · rw [i2, mul_assoc, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (iq.mul_const _) (.of_forall fun u => bd r t A u ht a L l1 l2)
  obtain ⟨v, hv⟩ := SmoothVectorOrbitMap.fam hb (smooth_iff_orbit_smooth.1 s)
  replace hv : ∀ x, v x = b x • orb w (τ x) := hv
  have i : Integrable (𝓕 (v : X → AdelicBoundedContinuous k (m + 1))) := SchwartzMap.fourier_coe v ▸ (𝓕 v).integrable
  refine (l.integral_comp_comm (it [])).symm.trans ?_
  rw [← map_smul, ← hv, ← v.integrable.fourierInv_fourier_eq i v.continuous.continuousAt, Real.fourierInv_eq_fourier_neg,
    SmoothVectorOrbitMap.four_clm l i, Real.fourier_eq, funext hv]
  simp only [four, inner_neg_right, neg_neg]
  exact congrArg _ (funext fun u => e u _ (mem volume hV hw))

theorem ki' {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (B : LinearMap.BilinForm ℝ Y) (nd : B.Nondegenerate)
    {c : Y → GL (Fin (m + 1)) (EE k)} {b : Y → ℂ} {τ : Y → ArchimedeanMatrix₂ k (m + 1)} {K : ℝ} (c1 : Continuous c) (K0 : 0 ≤ K) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖))
    (c3 : ∀ u, IsUnipotentFromRow m (c u)) (hb : Bump b τ) (hP : ∀ x, dl 0 * (τ x - 1) = τ x - 1) : One (fun u x => B u x) c b τ := by
  let e := Module.finBasis ℝ Y
  let p := (EuclideanSpace.equiv _ ℝ).trans e.equivFunL.symm
  let q := (EuclideanSpace.equiv _ ℝ).trans (B.dualBasis nd e).equivFunL.symm
  obtain ⟨ρ, C, h⟩ := ki H N (c := c ∘ q) (b := b ∘ p) (τ := τ ∘ p) (K := K * (1 + ‖q.toContinuousLinearMap‖)) (c1.comp q.continuous)
    (fun u => (c2 _).trans (by
      rw [mul_assoc]
      have := q.toContinuousLinearMap.le_opNorm u
      exact mul_le_mul_of_nonneg_left (by
        simp only [ContinuousLinearEquiv.coe_coe] at this; nlinarith [norm_nonneg u, norm_nonneg q.toContinuousLinearMap]) K0)) (fun _ => c3 _)
    ⟨hb.1.comp p.contDiff, hb.2.1.comp_homeomorph p.toHomeomorph, fun x hx => (hb.2.2 (p x)
      (tsupport_comp_subset_preimage _ p.continuous hx)).imp_right fun a r => (a r).comp x p.contDiff.contDiffAt⟩ fun _ => hP _
  refine ⟨ρ, C, fun V w a1 a2 a3 => (h V w a1 a2 a3).imp fun w' a => ⟨a.1, a.2.1, a.2.2.1, fun l x hl => ?_⟩⟩
  obtain ⟨x, rfl⟩ := p.surjective x
  refine a.2.2.2 l x fun u v hv => (hl _ v hv).trans ?_
  rw [show q u = _ from (B.dualBasis nd e).equivFun_symm_apply u.ofLp, show p x = _ from e.equivFun_symm_apply x.ofLp]
  simp [LinearMap.BilinForm.apply_dualBasis_left, PiLp.inner_apply, mul_comm]
end KirillovConstruction

end GeneralLinearForms.Growth
