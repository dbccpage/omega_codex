import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.Holomorphy

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant (norm_addChar_apply continuous_addChar_rclike addChar_map_add₂)

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem bdK (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) : ∃ B : ℝ, ∀ o, IsUnitaryGL o → ‖f o‖ ≤ B := by
  obtain ⟨A, r, h⟩ := k3 𝕜 n L 0 0
  obtain ⟨B, hB⟩ := (h L (fun i _ => ⟨rfl, by simp⟩) f hf).1
  exact ⟨B, fun o ho => hB [] (by simp) o ho⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem integrable_jacquetIntegrand (k3 : SmoothNormPolynomialGrowth) (gk : ArchimedeanRankinSelberg.JacquetIntegralConvergenceBound) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (c : 𝕜) (L : List CharacterEntry) (hl : L.length = n)
    (hp : L.Pairwise (fun x y => y.2.re < x.2.re)) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) :
    Integrable (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) := by
  obtain ⟨C, h⟩ := gk 𝕜 μ hμ n L hl hp
  obtain ⟨B, hB⟩ := bdK k3 L f hf
  have I := (h f hf B hB).1
  refine I.mono (I.aestronglyMeasurable.mul
    (continuous_addChar_rclike.comp (continuous_const.mul (sup_cont.comp UnipotentGroupHaarMeasure.nN_cont)).neg).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_addChar_apply, mul_one]

theorem big (k3 : SmoothNormPolynomialGrowth) (gk : ArchimedeanRankinSelberg.JacquetIntegralConvergenceBound) (ndp : St_Ndp) (rs : LastColumnRestrictionBounds) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (c : 𝕜)
    (hm : IsLam (n := m) μ c (lam μ c)) (hm1 : IsLam (n := m + 1) μ c (lam μ c)) (x₁ : CharacterEntry) (X : List CharacterEntry) (hl : X.length = m)
    (hp : (x₁ :: X).Pairwise (fun x y => y.2.re < x.2.re)) (G : GL (Fin (m + 1)) 𝕜 → ℂ) (hG : G ∈ NormalisedPrincipalSeries (x₁ :: X)) :
    lam μ c (x₁ :: X) G = ∫ x, lam μ c X (lastColumnRestriction G x) * ek (-(c * sup 0 (uc x))) ∂(Measure.pi fun _ => μ) := by
  obtain ⟨e, he, hs⟩ := ndp 𝕜 μ m hμ
  have I1 := integrable_jacquetIntegrand k3 gk μ hμ c (x₁ :: X) (by simp [hl]) hp G hG
  rw [hm1.int _ G hG I1]
  unfold UnipotentIntegral₂
  let K : (Fin m → 𝕜) × ({p : Fin m × Fin m // p.1 < p.2} → 𝕜) → ℂ := fun z =>
    G (dlo (wl m * nN z.2) * (sg (m + 1))⁻¹ * uc z.1) * ek (-(c * (sup 0 (nN z.2) + sup 0 (uc z.1))))
  have hK : (fun y => G (wl (m + 1) * nN y) * ek (-(c * sup 0 (nN y)))) = K ∘ e := by
    funext y
    show _ = G _ * ek _
    rw [(hs y).1, (hs y).2]
  have IK : Integrable K ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (he.integrable_comp_emb e.measurableEmbedding).1 (hK ▸ I1)
  rw [hK]
  show ∫ y, K (e y) ∂_ = _
  rw [he.integral_comp' K, integral_prod K IK]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have mem := (rs 𝕜 m x₁ X).1 G hG x
  rw [hm.int X _ mem (integrable_jacquetIntegrand k3 gk μ hμ c X hl (List.pairwise_cons.1 hp).2 _ mem)]
  unfold UnipotentIntegral₂
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show G _ * ek _ = _
  beta_reduce
  rw [rsp_apply_wl_mul_nN, mul_add, neg_add, addChar_map_add₂]
  ring

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
