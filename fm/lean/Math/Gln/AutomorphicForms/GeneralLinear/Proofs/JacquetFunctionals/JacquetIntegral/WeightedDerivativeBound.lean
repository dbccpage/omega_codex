import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.IntegrationByParts

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ss (x : Fin n → 𝕜) : 𝕜 := ∑ b, if b.val = 0 then x b else 0

theorem ss_add_smul (x v : Fin n → 𝕜) (t : ℝ) : ss (x + t • v) = ss x + t • ss v := by
  unfold ss
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem firstCoordinate_single (b : Fin n) (w : 𝕜) : ss (Pi.single b w) = if b.val = 0 then w else 0 := by
  unfold ss
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem continuous_firstCoordinate : Continuous (ss : (Fin n → 𝕜) → 𝕜) := by
  unfold ss
  refine continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact continuous_apply b
  · exact continuous_const

theorem ek_neg_mul_add_smul (c a w : 𝕜) (t : ℝ) : ek (-(c * (a + t • w))) = ek (-(c * a)) * exp (t * (2 * Real.pi * I * dd 𝕜 * (RCLike.re (-(c * w)) : ℝ))) := by
  unfold ek; rw [← Complex.exp_add]; congr 1
  have : RCLike.re (-(c * (a + t • w))) = RCLike.re (-(c * a)) + t * RCLike.re (-(c * w)) := by
    rw [RCLike.real_smul_eq_coe_mul]
    have : -(c * (a + (t : 𝕜) * w)) = -(c * a) + (t : 𝕜) * (-(c * w)) := by ring
    rw [this, map_add, RCLike.re_ofReal_mul]
  rw [this]; push_cast; ring

theorem norm_addChar₅ (a : 𝕜) : ‖ek a‖ = 1 := by
  unfold ek; rw [Complex.norm_exp]; simp

theorem continuous_archimedeanAddChar : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

theorem hasDerivAt_mul_character_line (c : 𝕜) (p : (Fin n → 𝕜) → ℝ) (v x : Fin n → 𝕜) (hp : ∀ t : ℝ, p (x + t • v) = p x) :
    HasDerivAt (fun t : ℝ => (p (x + t • v) : ℂ) * ek (-(c * ss (x + t • v)))) ((2 * Real.pi * I * dd 𝕜 * (RCLike.re (-(c * ss v)) : ℝ)) * ((p x : ℂ) * ek (-(c * ss x)))) 0 := by
  set κ : ℂ := 2 * Real.pi * I * dd 𝕜 * (RCLike.re (-(c * ss v)) : ℝ) with hκ
  have e : (fun t : ℝ => (p (x + t • v) : ℂ) * ek (-(c * ss (x + t • v)))) = fun t : ℝ => ((p x : ℂ) * ek (-(c * ss x))) * exp (t * κ) := by
    funext t; rw [hp, ss_add_smul, ek_neg_mul_add_smul]; ring
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * κ) κ 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const κ
  have h2 := (h1.cexp).const_mul ((p x : ℂ) * ek (-(c * ss x)))
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
  rw [mul_comm κ]; exact h2

theorem wt (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (dres : RestrictionFunctionalDerivative) (nxi : JapaneseBracketWeightIntegrable) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (M : List CharacterEntry)
    (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (hμ : IsSelfDualMeasure μ) (hl : Ctk (NormalisedPrincipalSeries M) l) (hD : HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n)) (F : GL (Fin (n + 1)) 𝕜 → ℂ) (hF : F ∈ NormalisedPrincipalSeries (n := n + 1) M)
    (b : Fin n) (w : 𝕜) (p : (Fin n → 𝕜) → ℝ) (hpc : Continuous p) (hpb : ∀ x, |p x| ≤ 1 + ‖x‖) (hpv : ∀ x (t : ℝ), p (x + t • (Pi.single b w : Fin n → 𝕜)) = p x) :
    Integrable (fun x => (p x : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x))))) (Measure.pi fun _ => μ) ∧
    ∫ x, (p x : ℂ) * (l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b w)) F) x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x)))) ∂(Measure.pi fun _ => μ) =
      (if b.val = 0 then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * w) : ℝ) else 0) * ∫ x, (p x : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x)))) ∂(Measure.pi fun _ => μ) := by
  have := hμ.1
  simp only [superdiagonal_rowUnipotent]
  change Integrable (fun x => (p x : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * ss x)))) (Measure.pi fun _ => μ) ∧
    ∫ x, (p x : ℂ) * (l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b w)) F) x) * ek (-(c * ss x))) ∂(Measure.pi fun _ => μ) =
      (if b.val = 0 then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * w) : ℝ) else 0) * ∫ x, (p x : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * ss x))) ∂(Measure.pi fun _ => μ)
  have hF' : li (JacquetFunctionals.rwM (Pi.single b w)) F ∈ NormalisedPrincipalSeries (n := n + 1) M := (k1d 𝕜 (n + 1) M F F hF hF).2.1 _
  obtain ⟨N, C, hD⟩ := hD
  obtain ⟨A, r, hk⟩ := k3 𝕜 (n + 1) M 0 N
  have hN : IsNearExponentList (n + 1) M 0 M := by intro i _; simp
  obtain ⟨B, hB⟩ := (hk M hN F hF).1
  obtain ⟨B', hB'⟩ := (hk M hN _ hF').1
  have := core μ (fun x => l (JacquetFunctionals.res F x)) (fun x => l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b w)) F) x)) (fun x => (p x : ℂ) * ek (-(c * ss x)))
    (fun x => nx x ^ (-DegreeMulRankAddOne 𝕜 n)) (Pi.single b w) (2 * Real.pi * I * dd 𝕜 * (RCLike.re (-(c * ss (Pi.single b w : Fin n → 𝕜))) : ℝ)) (C * B) (C * B')
    (nxi 𝕜 μ n hμ.1) (dres 𝕜 n M l hl F hF).1 (dres 𝕜 n M l hl _ hF').1
    ((Complex.continuous_ofReal.comp hpc).mul (continuous_archimedeanAddChar.comp (continuous_const.mul continuous_firstCoordinate).neg))
    (hD F hF B hB) (hD _ hF' B' hB') (fun x => by rw [norm_mul, norm_addChar₅, mul_one, Complex.norm_real]; exact hpb x)
    (fun x => (dres 𝕜 n M l hl F hF).2 x _) (fun x => hasDerivAt_mul_character_line c p _ x (hpv x))
  obtain ⟨i1, _, e⟩ := this
  have c1 : ∀ G : GL (Fin (n + 1)) 𝕜 → ℂ, (fun x => (p x : ℂ) * (l (JacquetFunctionals.res G x) * ek (-(c * ss x)))) = fun x => l (JacquetFunctionals.res G x) * ((p x : ℂ) * ek (-(c * ss x))) := by
    intro G; funext x; ring
  rw [c1, c1]
  refine ⟨i1, ?_⟩
  rw [e, firstCoordinate_single]
  congr 1
  split_ifs
  · rw [map_neg]; push_cast; ring
  · simp

end GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
