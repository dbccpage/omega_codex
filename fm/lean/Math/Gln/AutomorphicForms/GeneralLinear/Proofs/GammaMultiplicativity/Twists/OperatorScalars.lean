import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.CharacterNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistOperatorScalars
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem q_gt (v : Pl k) : 1 < q v := by
  unfold q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)

theorem twist_integral_operator (hc : AdelicGLComponentProperties k n) (v : Pl k) (μ : Measure (v.adicCompletion k)) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (η : CharactersOfLevelTrivialAt v ϖ t)
    (θ : (Ad k)ˣ →* ℂ) (hθ : IsChar θ) (hcu : ∀ x, cu θ v x = ((η.1 x)⁻¹ : ℂˣ)) (F : G k n → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (c : ℂ) (g : G k n)
    (h : LocalMatrixIntegral μ (finitePlaceEmbedding v) Ψ (fun g => F g * θ (GeneralLinearGroup.det g)) g = c * (F g * θ (GeneralLinearGroup.det g))) :
    LocalMatrixIntegral μ (finitePlaceEmbedding v) Ψ (localDetTwist v η F) g = c * localDetTwist v η F g := by
  set A := cx v η.1⁻¹ (GeneralLinearGroup.det (gv v g)) with hA
  set T := θ (GeneralLinearGroup.det g) with hT
  have T0 : T ≠ 0 := fun h0 => by have := hθ.abs (GeneralLinearGroup.det g); rw [← hT, h0] at this; simp at this
  have key : ∀ y, localDetTwist v η F (g * finitePlaceEmbedding v y) = (A / T) * (F (g * finitePlaceEmbedding v y) * θ (GeneralLinearGroup.det (g * finitePlaceEmbedding v y))) := by
    intro y
    have e1 : θ (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n)) = ((η.1 (GeneralLinearGroup.det y))⁻¹ : ℂˣ) := by
      rw [GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.det_jFin]; exact hcu _
    have e2 : cx v η.1⁻¹ (GeneralLinearGroup.det y) = ((η.1 (GeneralLinearGroup.det y))⁻¹ : ℂˣ) := rfl
    unfold localDetTwist
    rw [map_mul, (hc.jF v y).2.1, map_mul, map_mul, map_mul, map_mul, e1, e2, ← hA, ← hT]
    field_simp
  have e : (fun x => ex0 (fun y => localDetTwist v η F (g * finitePlaceEmbedding v y)) x * Ψ x) =
      fun x => (A / T) * (ex0 (fun y => (fun g => F g * θ (GeneralLinearGroup.det g)) (g * finitePlaceEmbedding v y)) x * Ψ x) := by
    funext x
    unfold ex0
    split_ifs
    · beta_reduce; rw [key]; ring
    · simp
  unfold LocalMatrixIntegral at h ⊢
  rw [e, integral_const_mul, h]
  unfold localDetTwist
  rw [← hA]
  field_simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ClassAdmissibility.ClassRightTranslate → IwahoriForms.TwistPreservesRank → IwahoriForms.TwistMapsClassToClass → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalZetaFunction.SeriesQuotientWithOrders → LaurentIdentityOfConvergentSums → TwistedOrderGivesRationalSeries := by
  intro _ hcmp _ hclX htwN hclT hgs1 hgs2 hgso hhsl k _ _ _ _ v μ _ ϖ t f φ η o _ hφ ⟨θ, f', hθ, hcu, htw, hgs⟩
  have hn := htwN k f f' θ htw
  obtain ⟨n, pos, φ₀, h₀⟩ := f
  obtain ⟨n', pos', φ₁, h₁⟩ := f'
  dsimp only at hn
  subst hn
  have T : ∀ F, InCuspidalClass ⟨n', pos, φ₀, h₀⟩ F → InCuspidalClass ⟨n', pos, φ₁, h₁⟩ (fun g => F g * θ (GeneralLinearGroup.det g)) :=
    fun F hF => hclT k n' pos φ₀ φ₁ h₀ h₁ θ F hθ htw hF
  obtain ⟨ψ, c, hψ, he⟩ := hgs1 k v μ ⟨n', pos, φ₁, h₁⟩ _ (T φ hφ)
  have G := hgs2 k v μ ⟨n', pos, φ₁, h₁⟩ ψ c hψ he
  obtain ⟨P, Q, σ, hP, hQ, ho, hs⟩ := hgso k v μ ⟨n', pos, φ₁, h₁⟩ o c _ (T φ hφ) hgs G
  refine ⟨c, P, Q, ⟨G.1, fun x₀ => ?_⟩, hP, hQ, ho, hhsl (q v) σ n' c P Q (q_gt v) G.1 hs⟩
  filter_upwards [G.2 _ (T _ (hclX k ⟨n', pos, φ₀, h₀⟩ φ (finitePlaceEmbedding v x₀) hφ))] with R hR e g
  exact twist_integral_operator (hcmp k n') v μ η θ hθ hcu _ _ _ g (hR e g)

end GeneralLinearForms.Proofs₂.TwistOperatorScalars
