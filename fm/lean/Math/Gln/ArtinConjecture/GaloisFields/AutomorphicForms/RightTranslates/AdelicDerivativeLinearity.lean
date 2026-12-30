import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.DerivativeLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem ιW_cont (w : InfinitePlace k) : Continuous (ιW (k := k) w) := by
  show Continuous fun x : ℂ => ((Pi.single w ((eW w).symm x) : InfiniteAdeleRing k), (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))
  exact ((continuous_single w).comp
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous).prodMk
    continuous_const

theorem complexPlaceEmbedding_continuous₂ (w : InfinitePlace k) : Continuous (complexPlaceInclusion₂ w : GL (Fin r) ℂ → RamanujanSelberg.G k r) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun M : GL (Fin r) ℂ => (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + ((M : Matrix (Fin r) (Fin r) ℂ) - 1).map (ιW w)
    exact continuous_const.add ((Units.continuous_val.sub continuous_const).matrix_map (ιW_cont w))
  · have e : (fun M : GL (Fin r) ℂ => (((complexPlaceInclusion₂ w M : RamanujanSelberg.G k r)⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) =
        fun M => (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (((M⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) - 1).map (ιW w) := by
      funext M; rw [← map_inv]; rfl
    rw [e]
    exact continuous_const.add ((Units.continuous_coe_inv.sub continuous_const).matrix_map (ιW_cont w))

theorem moLie : ArtinGalois.AutomorphicHeckeAnalysis.LieDerivativeRealLinear := by
  intro k _ _ _ r w F hF Y g
  let φ : GL (Fin r) ℂ → ℂ := fun M => F (g * complexPlaceInclusion₂ w M)
  let D : Fin r × Fin r × Bool → GL (Fin r) ℂ → ℂ := fun b M => RamanujanSelberg.lie (complexPlaceInclusion₂ w) (ElementaryDirection b) F (g * complexPlaceInclusion₂ w M)
  have hD : ∀ b M, HasDerivAt (fun t => φ (M * U (ElementaryDirection b) t)) (D b M) 0 := by
    intro b M
    have h := ((hF (w, b.1, b.2.1, b.2.2) rfl).2 (g * complexPlaceInclusion₂ w M)).hasDerivAt
    have e1 : (fun t => φ (M * U (ElementaryDirection b) t)) = fun t : ℝ => F (g * complexPlaceInclusion₂ w M * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) •
        LieAlgebraBasisIndex.X ((w, b.1, b.2.1, b.2.2) : LieAlgebraBasisIndex k r))).unit) := by
      funext t
      simp only [φ, map_mul, mul_assoc]
      rfl
    rw [e1]
    exact h
  have hC : ∀ b, Continuous (D b) := fun b =>
    (hF (w, b.1, b.2.1, b.2.2) rfl).1.comp (continuous_const.mul (complexPlaceEmbedding_continuous₂ w))
  have h := gl_lie φ D hD hC Y 1
  have e1 : (fun t => φ (1 * U Y t)) = fun t : ℝ => F (g * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) • Y)).unit) := by
    funext t; simp only [φ, one_mul]; rfl
  rw [e1] at h
  refine h.congr_deriv ?_
  simp only [D, map_one, mul_one, Fintype.sum_prod_type, Fintype.sum_bool, κb_apply, ElementaryDirection, if_true,
    Bool.false_eq_true, if_false, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end ArtinGaloisProofs.RightTranslatePreservesGood
