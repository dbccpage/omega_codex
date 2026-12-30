import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.ArchimedeanTransport
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {N : ℕ} [IsTotallyComplex k]

def ιL (a : AutomorphicRepresentationsGL.CP k × I0 N) : LieAlgebraBasisIndex k N := (a.1.1, a.2)

theorem Q_eq (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (b : AutomorphicRepresentationsGL.CP k × I0 N) (t : ℝ) :
    e.symm (ComplexPlacesEmbedding k N (Q b t)) = complexPlaceInclusion₂ (ιL b).1 (Matrix.isUnit_exp ((t : ℂ) • (ιL b).X)).unit := by
  apply e.injective
  rw [e.apply_symm_apply, equiv_complexPlaceEmbedding e he]
  rfl

def ArchimedeanRestriction (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (F : RamanujanSelberg.G k N → ℂ) (g : RamanujanSelberg.G k N) : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N → ℂ :=
  fun c => F (g * e.symm (ComplexPlacesEmbedding k N c))

theorem derl_HF_eq_der_map (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (F : RamanujanSelberg.G k N → ℂ) (g : RamanujanSelberg.G k N)
    (l : List (AutomorphicRepresentationsGL.CP k × I0 N)) : iteratedBasisDeriv l (ArchimedeanRestriction e F g) = fun c => der (l.map ιL) F (g * e.symm (ComplexPlacesEmbedding k N c)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    funext c
    show deriv (fun t => iteratedBasisDeriv l (ArchimedeanRestriction e F g) (c * Q b t)) 0 = _
    rw [ih]
    simp only [map_mul, ← mul_assoc, Q_eq e he]
    rfl

theorem isSmoothAlongBasis_archimedeanRestriction (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (F : RamanujanSelberg.G k N → ℂ) (hs : IsSmoothAtInfinity₃ F) (g : RamanujanSelberg.G k N) :
    IsSmoothAlongBasis (ArchimedeanRestriction e F g) := fun l => by
  rw [derl_HF_eq_der_map e he]
  refine ⟨((hs _).1).comp (continuous_const.mul (e.symm.continuous.comp continuous_Yh)), fun b c => ?_⟩
  have := (hs (l.map ιL)).2 (ιL b) (g * e.symm (ComplexPlacesEmbedding k N c))
  convert this using 2 with t
  show der (l.map ιL) F (g * e.symm (ComplexPlacesEmbedding k N (c * Q b t))) = _
  simp only [map_mul, ← mul_assoc, Q_eq e he]

def hC (y : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N := fun w => GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) y

theorem hC_mul (a b : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) : hC (a * b) = hC a * hC b := by
  funext w; simp [hC]

theorem hC_one : hC (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) = 1 := by
  funext w; simp [hC]

theorem tG_eq_Yh_of_pF_eq_one (y : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (hy : LocalHarmonicAnalysis.FlathNumberField.pF y = 1) : LocalHarmonicAnalysis.FlathNumberField.tG y = ComplexPlacesEmbedding k N (hC y) := by
  rw [complexPlacesEmbedding_apply]
  refine Prod.ext (Prod.ext (realPlaces_pi_subsingleton _ _) rfl) ?_
  show (LocalHarmonicAnalysis.FlathNumberField.tG y).2 = (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  exact hy

theorem iteratedDifference_transport (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (F : RamanujanSelberg.G k N → ℂ) (z : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))
    (l : List (GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))) (hl : ∀ y ∈ l, LocalHarmonicAnalysis.FlathNumberField.pF y = 1) :
    EisensteinContinuation.K.IteratedDifference₅ (l.map fun y u => u * y) (fun y => F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG (z * y)))) 1 =
      EisensteinContinuation.K.IteratedDifference₅ ((l.map hC).map fun c u => u * c) (ArchimedeanRestriction e F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG z))) 1 := by
  let P : ℕ → GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) → ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N → Prop := fun _ a b => LocalHarmonicAnalysis.FlathNumberField.pF a = 1 ∧ hC a = b
  have hf : ∀ (j : ℕ) (a : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (b : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N), j ≤ l.length → P j a b →
      F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG (z * a))) = ArchimedeanRestriction e F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG z)) b := fun _ a b _ h => by
    simp only [ArchimedeanRestriction]
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, map_mul, tG_eq_Yh_of_pF_eq_one a h.1, h.2]
  have h2 : List.Forall₂ (fun (s : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) → GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))
      (t : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N → ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N) => ∀ j a b, P j a b → P (j + 1) (s a) (t b))
      (l.map fun y u => u * y) ((l.map hC).map fun c u => u * c) := by
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun y hy j a b h => ⟨?_, ?_⟩
    · show LocalHarmonicAnalysis.FlathNumberField.pF (a * y) = 1
      rw [map_mul, h.1, hl y hy, one_mul]
    · show hC (a * y) = b * hC y
      rw [hC_mul, h.2]
  have key := EisensteinContinuation.K.iteratedDifference_eq_of_forall2 (f := fun y => F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG (z * y))))
    (g := ArchimedeanRestriction e F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG z))) P l.length (fun _ _ _ h => h) hf h2
  exact key 0 1 1 (by simp) ⟨map_one _, hC_one⟩

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
