import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.ConvolutionOfWords
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma R_word (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (hI : ∀ (α F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r), IsAdelicTestFunction₂ Sg α → HasContinuousRightDerivatives 1 F → Z.R α (der [a] F) = Z.R (fun h => -(der [a] α h)) F)
    (hT : ∀ (α : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))), IsAdelicTestFunction₂ Sg α → IsAdelicTestFunction₂ Sg (ev s α))
    (α : RamanujanSelberg.G k r → ℂ) (hα : IsAdelicTestFunction₂ Sg α) (n : ℕ) (F : RamanujanSelberg.G k r → ℂ) (hF : HasContinuousRightDerivatives n F) :
    ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ n → ∀ (c : ℂ) (m : List (LieAlgebraBasisIndex k r)),
      Z.R (ev [(c, m)] α) (der l F) = Z.R (ev [(c * (-1) ^ l.length, l.reverse ++ m)] α) F := by
  intro l
  induction l with
  | nil => intro _ c m; simp only [List.length_nil, pow_zero, mul_one, List.reverse_nil, List.nil_append]; rfl
  | cons a l ih =>
    intro hl c m
    have hl' : l.length < n := by simp at hl; omega
    have hcr : HasContinuousRightDerivatives 1 (der l F) := by
      intro l' hl''
      rw [← der_append]
      exact ⟨(hF _ (by simp; omega)).1, fun h => (hF _ (by simp; omega)).2 (by rw [List.length_append]; omega)⟩
    rw [show der (a :: l) F = der [a] (der l F) from rfl, hI _ _ a (hT α [(c, m)] hα) hcr, neg_derivative_evalWords_singleton α hα.1 a c m,
      ih hl'.le]
    have e : ((-c * (-1) ^ l.length, l.reverse ++ a :: m) : ℂ × List (LieAlgebraBasisIndex k r)) =
        (c * (-1) ^ (a :: l).length, (a :: l).reverse ++ m) := Prod.ext (by simp [pow_succ]) (by simp)
    rw [e]

lemma R_ker_ev (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (hT : ∀ (α : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))), IsAdelicTestFunction₂ Sg α → IsAdelicTestFunction₂ Sg (ev s α))
    (α : RamanujanSelberg.G k r → ℂ) (hα : IsAdelicTestFunction₂ Sg α) (F : RamanujanSelberg.G k r → ℂ) (hF : Continuous F) (g : RamanujanSelberg.G k r) :
    ∀ s : List (ℂ × List (LieAlgebraBasisIndex k r)), Z.R (ev s α) F g = (s.map fun q => Z.R (ev [q] α) F g).sum := by
  intro s
  induction s with
  | nil =>
    have e : ev ([] : List (ℂ × List (LieAlgebraBasisIndex k r))) α = fun _ => 0 := rfl
    rw [e]; simp [Fix.R]
  | cons q s ih =>
    have e : ev (q :: s) α = fun x => ev [q] α x + ev s α x := by
      funext x; rw [ev_cons]; simp [ev]
    have t1 := hT α [q] hα
    have t2 := hT α s hα
    rw [e, R_kernel_add Z _ _ F (continuous_of_Smo t1.1) t1.2.2.1 (continuous_of_Smo t2.1) t2.2.2.1 hF, ih]
    simp

end ArtinGaloisProofs.CapelliSmoothing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.integrationByParts_of_single_of_testDerivatives : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.IntegrationByPartsSingle → ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.TDL → ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.CapelliIntegrationByParts := by
  intro h1 h2 k _ _ r Z hr
  refine ⟨r, fun Sg p cj u α hα => ?_⟩
  have hI := fun (α F : RamanujanSelberg.G k r → ℂ) (a : ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex k r) (hα : ArtinGalois.AdelicMeasuresSpectralDensities.IsAdelicTestFunction₂ Sg α) (hF : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.HasContinuousRightDerivatives 1 F) =>
    h1 k r Z hr Sg α F a hα hF
  have hT : ∀ (α : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex k r))), ArtinGalois.AdelicMeasuresSpectralDensities.IsAdelicTestFunction₂ Sg α →
      ArtinGalois.AdelicMeasuresSpectralDensities.IsAdelicTestFunction₂ Sg (ArtinGaloisProofs.CapelliSmoothing.ev s α) := fun α s hα => h2 k r Z hr Sg α s hα
  refine ⟨ArtinGaloisProofs.CapelliSmoothing.ev ((ArtinGaloisProofs.CapelliSmoothing.capList p cj u).map fun q => (q.1 * (-1) ^ q.2.length, q.2.reverse)) α,
    hT α _ hα, fun f hf => ?_⟩
  have hcont : ∀ q ∈ ArtinGaloisProofs.CapelliSmoothing.capList (r := r) p cj u, Continuous (ArtinGalois.AdelicMeasuresSpectralDensities.der q.2 f) :=
    fun q hq => (hf q.2 (ArtinGaloisProofs.CapelliSmoothing.capList_len p cj u q hq)).1
  have hf0 : Continuous f := (hf [] (Nat.zero_le _)).1
  have hcα := ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hα.1
  rw [ArtinGaloisProofs.CapelliSmoothing.cap_eq p cj u r f le_rfl hf]
  refine ⟨ArtinGaloisProofs.CapelliSmoothing.ev_cont _ f hcont, ?_⟩
  funext g
  rw [ArtinGaloisProofs.CapelliSmoothing.R_fun_ev Z α hcα hα.2.2.1 _ f hcont g, ArtinGaloisProofs.CapelliSmoothing.R_ker_ev Z Sg hT α hα f hf0 g, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  have e1 := ArtinGaloisProofs.CapelliSmoothing.R_word Z Sg hI hT α hα r f hf q.2 (ArtinGaloisProofs.CapelliSmoothing.capList_len p cj u q hq) 1 []
  have e0 : ArtinGaloisProofs.CapelliSmoothing.ev [((1 : ℂ), ([] : List (ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex k r)))] α = α := by
    funext x; simp [ArtinGaloisProofs.CapelliSmoothing.ev, ArtinGalois.AdelicMeasuresSpectralDensities.der]
  rw [e0] at e1
  have e2 : ArtinGaloisProofs.CapelliSmoothing.ev [(q.1 * (-1) ^ q.2.length, q.2.reverse)] α =
      fun x => q.1 * ArtinGaloisProofs.CapelliSmoothing.ev [(1 * (-1) ^ q.2.length, q.2.reverse ++ [])] α x := by
    funext x; simp [ArtinGaloisProofs.CapelliSmoothing.ev]; ring
  simp only [Function.comp]
  rw [e2, ArtinGaloisProofs.CapelliSmoothing.R_kernel_smul, e1]
