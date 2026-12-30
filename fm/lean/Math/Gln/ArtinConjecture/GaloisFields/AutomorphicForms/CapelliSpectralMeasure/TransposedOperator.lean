import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.CompactSupportDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma convolution_derivativeWord_eq_transpose (Z : Fix k r) (hRI : Z.μ.IsMulRightInvariant) (α : RamanujanSelberg.G k r → ℂ) (hα : IsSmoothAtInfinity₃ α ∧ HasCompactSupport α)
    (n : ℕ) (F : RamanujanSelberg.G k r → ℂ) (hF : HasContinuousRightDerivatives n F) :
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
    rw [show der (a :: l) F = der [a] (der l F) from rfl, integration_by_parts_single_of_smooth_compact Z ∅ _ _ a (sc_ev α hα [(c, m)]) hcr hRI,
      neg_derivative_evalWords_singleton α hα.1 a c m, ih hl'.le]
    have e : ((-c * (-1) ^ l.length, l.reverse ++ a :: m) : ℂ × List (LieAlgebraBasisIndex k r)) =
        (c * (-1) ^ (a :: l).length, (a :: l).reverse ++ m) := Prod.ext (by simp [pow_succ]) (by simp)
    rw [e]

lemma convolution_evalWords_eq_sum (Z : Fix k r) (α : RamanujanSelberg.G k r → ℂ) (hα : IsSmoothAtInfinity₃ α ∧ HasCompactSupport α) (F : RamanujanSelberg.G k r → ℂ)
    (hF : Continuous F) (g : RamanujanSelberg.G k r) :
    ∀ s : List (ℂ × List (LieAlgebraBasisIndex k r)), Z.R (ev s α) F g = (s.map fun q => Z.R (ev [q] α) F g).sum := by
  intro s
  induction s with
  | nil =>
    have e : ev ([] : List (ℂ × List (LieAlgebraBasisIndex k r))) α = fun _ => 0 := rfl
    rw [e]; simp [Fix.R]
  | cons q s ih =>
    have e : ev (q :: s) α = fun x => ev [q] α x + ev s α x := by
      funext x; rw [ev_cons]; simp [ev]
    have t1 := sc_ev α hα [q]
    have t2 := sc_ev α hα s
    rw [e, R_kernel_add Z _ _ F (continuous_of_Smo t1.1) t1.2 (continuous_of_Smo t2.1) t2.2 hF, ih]
    simp

def transposedCapelliWords (p : InfinitePlace k) (cj : Bool) (u : ℂ) : List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  (capList p cj u).map fun q => (q.1 * (-1) ^ q.2.length, q.2.reverse)

lemma convolution_capelli_integration_by_parts (Z : Fix k r) (hRI : Z.μ.IsMulRightInvariant) (α : RamanujanSelberg.G k r → ℂ) (hα : IsSmoothAtInfinity₃ α ∧ HasCompactSupport α)
    (p : InfinitePlace k) (cj : Bool) (u : ℂ) (f : RamanujanSelberg.G k r → ℂ) (hf : HasContinuousRightDerivatives r f) :
    Continuous (cap p cj u f) ∧ Z.R α (cap p cj u f) = Z.R (ev (transposedCapelliWords p cj u) α) f := by
  have hcont : ∀ q ∈ capList (r := r) p cj u, Continuous (der q.2 f) :=
    fun q hq => (hf q.2 (capList_len p cj u q hq)).1
  have hf0 : Continuous f := (hf [] (Nat.zero_le _)).1
  rw [cap_eq p cj u r f le_rfl hf]
  refine ⟨ev_cont _ f hcont, ?_⟩
  funext g
  rw [R_fun_ev Z α (continuous_of_Smo hα.1) hα.2 _ f hcont g, transposedCapelliWords, convolution_evalWords_eq_sum Z α hα f hf0 g, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  have e1 := convolution_derivativeWord_eq_transpose Z hRI α hα r f hf q.2 (capList_len p cj u q hq) 1 []
  have e0 : ev [((1 : ℂ), ([] : List (LieAlgebraBasisIndex k r)))] α = α := by
    funext x; simp [ev, der]
  rw [e0] at e1
  have e2 : ev [(q.1 * (-1) ^ q.2.length, q.2.reverse)] α =
      fun x => q.1 * ev [(1 * (-1) ^ q.2.length, q.2.reverse ++ [])] α x := by
    funext x; simp [ev]; ring
  simp only [Function.comp]
  rw [e2, R_kernel_smul, e1]

end ArtinGaloisProofs.CapelliSmoothing
