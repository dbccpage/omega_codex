import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.AdelicDeterminantLevel
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def f (X : Setup K N) (D : Set X.Z) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) : ℂ :=
  (X.slab D ×ˢ {z : X.Z | z.1 ∈ X.cone}).indicator (fun w : X.Z × X.Z =>
    ((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s * φ (w.1.2.out⁻¹ * w.2.2.out).val *
      X.ker w.1.1 w.2.1 1 (η' w.1.1 w.1.2.out) (η w.2.1 w.2.2.out)) w

def B (X : Setup K N) (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) : Set (X.Z × X.Z) :=
  {w | DoubleCoset.mk X.U X.U (w.1.2.out⁻¹ * w.2.2.out) = c}

def Cnt : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)

def Dens : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H)
  (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)), x ∈ X.cone → x' ∈ X.cone →
  (∀ v, β' (fun i => X.act g (v i)) = X.ρ false g *ᵥ β v) →
  ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) * X.ker x (X.act g x') 1 α β' = X.ker x x' g α β

def ConeModulusInvariance : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (g : GL (Fin N) K) (x : X.H)
  (a : FiniteAdelicGeneralLinear₂ K N), x ∈ X.cone → X.act g x ∈ X.cone ∧
    X.detProduct₂ (X.act g x) * Setup.adet (iK K N g * a) = X.detProduct₂ x * Setup.adet a

def AdelicDetProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N),
  (∀ a : FiniteAdelicGeneralLinear₂ K N, 0 < Setup.adet a) ∧ (∀ a b : FiniteAdelicGeneralLinear₂ K N, Setup.adet (a * b) = Setup.adet a * Setup.adet b) ∧
    ∀ u ∈ X.U, Setup.adet u = 1

theorem adelicDet_positive (a : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet a := by
  unfold Setup.adet
  refine finprod_induction (fun t : ℝ => 0 < t) one_pos (fun _ _ hx hy => mul_pos hx hy) fun w => ?_
  exact norm_pos_iff.mpr ((cpt w a).isUnit.map Matrix.detMonoidHom).ne_zero

def AdelicDetMulLevel : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N),
  (∀ a b : FiniteAdelicGeneralLinear₂ K N, Setup.adet (a * b) = Setup.adet a * Setup.adet b) ∧ ∀ u ∈ X.U, Setup.adet u = 1

theorem adelicDetProperties_of_adelicDetMulLevel (h : AdelicDetMulLevel) : AdelicDetProperties := fun K _ _ N X => ⟨adelicDet_positive, (h K N X).1, (h K N X).2⟩

theorem adelicDetMulLevel_holds : AdelicDetMulLevel := fun _ _ _ _ X => ⟨adelicDet_map_mul, adet_eq_one_of_mem_level X⟩

theorem adelicDetProperties_holds : AdelicDetProperties := adelicDetProperties_of_adelicDetMulLevel adelicDetMulLevel_holds

theorem det_modulus_invariant_of_adelicDetProperties (hA : AdelicDetProperties) : ConeModulusInvariance := by
  intro K _ _ N X g x a hx
  obtain ⟨h1, h2⟩ := coneAct K N X g x hx
  refine ⟨h1, ?_⟩
  rw [h2, (hA K N X).2.1]
  calc X.detProduct₂ x * |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| * (Setup.adet (iK K N g) * Setup.adet a)
      = X.detProduct₂ x * Setup.adet a * (Setup.adet (iK K N g) * |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)|) := by ring
    _ = X.detProduct₂ x * Setup.adet a := by rw [adet_mul_abs_norm_det g, mul_one]

def Abs : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  Integrable (f X D φ η' η s) (X.μ.prod X.μ)
def AbsoluteConvergenceImplication : Prop := Cnt → Dens → ConeModulusInvariance → AdelicDetProperties → QuotientUnfoldingLintegral → Abs

def ZetaUnfoldingIdentity : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ s : ℂ,
  Integrable (f X D φ η' η s) (X.μ.prod X.μ) → X.ZetaIntegral D φ η' η s = ∫ w, f X D φ η' η s w ∂X.μ.prod X.μ
def UnfoldingIntegralSplit : Prop := Cnt → Dens → ConeModulusInvariance → AdelicDetProperties → Quo → QuotientUnfoldingLintegral → ZetaUnfoldingIdentity

def Grp : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ s : ℂ, Integrable (f X D φ η' η s) (X.μ.prod X.μ) →
  ∀ c, ∫ w in B X c, f X D φ η' η s w ∂X.μ.prod X.μ = (Setup.adet c.out : ℂ) ^ s * X.KernelIntegral₂ D η' (X.conv φ c η) s
def GrpN : Prop := Cnt → AdelicDetProperties → Grp

end ArtinGaloisProofs.ThetaIntegralUnfolding
