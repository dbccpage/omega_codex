import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
section
open NumberField Filter Complex Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

def RankinSelbergEulerProduct : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)), 0 < n → 0 < m →
  ρ.Unitary → π.Unitary → (∀ t, ¬ RankinSelbergTheory.Du ρ π t) → ∃ f fd : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧
    Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : AutomorphicTensorProduct.Pl k => (evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass ρ v) (localComponentClass π v)) s)⁻¹) (f s) ∧
      HasProd (fun v : AutomorphicTensorProduct.Pl k => (evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass ρ v)) (mirrorClass (localComponentClass π v))) s)⁻¹) (fd s)

def DatumEulerProductConverges : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) (φ : CD S n) (μ : Hecke k) (b : ℝ),
  UH μ → (∀ᶠ v in cofinite, ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu (ptV k v) z)) → ∀ s : ℂ, b + 1 < s.re →
    Multipliable (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v.1) (ch (lch μ v.1)) a) s).prod⁻¹) ∧
    Multipliable (fun v : {v // v ∉ S} =>
      ((φ.D v).map fun a => evq v.1 (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v.1) (mirrorClass (ch (lch μ v.1))) (mirrorClass a)) s).prod⁻¹)

def EpsUnr : Prop := ∀ (k : Fld) [NumberField k], ∀ᶠ v in cofinite, ∀ (z z' : ℂ) (P Pd : ℂ[X]) (ε : ℂ → ℂ),
  BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (ch (nu (ptV k v) z)) (ch (nu (ptV k v) z')) P Pd ε → ε = 1

def ArchimedeanGammaIdentity₃ [Fact AutomorphicRepresentationsGL.CharCusp] : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k')
  (η : Hecke k) (C : CycExt k k' 2 s σ η), IsTotallyComplex k' → ∀ (π Sg : Cusp k (Fin 2)) (τ : Hecke k') (e : ℕ)
  (u₁ u₂ : ℂ) (e' : RP k' → ℕ) (t' : RP k' → ℝ) (l : CP k' → ℤ) (r : CP k' → ℝ) (c : AutomorphicTensorProduct.Pl k → ℂ) (a b : ℂ → ℂ),
  π.Unitary → Sg.Unitary → UH τ → RankinSelbergTheory.MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → (u₁ + u₂).re = 0 →
  (∀ t, ¬ RankinSelbergTheory.Du Sg π t) → IsWeakAutomorphicInduction C.le {cf τ.cusp one_pos} {cf Sg two_pos} → AtInf τ e' t' l r →
  (∀ v, c v ≠ 0) → (∀ᶠ v in cofinite, c v = 1) →
  (∀ (χ : Hecke k) (x y : ℂ → ℂ) (x' y' : CF k → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam (cf τ.cusp one_pos).f ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ)) x y →
    (∀ π' ∈ ({cf Sg two_pos} : Isob k), RankinSelbergTheory.Gam π'.f ((Hecke.one k).cusp.tw χ) (x' π') (y' π')) →
    ∀ s, (∏ᶠ v, c v) * x s * (({cf Sg two_pos} : Isob k).map fun π' => y' π' s).prod =
      (({cf Sg two_pos} : Isob k).map fun π' => x' π' s).prod * y s) →
  RankinSelbergTheory.Gam Sg π a b → ∀ s : ℂ, max |u₁.re| |u₂.re| < s.re → s.re < 1 - max |u₁.re| |u₂.re| →
    a s = b s * (∏ᶠ v, c v) ^ 2 * ∏ w, datumArchGammaFactor u₁ u₂ w (l w) (r w) s
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

def NonsplitLocalFactorsMatch [Fact AutomorphicRepresentationsGL.CharCusp] : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k')
  (η : Hecke k) (C : CycExt k k' 2 s σ η) (π Sg : Cusp k (Fin 2)) (θ μ : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ) (v : AutomorphicTensorProduct.Pl k)
  (w : AutomorphicTensorProduct.Pl k'), π.Unitary → Sg.Unitary → UH θ → UH μ → ov C.le v = {w} → (π.loc v).Sph →
  (∀ χ : Chr (ptV k v), Continuous χ →
    MeromorphicEq (fun s' => ∏ w' ∈ ov C.le v, gam (localComponentClass (θ.hmul μ).cusp w') (ch (cN C.le w' χ)) (ψv w') s')
      (fun s' => c v * (({cf Sg two_pos} : Isob k).map fun π' => gam (localComponentClass π'.f v) (ch χ) (ψv v) s').prod)) →
  (∀ s', ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
    evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass Sg v) (localComponentClass π v)) s') ∧
  (∀ s', ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
    evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass Sg v)) (mirrorClass (localComponentClass π v))) s') ∧
  MeromorphicEq (fun s' => ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => gam (ch (lch μ w)) a (ψv w) s').prod)
    (fun s' => c v ^ 2 * gam (localComponentClass Sg v) (localComponentClass π v) (ψv v) s')
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
