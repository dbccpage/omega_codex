import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K : Type} [Field K] (p : ℕ) (f : K[X]) (φ : K ≃+* K)

def RatFuncCoeffEquiv : RatFunc K ≃+* RatFunc K :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv φ)

theorem ratFuncCoeffEquiv_alg (q : K[X]) :
    RatFuncCoeffEquiv φ (algebraMap K[X] (RatFunc K) q) = algebraMap K[X] (RatFunc K) (q.map φ) := by
  unfold RatFuncCoeffEquiv
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem ratFuncCoeffEquiv_const (a : K) :
    RatFuncCoeffEquiv φ (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) (φ a) := by
  have h1 : ∀ b : K, algebraMap K (RatFunc K) b = algebraMap K[X] (RatFunc K) (C b) := fun b => by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K) b, Polynomial.algebraMap_eq]
  rw [h1, h1, ratFuncCoeffEquiv_alg, Polynomial.map_C]
  rfl

theorem mapEquiv_artinSchreierPoly (hf : f.map (φ : K →+* K) = f) :
    Polynomial.mapEquiv (RatFuncCoeffEquiv φ) (artinSchreierRatFuncPoly K p f) = artinSchreierRatFuncPoly K p f := by
  unfold artinSchreierRatFuncPoly
  simp only [Polynomial.mapEquiv_apply, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  congr 2
  change RatFuncCoeffEquiv φ (algebraMap K[X] (RatFunc K) f) = _
  rw [ratFuncCoeffEquiv_alg]
  congr 1

def ArtinSchreierCoeffEquiv₂ (hf : f.map (φ : K →+* K) = f) :
    AdjoinRoot (artinSchreierRatFuncPoly K p f) ≃+* AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  Ideal.quotientEquiv _ _ (Polynomial.mapEquiv (RatFuncCoeffEquiv φ)) (by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {Polynomial.mapEquiv (RatFuncCoeffEquiv φ) (artinSchreierRatFuncPoly K p f)}
    rw [mapEquiv_artinSchreierPoly p f φ hf])

theorem artinSchreierCoeffEquiv_mk (hf : f.map (φ : K →+* K) = f) (q : (RatFunc K)[X]) :
    ArtinSchreierCoeffEquiv₂ p f φ hf (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.map (RatFuncCoeffEquiv φ : RatFunc K →+* RatFunc K)) :=
  rfl

theorem artinSchreierCoeffEquiv_algebraMap (hf : f.map (φ : K →+* K) = f) (a : K) :
    ArtinSchreierCoeffEquiv₂ p f φ hf (algebraMap K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) a) =
      algebraMap K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) (φ a) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (AdjoinRoot (artinSchreierRatFuncPoly K p f)) a,
    IsScalarTower.algebraMap_apply K (RatFunc K) (AdjoinRoot (artinSchreierRatFuncPoly K p f)) (φ a)]
  change ArtinSchreierCoeffEquiv₂ p f φ hf (AdjoinRoot.mk _ (C _)) = AdjoinRoot.mk _ (C _)
  rw [artinSchreierCoeffEquiv_mk, Polynomial.map_C]
  congr 2
  exact ratFuncCoeffEquiv_const φ a

theorem artinSchreierCoeffEquiv_fixes_z (hf : f.map (φ : K →+* K) = f) :
    ArtinSchreierCoeffEquiv₂ p f φ hf (artinSchreierZ K p f) = artinSchreierZ K p f := by
  unfold artinSchreierZ
  change ArtinSchreierCoeffEquiv₂ p f φ hf (AdjoinRoot.mk _ (C _)) = AdjoinRoot.mk _ (C _)
  rw [artinSchreierCoeffEquiv_mk, Polynomial.map_C]
  congr 2
  change RatFuncCoeffEquiv φ RatFunc.X = RatFunc.X
  rw [← RatFunc.algebraMap_X, ratFuncCoeffEquiv_alg, Polynomial.map_X]

theorem artinSchreierCoeffEquiv_fixes_y (hf : f.map (φ : K →+* K) = f) :
    ArtinSchreierCoeffEquiv₂ p f φ hf (artinSchreierY K p f) = artinSchreierY K p f := by
  unfold artinSchreierY
  change ArtinSchreierCoeffEquiv₂ p f φ hf (AdjoinRoot.mk _ X) = AdjoinRoot.mk _ X
  rw [artinSchreierCoeffEquiv_mk, Polynomial.map_X]

def ArtinSchreierCoeffConstAut₂ [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (hf : f.map (φ : K →+* K) = f) : ConstantPreservingAut₃ K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) where
  σ := ArtinSchreierCoeffEquiv₂ p f φ hf
  keep c := ⟨φ c, artinSchreierCoeffEquiv_algebraMap p f φ hf c⟩
  keep_symm c := ⟨φ.symm c, by
    rw [RingEquiv.symm_apply_eq, artinSchreierCoeffEquiv_algebraMap, RingEquiv.apply_symm_apply]⟩

end G
end PadicSections
