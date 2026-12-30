import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.CoefficientAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

def artinSchreierCoeffEquiv (g : K ≃+* K) (hg : ratFuncCoeffMap (g : K →+* K) f = f)
    (hg' : ratFuncCoeffMap (g.symm : K →+* K) f = f) :
    AdjoinRoot (artinSchreierPolyRatFunc K p f) ≃+* AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  RingEquiv.ofRingHom (artinSchreierCoeffHom (g : K →+* K) hg) (artinSchreierCoeffHom (g.symm : K →+* K) hg')
    (by
      rw [← artinSchreierCoeffHom_comp _ _ hg hg' (by rw [ratFuncCoeffMap_comp, RingHom.comp_apply, hg', hg]),
        artinSchreierCoeffHom_eq _ (RingHom.id K) (by ext c; simp) _ (by rw [ratFuncCoeffMap_id]; rfl), artinSchreierCoeffHom_id])
    (by
      rw [← artinSchreierCoeffHom_comp _ _ hg' hg (by rw [ratFuncCoeffMap_comp, RingHom.comp_apply, hg, hg']),
        artinSchreierCoeffHom_eq _ (RingHom.id K) (by ext c; simp) _ (by rw [ratFuncCoeffMap_id]; rfl), artinSchreierCoeffHom_id])

theorem artinSchreierCoeffEquiv_const (g : K ≃+* K) (hg : ratFuncCoeffMap (g : K →+* K) f = f)
    (hg' : ratFuncCoeffMap (g.symm : K →+* K) f = f) (c : K) :
    artinSchreierCoeffEquiv (p := p) g hg hg' (algebraMap K _ c) = algebraMap K _ (g c) :=
  artinSchreierCoeffHom_C _ hg c

theorem artinSchreierCoeffEquiv_z (g : K ≃+* K) (hg : ratFuncCoeffMap (g : K →+* K) f = f)
    (hg' : ratFuncCoeffMap (g.symm : K →+* K) f = f) :
    artinSchreierCoeffEquiv (p := p) g hg hg' (artinSchreierCoordZ K p f) = artinSchreierCoordZ K p f :=
  artinSchreierCoeffHom_z _ hg

theorem artinSchreierCoeffEquiv_y (g : K ≃+* K) (hg : ratFuncCoeffMap (g : K →+* K) f = f)
    (hg' : ratFuncCoeffMap (g.symm : K →+* K) f = f) :
    artinSchreierCoeffEquiv (p := p) g hg hg' (artinSchreierCoordY K p f) = artinSchreierCoordY K p f :=
  artinSchreierCoeffHom_y _ hg

def artinSchreierCoeffConstAut [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (g : K ≃+* K) (hg : ratFuncCoeffMap (g : K →+* K) f = f)
    (hg' : ratFuncCoeffMap (g.symm : K →+* K) f = f) : ConstantPreservingAut₃ K (AdjoinRoot (artinSchreierPolyRatFunc K p f)) where
  σ := artinSchreierCoeffEquiv g hg hg'
  keep c := ⟨g c, artinSchreierCoeffEquiv_const g hg hg' c⟩
  keep_symm c := ⟨g.symm c, by
    rw [RingEquiv.symm_apply_eq, artinSchreierCoeffEquiv_const, RingEquiv.apply_symm_apply]⟩

end G
end PadicSections
