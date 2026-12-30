import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.EndomorphismLift
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.InversionSubstitution

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

theorem algebraMap_artinSchreier_eq_of (c : K) :
    algebraMap K (AdjoinRoot (artinSchreierPolyRatFunc K p f)) c = AdjoinRoot.of _ (algebraMap K (RatFunc K) c) := rfl

def artinSchreierCoeffHom (g : K →+* K) (hf : ratFuncCoeffMap g f = f) :
    AdjoinRoot (artinSchreierPolyRatFunc K p f) →+* AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  artinSchreierLiftHom (ratFuncCoeffMap g) (artinSchreierCoordY K p f) (by rw [hf, artinSchreierCoordY_pow_sub])

theorem artinSchreierCoeffHom_of (g : K →+* K) (hf : ratFuncCoeffMap g f = f) (r : RatFunc K) :
    artinSchreierCoeffHom (p := p) g hf (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ratFuncCoeffMap g r) :=
  artinSchreierLiftHom_of _ _ _ r

theorem artinSchreierCoeffHom_y (g : K →+* K) (hf : ratFuncCoeffMap g f = f) :
    artinSchreierCoeffHom (p := p) g hf (artinSchreierCoordY K p f) = artinSchreierCoordY K p f :=
  artinSchreierLiftHom_y _ _ _

theorem artinSchreierCoeffHom_C (g : K →+* K) (hf : ratFuncCoeffMap g f = f) (c : K) :
    artinSchreierCoeffHom (p := p) g hf (algebraMap K _ c) = algebraMap K _ (g c) := by
  rw [algebraMap_artinSchreier_eq_of, artinSchreierCoeffHom_of, ratFuncCoeffMap_C]; rfl

theorem artinSchreierCoeffHom_z (g : K →+* K) (hf : ratFuncCoeffMap g f = f) :
    artinSchreierCoeffHom (p := p) g hf (artinSchreierCoordZ K p f) = artinSchreierCoordZ K p f := by
  unfold artinSchreierCoordZ; rw [artinSchreierCoeffHom_of, ratFuncCoeffMap_X]

theorem artinSchreierCoeffHom_comp (g h : K →+* K) (hg : ratFuncCoeffMap g f = f) (hh : ratFuncCoeffMap h f = f)
    (hgh : ratFuncCoeffMap (g.comp h) f = f) :
    artinSchreierCoeffHom (p := p) (g.comp h) hgh = (artinSchreierCoeffHom g hg).comp (artinSchreierCoeffHom h hh) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierCoeffHom_of, artinSchreierCoeffHom_of, artinSchreierCoeffHom_of, ratFuncCoeffMap_comp,
        RingHom.comp_apply])
    (by rw [RingHom.comp_apply, artinSchreierCoeffHom_y, artinSchreierCoeffHom_y, artinSchreierCoeffHom_y])

theorem artinSchreierCoeffHom_id (hf : ratFuncCoeffMap (RingHom.id K) f = f) :
    artinSchreierCoeffHom (p := p) (RingHom.id K) hf = RingHom.id _ :=
  artinSchreier_ringHom_ext _ _ (fun r => by rw [artinSchreierCoeffHom_of, ratFuncCoeffMap_id]; rfl) (by rw [artinSchreierCoeffHom_y]; rfl)

theorem artinSchreierCoeffHom_eq (g h : K →+* K) (e : g = h) (hg : ratFuncCoeffMap g f = f) (hh : ratFuncCoeffMap h f = f) :
    artinSchreierCoeffHom (p := p) g hg = artinSchreierCoeffHom h hh := by
  subst e; rfl

def artinSchreierInversionHom (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) :
    AdjoinRoot (artinSchreierPolyRatFunc K p f) →+* AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  artinSchreierLiftHom (ratFuncInversionHom a ha) (artinSchreierCoordY K p f) (by rw [hf, artinSchreierCoordY_pow_sub])

theorem artinSchreierInversionHom_of (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) (r : RatFunc K) :
    artinSchreierInversionHom (p := p) a ha hf (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ratFuncInversionHom a ha r) :=
  artinSchreierLiftHom_of _ _ _ r

theorem artinSchreierInversionHom_y (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) :
    artinSchreierInversionHom (p := p) a ha hf (artinSchreierCoordY K p f) = artinSchreierCoordY K p f :=
  artinSchreierLiftHom_y _ _ _

theorem artinSchreierInversionHom_C (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) (c : K) :
    artinSchreierInversionHom (p := p) a ha hf (algebraMap K _ c) = algebraMap K _ c := by
  rw [algebraMap_artinSchreier_eq_of, artinSchreierInversionHom_of, ratFuncInversionHom_C]

theorem artinSchreierInversionHom_z [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) :
    artinSchreierInversionHom (p := p) a ha hf (artinSchreierCoordZ K p f) = algebraMap K (AdjoinRoot (artinSchreierPolyRatFunc K p f)) a / artinSchreierCoordZ K p f := by
  unfold artinSchreierCoordZ; rw [artinSchreierInversionHom_of, ratFuncInversionHom_X, map_div₀]; rfl

theorem artinSchreierInversionHom_inversion_identity (a : K) (ha : a ≠ 0) (hf : ratFuncInversionHom a ha f = f) :
    (artinSchreierInversionHom (p := p) a ha hf).comp (artinSchreierInversionHom a ha hf) = RingHom.id _ :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierInversionHom_of, artinSchreierInversionHom_of, ← RingHom.comp_apply (ratFuncInversionHom a ha), ratFuncInversionHom_comp_self]; rfl)
    (by rw [RingHom.comp_apply, artinSchreierInversionHom_y, artinSchreierInversionHom_y]; rfl)

theorem artinSchreierCoeffHom_inversion_compat (g : K →+* K) (hg : ratFuncCoeffMap g f = f) (a : K) (ha : a ≠ 0) (hga : g a = a)
    (hf : ratFuncInversionHom a ha f = f) :
    (artinSchreierCoeffHom (p := p) g hg).comp (artinSchreierInversionHom a ha hf) = (artinSchreierInversionHom a ha hf).comp (artinSchreierCoeffHom g hg) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierInversionHom_of, artinSchreierCoeffHom_of, artinSchreierCoeffHom_of,
        artinSchreierInversionHom_of, ← RingHom.comp_apply (ratFuncCoeffMap g), ratFuncInversionHom_phi g a ha hga, RingHom.comp_apply])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierInversionHom_y, artinSchreierCoeffHom_y, artinSchreierInversionHom_y])

end G
end PadicSections
