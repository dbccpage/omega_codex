import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section Ext
variable {A k L B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [Field k] [Field L] [Algebra k L]
  [Algebra A k] [IsFractionRing A k] [Algebra A L] [IsScalarTower A k L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
  (u : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver u.asIdeal]

def g0 : WithVal (u.valuation k) →+* w.adicCompletion L :=
  (algebraMap k (w.adicCompletion L)).comp (WithVal.equiv (u.valuation k)).toRingHom

theorem g0_eq (x : WithVal (u.valuation k)) : g0 (k := k) (L := L) u w x =
    HeightOneSpectrum.adicCompletion.ofCompletion
      ((algebraMap (WithVal (u.valuation k)) (WithVal (w.valuation L)) x :
        WithVal (w.valuation L)) : (w.valuation L).Completion) := rfl

theorem continuous_g0 : Continuous (g0 (k := k) (L := L) u w) := by
  have h1 := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver k L u w).continuous
  have h2 := (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
    ((UniformSpace.Completion.continuous_coe _).comp h1)
  convert h2 using 1
  funext x
  exact g0_eq (k := k) (L := L) u w x

def ext : u.adicCompletion k →+* w.adicCompletion L :=
  (UniformSpace.Completion.extensionHom (g0 (k := k) (L := L) u w) (continuous_g0 (k := k) (L := L) u w)).comp
    (HeightOneSpectrum.adicCompletion.equiv k u).toRingHom

theorem continuous_ext : Continuous (ext (k := k) (L := L) u w) :=
  UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion k u)

theorem ext_coe (x : k) : ext (k := k) (L := L) u w (algebraMap k (u.adicCompletion k) x) =
    algebraMap k (w.adicCompletion L) x := by
  change UniformSpace.Completion.extensionHom (g0 (k := k) (L := L) u w) (continuous_g0 (k := k) (L := L) u w)
    ((WithVal.equiv (u.valuation k)).symm x : (u.valuation k).Completion) = _
  rw [UniformSpace.Completion.extensionHom_coe]
  rfl

end Ext
end ArtinGaloisProofs.LocalNormPrimesOver
