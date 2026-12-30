import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

abbrev extendScalarsChainComplex {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) :
    ChainComplex (ModuleCat.{0} W) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (ModuleCat.extendScalars r).mapHomologicalComplex _

theorem free_extendScalars {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) (M : ModuleCat.{0} W)
    [Module.Free W M] : Module.Free R ((ModuleCat.extendScalars r).obj M) := by
  let _ := r.toAlgebra
  exact Module.Free.of_basis (Algebra.TensorProduct.basis R (Module.Free.chooseBasis W M))

theorem finite_extendScalars {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) (M : ModuleCat.{0} W)
    [Module.Finite W M] : Module.Finite R ((ModuleCat.extendScalars r).obj M) := by
  let _ := r.toAlgebra
  exact Module.Finite.base_change W R M

instance free_redC_X {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) (C : ChainComplex (ModuleCat.{0} W) ℕ)
    [∀ i, Module.Free W (C.X i)] (i : ℕ) : Module.Free R (((extendScalarsChainComplex r).obj C).X i) :=
  free_extendScalars r (C.X i)

instance finite_redC_X {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) (C : ChainComplex (ModuleCat.{0} W) ℕ)
    [∀ i, Module.Finite W (C.X i)] (i : ℕ) : Module.Finite R (((extendScalarsChainComplex r).obj C).X i) :=
  finite_extendScalars r (C.X i)

instance extendScalars_additive {W R : Type} [CommRing W] [CommRing R] (r : W →+* R) :
    (ModuleCat.extendScalars r).Additive :=
  (ModuleCat.extendRestrictScalarsAdj r).left_adjoint_additive

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
