import Mathlib
import Gln.ForMathlib.Algebra.DerivationExtension

namespace Science

theorem AdditiveActions.DeRham.isAlgebraic_of_basis {k F : Type*} [Field k] [Field F] [Algebra k F] {ι : Type*} {b : ι → F}
    (hb : IsTranscendenceBasis k b) :
    letI := (MvPolynomial.aeval b : MvPolynomial ι k →ₐ[k] F).toAlgebra
    Algebra.IsAlgebraic (MvPolynomial ι k) F := by
  let := (MvPolynomial.aeval b : MvPolynomial ι k →ₐ[k] F).toAlgebra
  have := hb.isAlgebraic
  refine ⟨fun z => (this.1 z).ringHom_of_comp_eq hb.1.aevalEquiv.symm (RingHom.id F)
    hb.1.aevalEquiv.symm.injective ?_⟩
  ext y
  obtain ⟨y, rfl⟩ := hb.1.aevalEquiv.surjective y
  simp [RingHom.algebraMap_toAlgebra]

theorem AdditiveActions.DeRham.exists_derivation_ne_zero {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) : ∃ d : Derivation k F F, d x = 1 := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := ({x} : Set F))
    (algebraicIndependent_unique_type_iff.2 (by simpa using hx))
  let : Algebra (MvPolynomial s k) F := (MvPolynomial.aeval (Subtype.val : s → F)).toAlgebra
  have : IsScalarTower k (MvPolynomial s k) F := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  have : FaithfulSMul (MvPolynomial s k) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial s k) F := isAlgebraic_of_basis hb
  let := FractionRing.liftAlgebra (MvPolynomial s k) F
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial s k)) F :=
    IsFractionRing.comap_isAlgebraic_iff.1 ‹Algebra.IsAlgebraic (MvPolynomial s k) F›
  have : CharZero (FractionRing (MvPolynomial s k)) := inferInstance
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial s k)) F := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial s k) F :=
    Algebra.FormallyEtale.comp _ (FractionRing (MvPolynomial s k)) _
  obtain ⟨d, hd⟩ := MinimalModels.exists_derivation_extend (T := F)
    ((Algebra.linearMap (MvPolynomial s k) F).compDer (MvPolynomial.pderiv (R := k) (⟨x, hs rfl⟩ : s)))
  refine ⟨d, ?_⟩
  simpa [RingHom.algebraMap_toAlgebra] using hd (MvPolynomial.X ⟨x, hs rfl⟩)

end Science
