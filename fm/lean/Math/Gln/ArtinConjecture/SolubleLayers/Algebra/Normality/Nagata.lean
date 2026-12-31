import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
namespace ArtinSoluble.CA
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p] [PerfectField (ResidueField R)]
include p

theorem finite_integralClosure (K L : Type) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨A, _, _, _, _, _, _, -⟩ := cohen' p R
  algebraize [(algebraMap R K).comp (algebraMap A R), (algebraMap R L).comp (algebraMap A R)]
  have : FaithfulSMul A K := .trans A R K
  let _ := FractionRing.liftAlgebra A K
  algebraize [(algebraMap K L).comp (algebraMap (FractionRing A) K)]
  have : IsScalarTower A K L := .to₁₃₄ A R K L
  have : IsScalarTower A (FractionRing A) L := .to₁₂₄ A _ K L
  have : Module.Finite (FractionRing A) K := .of_isLocalization A R (nonZeroDivisors A)
  have : Module.Finite (FractionRing A) L := .trans K L
  have := finite_integralClosure_of_normal A (FractionRing A) L
  have hle : (integralClosure R L).restrictScalars A ≤ integralClosure A L := fun x hx => isIntegral_trans (A := R) x hx
  have : Module.Finite A (integralClosure R L) :=
    Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap (Subalgebra.inclusion_injective hle)
  exact .of_restrictScalars_finite A R _

theorem exists_normal_splits (F : Polynomial R) (hF : F.Monic) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsNormalCompleteNoetherianLocal S) (f : R →+* S),
      Function.Injective f ∧ f.Finite ∧ IsLocalHom f ∧ (F.map f).Splits := by
  let K := FractionRing R
  obtain ⟨L, _, _, _, hs⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      ((F.map (algebraMap R K)).map (algebraMap K L)).Splits :=
    ⟨_, inferInstance, inferInstance, inferInstance, Polynomial.SplittingField.splits _⟩
  algebraize [(algebraMap K L).comp (algebraMap R K)]
  have hf := RingHom.finite_algebraMap.2 (finite_integralClosure p R K L)
  have := isCNL_of_finite_of_isDomain _ hf
  have : IsIntegrallyClosed (integralClosure R L) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hi : Function.Injective (algebraMap R (integralClosure R L)) := fun a b h =>
    IsFractionRing.injective R K ((algebraMap K L).injective (congrArg Subtype.val h))
  refine ⟨integralClosure R L, inferInstance, {}, _, hi, hf, hf.to_isIntegral.isLocalHom hi, ?_⟩
  refine Polynomial.Splits.of_splits_map_of_injective (i := algebraMap _ L) Subtype.val_injective ?_ fun a ha => ?_
  · rw [Polynomial.map_map] at hs ⊢; exact hs
  · have := Polynomial.isRoot_of_mem_roots ha
    rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map] at this
    exact ⟨⟨a, F, hF, this⟩, rfl⟩

end ArtinSoluble.CA
