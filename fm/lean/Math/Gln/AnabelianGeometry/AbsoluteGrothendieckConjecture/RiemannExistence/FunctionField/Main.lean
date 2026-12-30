import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.FunctionField.ValuationSubring

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial

theorem fd_fld : Free_Cut → Fld_Cut := by
  intro hF G _ _ D ⟨R, _, _, ρ, x, hg⟩
  have : IsDomain R := hg.dom
  let : Algebra ℂ[X] R := (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom.toAlgebra
  have hA : ∀ r : ℂ[X], algebraMap ℂ[X] R r = aeval x r := fun _ => rfl
  let : MulSemiringAction G R := MulSemiringAction.compHom R ρ
  have hs : ∀ (δ : G) (f : R), δ • f = ρ δ f := fun _ _ => rfl
  have hfix : ∀ (δ : G) (r : ℂ[X]), ρ δ (aeval x r) = aeval x r := by
    intro δ r
    rw [← aeval_algHom_apply, hg.fix]
  have hG : IsGaloisGroup G ℂ[X] R :=
    { faithful := ⟨fun {a b} h => hg.inj (AlgEquiv.ext h)⟩
      commutes := ⟨fun δ r f => by
        rw [Algebra.smul_def, Algebra.smul_def, hs, hs, map_mul, hA, hfix]⟩
      isInvariant := ⟨fun f h => by
        obtain ⟨r, hr⟩ := hg.inv f h
        exact ⟨r, hr.symm⟩⟩ }
  have : Algebra.IsIntegral ℂ[X] R := hG.isInvariant.isIntegral
  have hi : Function.Injective (algebraMap ℂ[X] (FractionRing R)) := by
    rw [IsScalarTower.algebraMap_eq ℂ[X] R (FractionRing R), RingHom.coe_comp]
    refine (IsFractionRing.injective R (FractionRing R)).comp ?_
    exact (injective_iff_map_eq_zero _).2 hg.tr
  let : Algebra (RatFunc ℂ) (FractionRing R) := (IsFractionRing.lift (K := RatFunc ℂ) hi).toAlgebra
  have hB : ∀ r : ℂ[X], algebraMap (RatFunc ℂ) (FractionRing R) (algebraMap ℂ[X] (RatFunc ℂ) r) =
      algebraMap R (FractionRing R) (aeval x r) := fun r => IsFractionRing.lift_algebraMap hi r
  have : IsScalarTower ℂ[X] (RatFunc ℂ) (FractionRing R) := IsScalarTower.of_algebraMap_eq fun r => (hB r).symm
  have hC : ∀ a : ℂ, algebraMap ℂ[X] (FractionRing R) (C a) = algebraMap ℂ (FractionRing R) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply ℂ[X] R (FractionRing R), hA, aeval_C,
      ← IsScalarTower.algebraMap_apply ℂ R (FractionRing R)]
  have hT : IsScalarTower ℂ (RatFunc ℂ) (FractionRing R) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [← hC, IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (FractionRing R),
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ), algebraMap_eq]
  let : MulSemiringAction G (FractionRing R) := IsFractionRing.mulSemiringAction G R (FractionRing R)
  have hL : IsGaloisGroup G (RatFunc ℂ) (FractionRing R) :=
    IsGaloisGroup.to_isFractionRing G ℂ[X] R (RatFunc ℂ) (FractionRing R)
  refine ⟨FractionRing R, inferInstance, inferInstance, IsGaloisGroup.finiteDimensional G _ _,
    IsGaloisGroup.isGalois G _ _, inferInstance, hT,
    ⟨(IsGaloisGroup.mulEquivAlgEquiv G (RatFunc ℂ) (FractionRing R)).symm⟩, ?_⟩
  intro c V δ hc hV hk
  obtain ⟨g, rfl⟩ := (IsGaloisGroup.mulEquivAlgEquiv G (RatFunc ℂ) (FractionRing R)).surjective δ
  have hV1 : V.1.valuation (algebraMap ℂ[X] (FractionRing R) (X - C c)) < 1 := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (FractionRing R)]
    exact hV
  have hR : ∀ f : R, algebraMap R (FractionRing R) f ∈ V.1 :=
    ring_mem V.1 (poly_mem V.1 c (fun a => by rw [hC]; exact V.2.1 a) hV1)
  obtain ⟨p, hp, hm⟩ := ex_prime V.1 hR
  have hg1 : g = 1 := by
    refine hF R G ρ x D c p g hg hc hp ?_ fun f => ?_
    · rw [hm]
      rw [IsScalarTower.algebraMap_apply ℂ[X] R (FractionRing R), hA, map_sub, aeval_X, aeval_C] at hV1
      exact hV1
    · rw [hm, hm, ← hs, algebraMap.smul']
      exact lt_one_iff V.1
        (IsGaloisGroup.mulEquivAlgEquiv G (RatFunc ℂ) (FractionRing R) g).toRingEquiv hk _
  rw [hg1, map_one]

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.Fd
