import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.CurveStalkValuationRing

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Picard
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MainClauses.AbelianCuspForms ProPGrothendieck.FW IsLocalRing

theorem mem_ker_point {κ : Type} [Field κ] {X : Scheme.{0}} (y : Spec (.of κ) ⟶ X) [IsClosedImmersion y] (U : X.affineOpens) (s : Γ(X, U)) :
    s ∈ y.ker.ideal U ↔ y (closedPoint κ) ∉ X.basicOpen s := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  constructor
  · intro h hs
    have : (closedPoint κ : Spec (.of κ)) ∈ y ⁻¹ᵁ X.basicOpen s := hs
    rw [h] at this
    exact this
  · intro h
    rw [eq_bot_iff]
    intro q hq
    obtain rfl : q = closedPoint κ := Subsingleton.elim (α := PrimeSpectrum κ) _ _
    exact h hq

theorem exists_functionField_iso {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X] (ξ : Spec (.of F) ⟶ X)
    (h : IsIso (Scheme.stalkClosedPointTo (R := .of F) ξ)) :
    ∃ e : X.functionField ⟶ .of F, Function.Surjective e ∧ Spec.map e ≫ X.fromSpecStalk (genericPoint X) = ξ := by
  let a := Scheme.stalkClosedPointTo (R := .of F) ξ
  have ha : Function.Bijective a := ConcreteCategory.bijective_of_isIso a
  let e : X.functionField →+* F := IsFractionRing.lift (g := a.hom) ha.1
  have he : X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) ≫ CommRingCat.ofHom e = a := by
    ext x
    exact IsFractionRing.lift_algebraMap (K := X.functionField) ha.1 x
  refine ⟨CommRingCat.ofHom e, fun f => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := ha.2 f
    exact ⟨_, IsFractionRing.lift_algebraMap (K := X.functionField) ha.1 x⟩
  · rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes (y := ξ (closedPoint F)) trivial)]
    erw [← Spec.map_comp_assoc, he]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of F) ξ

theorem exists_stalk_onto {κ F : Type} [Field κ] [Field F] [Algebra κ F] {X : Scheme.{0}} [IsIntegral X]
    (hval : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (e : X.functionField ⟶ .of F) (he : Function.Surjective e) (V : Pl κ F)
    (y : Spec (.of κ) ⟶ X) (h : Value (Spec.map e ≫ X.fromSpecStalk (genericPoint X)) V y) (p : X) (hp : y (closedPoint κ) = p) :
    ∃ φ : X.presheaf.stalk p →+* V.1, Function.Surjective φ ∧ ∀ o, (φ o : F) = e (algebraMap _ X.functionField o) := by
  obtain ⟨z, ev, hev, hz, rfl⟩ := h
  have : IsLocalHom ev := IsLocalHom.of_surjective ev fun c => ⟨_, hev c⟩
  have hp' : z (closedPoint V.1) = p := by
    exact (congrArg z (IsLocalRing.comap_closedPoint ev).symm).trans hp
  subst hp'
  let a := Scheme.stalkClosedPointTo (R := .of V.1) z
  have ha : a ≫ CommRingCat.ofHom V.1.subtype = X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) ≫ e := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk _), Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hz
  have key : ∀ o, (a.hom o : F) = e (algebraMap _ X.functionField o) := fun o => congr(($ha).hom o)
  refine ⟨a.hom, fun v => ?_, key⟩
  obtain ⟨k, hk⟩ := he v
  have := hval (z (closedPoint V.1))
  rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk (z (closedPoint V.1))) k with ⟨o, ho⟩ | ⟨o, ho⟩
  · exact ⟨o, Subtype.ext (by rw [key, ho, hk])⟩
  · by_cases hv : v = 0
    · exact ⟨0, by rw [hv, map_zero]⟩
    have h1 : a.hom o * v = 1 := Subtype.ext (by
      have hv' : (v : F) ≠ 0 := fun h => hv (Subtype.ext h)
      change (a.hom o : F) * v = 1
      rw [key, ho, map_inv₀, hk, inv_mul_cancel₀ hv'])
    obtain ⟨u, rfl⟩ : IsUnit o := IsLocalHom.map_nonunit (f := a.hom) o (IsUnit.of_mul_eq_one _ h1)
    refine ⟨↑u⁻¹, ?_⟩
    rw [← mul_one (a.hom _), ← h1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem picLocal : PicLocal := by
  intro κ F _ _ _ X _ c _ ξ pt hξ hval hcl
  obtain ⟨e, he, rfl⟩ := exists_functionField_iso ξ hξ
  have hst := valuationRing_stalk_of_smoothOfRelativeDimension_one c
  refine ⟨e.hom, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, pt V (closedPoint κ) = p := ⟨_, rfl⟩
  obtain ⟨φ, hφ, key⟩ := exists_stalk_onto hst e he V _ (hval V) p hp
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  refine ⟨⟨U, hU⟩, this, φ.comp (X.presheaf.germ U p hpU).hom, fun s => ?_, ?_, fun W hW => ?_⟩
  · exact (key _).trans (congrArg e (Scheme.algebraMap_germ_eq_germToFunctionField X hpU s))
  · let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨p, hpU⟩ : U)
    have := hU.isLocalization_stalk ⟨p, hpU⟩
    have h1 : (pt V).ker.ideal ⟨U, hU⟩ = (maximalIdeal (X.presheaf.stalk p)).comap (X.presheaf.germ U p hpU).hom := by
      ext s
      rw [mem_ker_point, hp, X.mem_basicOpen s p hpU]
      rfl
    have h2 : ((maximalIdeal (X.presheaf.stalk p)).comap (X.presheaf.germ U p hpU).hom).map (X.presheaf.germ U p hpU).hom =
        maximalIdeal (X.presheaf.stalk p) :=
      IsLocalization.map_under (hU.primeIdealOf ⟨p, hpU⟩).asIdeal.primeCompl (X.presheaf.stalk p) _
    rw [h1, ← Ideal.map_map, h2]
    exact map_maximalIdeal_of_surjective φ hφ
  · have hne : pt W (closedPoint κ) ≠ p := by
      intro hq
      obtain ⟨ψ, hψ, key'⟩ := exists_stalk_onto hst e he W _ (hval W) p hq
      refine hW (Subtype.ext (ValuationSubring.ext _ _ fun f => ⟨fun hf => ?_, fun hf => ?_⟩))
      · obtain ⟨o, ho⟩ := hψ ⟨f, hf⟩
        have : (φ o : F) = f := by rw [key, ← key', ho]
        exact this ▸ (φ o).2
      · obtain ⟨o, ho⟩ := hφ ⟨f, hf⟩
        have : (ψ o : F) = f := by rw [key', ← key, ho]
        exact this ▸ (ψ o).2
    have hc : IsClosed (Set.range (pt W)) := (pt W).isClosedEmbedding.isClosed_range
    have hpn : p ∈ (⟨(Set.range (pt W))ᶜ, hc.isOpen_compl⟩ : X.Opens) := by
      rintro ⟨q, hq⟩
      obtain rfl : q = closedPoint κ := Subsingleton.elim (α := PrimeSpectrum κ) _ _
      exact hne hq
    obtain ⟨s, hs, hps⟩ := hU.exists_basicOpen_le ⟨p, hpn⟩ hpU
    have hm : s ∈ (pt W).ker.ideal ⟨U, hU⟩ := (mem_ker_point _ ⟨U, hU⟩ s).2 fun h => hs h ⟨_, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hm) (((X.mem_basicOpen s p hpU).1 hps).map φ)

end SectionsAndComplements.Jac.Picard
