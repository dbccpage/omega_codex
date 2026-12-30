import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.VarietyExists
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.GroupSubtraction
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.GroupLemmas
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart01
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Morphisms
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.GradedQuotient
import Gln.AbelianVarieties.ThetaFunctions.Places.ConjugatePrimes

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : Coord X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.IsCoordinateVector P.left (x (θ P)))
include h₁

end

section
variable {k : Fld} {G ι : Type} [AddCommGroup G] {x : G → ι → Qb} {X : Over (Spec (.of k))}
  {c : Coord X ι} {θ : (spec (algebraMap k Qb) ⟶ X) ≃ G} (h₁ : ∀ P, c.IsCoordinateVector P.left (x (θ P)))
include h₁

theorem exists_section_map_eq_zero (h0 : x 0 ≠ 0)
    (sm : ∀ g : Gal k, ∃ u : Qb, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := C2.galois ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := sm ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := Coord.IsCoordinateVector.descend c (RingHom.id k) (algebraMap k Qb) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem PSet.build {k : Fld} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (Gal k) G]
    {x : G → ι → Qb} (h : PSet k x)
    (law : Laws (RingHom.id Qb) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : AbVar k) (c : Coord A.X ι) (θ : Geo A ≃+ G),
      (∀ (g : Gal k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.IsCoordinateVector P.mor (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : AdditiveValuedPoints A e, c.IsCoordinateVector P.mor y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Qb) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.exists_var
  have key : ∀ (P : spec (algebraMap k Qb) ⟶ X) a, c.IsCoordinateVector P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have sm : ∀ (g : Gal k) a, ∃ u : Qb, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := isIntegral_and_locallyOfFiniteType_tensor X X
  obtain ⟨_, _⟩ := isIntegral_and_locallyOfFiniteType_tensor (X ⊗ X) X
  have mn : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      Many ((·.left) '' (Set.univ : Set (spec (algebraMap k Qb) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact many _ T
  have law' := law.descend k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using sm g (g⁻¹ • a.1)
    · simpa using sm g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := exists_hom c (mn (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_sections_sub h₁ ![fst X X, snd X X] law' P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := exists_section_map_eq_zero h₁ (h.ne 0) fun g => by simpa using sm g 0
  obtain ⟨grp, hg⟩ := exists_grpObj_lift_mul_eq_add θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => hom_ext (mn X) fun P _ => e P) fun f g e => hom_ext (mn _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := sm g (θ P)
  refine ((h₁ P).map c (g.1 : Qb →+* Qb)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end ThetaAlgebraization
