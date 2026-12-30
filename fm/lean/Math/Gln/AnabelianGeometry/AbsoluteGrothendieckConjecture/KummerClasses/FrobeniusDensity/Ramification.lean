import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.RamificationStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section
variable (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

instance fr_ram_sep : Algebra.IsSeparable (FractionRing (𝓞 L)) (FractionRing (𝓞 L')) := by
  infer_instance

theorem fr_ram_ne_bot : differentIdeal (𝓞 L) (𝓞 L') ≠ ⊥ := differentIdeal_ne_bot

end

theorem fr_ram : UnramifiedOffFiniteNorms := by
  intro L L' _ _ _ _ _
  refine ⟨(fun v : HeightOneSpectrum (𝓞 L') => Ideal.absNorm (v.asIdeal.under (𝓞 L))) ''
    {v | v.asIdeal ∣ differentIdeal (𝓞 L) (𝓞 L')},
    (Ideal.finite_factors (fr_ram_ne_bot L L')).image _, ?_⟩
  intro q Q hQ hlo hn
  have hQb : Q ≠ ⊥ := by
    rintro rfl
    apply q.ne_bot
    rw [hlo.over]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  have hnd : ¬ Q ∣ differentIdeal (𝓞 L) (𝓞 L') := by
    intro h
    apply hn
    refine ⟨⟨Q, hQ, hQb⟩, h, ?_⟩
    simp [← hlo.over]
  have : Algebra.IsUnramifiedAt (𝓞 L) Q := not_dvd_differentIdeal_iff.mp hnd
  exact Ideal.ramificationIdx_eq_one Q (𝓞 L)

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
