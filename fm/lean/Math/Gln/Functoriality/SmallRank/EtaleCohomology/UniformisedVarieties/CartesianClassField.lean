import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SepClosedGeneratorIso
variable {Λ : Type} [CommRing Λ] {Ω : Type} [Field Ω] [IsSepClosed Ω]

theorem isIso_of_gen (G : Sh Λ (Sp Ω)) (σ : one Λ (Sp Ω) ⟶ G)
    (h : Function.Bijective fun r : Λ => r • ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ).hom (1 : Λ)) : IsIso σ := by
  have := cst_isEquivalence_3a (Λ := Λ) (Ω := Ω)
  have hu : IsIso ((cstAdj Λ (Sp Ω)).unit.app (ModuleCat.of Λ Λ)) := inferInstance
  have h1 : (cstAdj Λ (Sp Ω)).homEquiv _ _ σ = (cstAdj Λ (Sp Ω)).unit.app _ ≫ (Γ' Λ (Sp Ω)).map σ :=
    (cstAdj Λ (Sp Ω)).homEquiv_unit _ _ σ
  have h2 : Function.Bijective ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ) := by
    convert h using 2 with r
    have := ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ).hom.map_smul r (1 : Λ)
    simpa using this
  have h3 : IsIso ((Γ' Λ (Sp Ω)).map σ) := by
    have h4 : IsIso ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ) := (ConcreteCategory.isIso_iff_bijective _).2 h2
    rw [h1] at h4
    exact IsIso.of_isIso_comp_left ((cstAdj Λ (Sp Ω)).unit.app (ModuleCat.of Λ Λ)) ((Γ' Λ (Sp Ω)).map σ)
  have h5 : IsIso ((stalk Λ (𝟙 (Sp Ω))).map σ) :=
    (NatIso.isIso_map_iff (gammaStalk_3a Λ Ω) σ).1 h3
  exact isIso_of_stalks_3a Λ (s := fun _ : Unit => 𝟙 (Sp Ω)) (range_3a (𝟙 (Sp Ω))) σ fun _ => h5

theorem isCartesianOfDegree_of_gen (G : Sh Λ (Sp Ω)) (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ (Sp Ω)).obj G) (eh (top (Sp Ω))) 0)
    (h : Function.Bijective fun r : Λ => r • etSec G (top (Sp Ω)) c) : c.IsCartesianOfDegree := by
  obtain ⟨d, rfl⟩ := etSec_surj3b G (top (Sp Ω)) c
  rw [etSec_act] at h
  set g₀ := h0Equiv _ d with hg₀
  let φ₀ : ModuleCat.of Λ Λ ⟶ (Γ' Λ (Sp Ω)).obj ((pb Λ (eh (top (Sp Ω)))).obj G) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ g₀)
  let σ : one Λ (Sp Ω) ⟶ (pb Λ (eh (top (Sp Ω)))).obj G := ((cstAdj Λ (Sp Ω)).homEquiv _ _).symm φ₀
  have hσ : ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ).hom (1 : Λ) = g₀ := by
    have e : (cstAdj Λ (Sp Ω)).homEquiv _ _ σ = φ₀ := Equiv.apply_symm_apply _ _
    rw [e]
    exact one_smul Λ g₀
  have hd : d = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map σ) := (h0Equiv _).injective ((h0Equiv_ofD₀ _ σ).trans hσ).symm
  have hb : Function.Bijective fun r : Λ => r • ((cstAdj Λ (Sp Ω)).homEquiv _ _ σ).hom (1 : Λ) := by
    rw [hσ]
    have e := (sigEquiv3b Λ G (top (Sp Ω))).bijective.comp h
    simp only [Function.comp_def, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply] at e
    exact e
  have hi : IsIso σ := isIso_of_gen _ σ hb
  have hdc : d.IsCartesianOfDegree := by rw [hd]; exact (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 (Functor.map_isIso _ _)
  rw [DerivedArrowOver.act_id_map]
  exact (alpha3b_isCartesianOfDegree _ _).comp hdc (Category.comp_id _) (by omega)

end SepClosedGeneratorIso
end UniformisedCohomology
