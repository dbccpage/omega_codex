import Gln.AnabelianGeometry.SectionConjecture.Jacobians.ClassGroupGoodReduction
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ClassGroupWeil

set_option autoImplicit false

namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms NumberField SectionsAndComplements.Jac.ClassGroup

theorem classGroupWeil (hd : StDivisor) (hj : Jacobian) (hW : MainClauses.AbelianCuspForms.Weil) : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.ClassGroupWeil := by
  intro K F _ _ _ _ J ℓ _ hF
  let : Algebra K F := ((algebraMap (AlgebraicClosure K) F).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨A, x, s, hJ, hc⟩ := hj _ F hF.fn K inferInstance J hF.adjoin hF.lifts
  obtain ⟨n, S, -⟩ := exists_coord (κ := AlgebraicClosure K) A ℓ
  obtain ⟨ρ, -, hρ⟩ := galois K ℓ n A S
  obtain ⟨b, h1, h2, h3⟩ := exists_tate (fun D => (hd.principal _ F hF.fn D).2) hJ hc S (fun σ => (ρ σ).val) fun σ v => Over.OverMorphism.ext (hρ σ v)
  obtain ⟨T, -⟩ := (coordinates K ℓ A).1 ⟨n, ρ, S.p, S.ker, S.range, hρ⟩
  refine ⟨⟨n, b, h1, h2, _, h3⟩, ?_⟩
  have hℓ : ∀ᶠ v : Place K in Filter.cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
    have h0 : Ideal.span {(ℓ : 𝓞 K)} ≠ 0 := by simpa using (Fact.out : ℓ.Prime).ne_zero
    simpa [Filter.eventually_cofinite, Ideal.dvd_span_singleton] using Ideal.finite_factors h0
  filter_upwards [hW K A, hℓ] with v ⟨P, _, hz, H⟩ hv
  refine ⟨P, hz, fun 𝔓 hp hl σ hσ => ?_⟩
  exact (Matrix.charpoly_toLin' _).symm.trans ((H ℓ n _ T hv).2 σ ⟨𝔓, hp, hl, hσ⟩).1

end SectionsAndComplements.Jac
