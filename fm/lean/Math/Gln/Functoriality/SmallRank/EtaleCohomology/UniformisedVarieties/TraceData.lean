import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
theorem existsTraceData_holds (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (G D : Type) [Group G] [TopologicalSpace D]
    [MulAction G D] : ExistsTraceData Λ l k G D := by
  intro U' U m P₀ φ₀ τ₀ hφ hT
  obtain ⟨a, ha⟩ := U'.uniformisation_complex_bdd
  obtain ⟨Q, ψ, -, hψ⟩ := DerivedArrowOver.exists_push m.cb U'.J a
  obtain ⟨φ', hφ'⟩ := exists_isBC m.sq ψ U'.e (DerivedArrowOver.cartesianArrow U.j Q) U'.he.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_etale m.cb U.j φ' ψ _ _ hφ' U'.uniformisation_complex_bdd hψ
  obtain ⟨e, he, rfl⟩ := push_unique hφ hp
  have hρ : (e.comp (DerivedArrowOver.cartesianArrow U.j Q) U.j 0).IsCartesianOfDegree := he.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hw : U'.e.comp ψ (U'.j ≫ m.cb) 0 =
      φ₀.comp (e.comp (DerivedArrowOver.cartesianArrow U.j Q) U.j 0) (U'.j ≫ m.cb) 0 m.sq.w.symm :=
    hφ'.w.symm.trans (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) m.sq.w.symm
      (by omega) (by omega) (by omega))
  obtain ⟨κ, hκ, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 (φ := e.comp (DerivedArrowOver.cartesianArrow U.j Q) U.j 0) ⟨hρ, van_push m hψ⟩ U.e U.he.1 0 τ₀
  exact ⟨Q, ψ, κ, _, hψ, hφ, hT, hρ, hw, hκ.symm⟩
end UniformisedCohomology
