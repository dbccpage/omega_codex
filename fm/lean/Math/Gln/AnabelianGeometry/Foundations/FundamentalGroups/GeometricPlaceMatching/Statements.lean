import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.OddCharStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.PlacesFromInertia

noncomputable section

namespace PadicSections
namespace G

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

open Classical in
def extendedPlaceMatching (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l) :
    ValuationSubring (proL ka₂ K₂ l) ≃ ValuationSubring (proL ka₁ K₁ l) where
  toFun V := if h : V = ⊤ then ⊤ else (be ⟨V, h⟩).1
  invFun V := if h : V = ⊤ then ⊤ else (be.symm ⟨V, h⟩).1
  left_inv V := by
    by_cases h : V = ⊤
    · simp [h]
    · simp only [h, dite_false, (be ⟨V, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv V := by
    by_cases h : V = ⊤
    · simp [h]
    · simp only [h, dite_false, (be.symm ⟨V, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

def IsInertiaEquivariantMatching (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l) : Prop :=
  (∀ W, al '' inertiaSet (ConstantFieldCompositum₃ ka₂ K₂) (proL ka₂ K₂ l) W.1 =
    inertiaSet (ConstantFieldCompositum₃ ka₁ K₁) (proL ka₁ K₁ l) (be W).1) ∧
  ∀ (σ : proLGeometricGroup ka₂ K₂ l) (W : proLNontrivialPlace ka₂ K₂ l) (h₂ : glAct σ W.1 ≠ ⊤)
    (h₁ : glAct (al σ) (be W).1 ≠ ⊤), be ⟨glAct σ W.1, h₂⟩ = ⟨glAct (al σ) (be W).1, h₁⟩

end G

namespace G

def GivenPlaceMatchingSatisfiesOrders : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (z z') (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l), GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → KummerRelationLevelProperties al z z' →
    IsInertiaEquivariantMatching al be → PlaceMatchingOrderProperties al z z' (extendedPlaceMatching be)

end G

theorem geometric_anabelian_of_place_matching_parts (hK : G.KummerCorrespondenceExists) (hA : G.GivenPlaceMatchingSatisfiesOrders) (hB : G.CanonicalDivisorKummerCharTwo) (hL : G.PrincipalDivisorsPreservedCharTwo)
    (hLP : G.PrincipalDivisorsPreservedOddChar) (hGP : G.LevelFieldMapsExist) (hE : G.FieldIsoOfLevelFieldMaps) :
    G.GlGeoB := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ hp hl hlp hc₁ hc₂ hF₁ hF₂ al hi hr be hb
  have hH : G.GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al := ⟨hp, hl, hlp, hc₁, hc₂, hF₁, hF₂, hi, hr⟩
  obtain ⟨z, z', hk⟩ := hK p l ka₁ ka₂ K₁ K₂ al hH
  have ha := hA p l ka₁ ka₂ K₁ K₂ al z z' be hH hk hb
  by_cases hp2 : p = 2
  · subst hp2
    have := hc₁
    have := hc₂
    have hb' := hB l ka₁ ka₂ K₁ K₂ al z z' _ hH hk ha
    have hll := hL l ka₁ ka₂ K₁ K₂ al z z' _ hH hk ha hb'
    have hg := hGP 2 l ka₁ ka₂ K₁ K₂ al z z' _ hH hk ha hll
    exact hE 2 l ka₁ ka₂ K₁ K₂ al z z' _ hH ha hg
  · haveI := hc₁
    have := hc₂
    have hll := hLP p l ka₁ ka₂ K₁ K₂ al z z' _ hp hp2 hH hk ha
    have hg := hGP p l ka₁ ka₂ K₁ K₂ al z z' _ hH hk ha hll
    exact hE p l ka₁ ka₂ K₁ K₂ al z z' _ hH ha hg

end PadicSections

end
