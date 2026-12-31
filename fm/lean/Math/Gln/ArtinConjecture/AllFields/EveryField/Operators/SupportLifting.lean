import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.TopDegree
open Filter NumberField
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
variable {p j N a b : ℕ} [Fact p.Prime] [NeZero N] [NeZero a] [NeZero b] {k K A : Type} [Field k] [NumberField k] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra k K] [CommRing A] {χ : Kˣ →* A} (hk : Module.finrank ℚ k = 2) (hj : j.Prime) (ne : ¬ p ∣ j) (nil : IsNilpotent (p : A))
include hk hj ne nil

theorem exists_lift {c₀} (h : (site p j k N χ ∅).IsCocycle (dimX K N) c₀) (l : Liftable p j c₀) :
    ∃ c, (site p j k N χ (wild p K)).IsCocycle (dimX K N) c ∧ (site p j k N χ ∅).IsExact (c - c₀) := by
  have := Fact.mk hj
  rw [StandardFlagCohomology.site_eq StandardFlagCohomology.sup_empty] at h ⊢
  rw [StandardFlagCohomology.site_eq StandardFlagCohomology.sup_all]
  exact StandardFlagCohomology.lift nil hk le_rfl h (StandardFlagCohomology.of_liftable nil hk h l)

theorem lift_unique {c} (h : (site p j k N χ (wild p K)).IsCocycle (dimX K N) c) (e : (site p j k N χ ∅).IsExact c) : (site p j k N χ (wild p K)).IsExact c := by
  have := Fact.mk hj
  rw [StandardFlagCohomology.site_eq StandardFlagCohomology.sup_empty] at e
  rw [StandardFlagCohomology.site_eq StandardFlagCohomology.sup_all] at h ⊢
  exact StandardFlagCohomology.unique nil hk le_rfl Set.finite_empty le_rfl h e

theorem face_unique {c} (h : (faceSite p j k a b χ).IsCocycle (dimX K (a + b)) c)
    (z : ∀ (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) Y, Fits p j k (e₁.prod e₂) Y →
      ∀ᶠ n in big p, cycle (c · Y) n (e₁.prod e₂) = 0) : (faceSite p j k a b χ).IsExact c := by
  have := Fact.mk hj
  rw [StandardFlagCohomology.face_eq] at h ⊢
  exact StandardFlagCohomology.unique nil hk le_rfl Set.finite_empty le_rfl h (StandardFlagCohomology.top nil hk Set.finite_empty (by simp [StandardFlagCohomology.Root]) (StandardFlagCohomology.faceBlocks a b k K) (.refl _ _) (fun _ => rfl)
    (StandardFlagCohomology.finrank_sq hk) (StandardFlagCohomology.finrank_sq hk) ((StandardFlagCohomology.to_of subset_rfl (Set.empty_subset _)).cocycle h) fun e e' Y _ => z e e' Y)

end ArtinAllFields.EF.Op
