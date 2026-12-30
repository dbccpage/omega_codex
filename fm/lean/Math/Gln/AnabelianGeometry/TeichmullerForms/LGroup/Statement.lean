import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function

structure GroupTheory (g n : ℕ) : Prop where
  profinite : IsTopologicalGroup (Out (ProSurface g n)) ∧ CompactSpace (Out (ProSurface g n)) ∧
    TotallyDisconnectedSpace (Out (ProSurface g n))
  faithful : ∀ N (h : n ≤ N), Injective (fibre (g := g) h) ∧
    Subgroup.centralizer (Set.range (fibre (g := g) h)) = ⊥
  fibration : ∀ N (h : n ≤ N), ∃ p : ConfigurationGroup g (h.trans (N.le_add_right 1)) →ₜ*
    ConfigurationGroup g h, Surjective p ∧ MulExact (fibre _) p
  injective : ∀ N (h : n ≤ N) (β : Aut (ProSurface g N)), IsLift h 1 β →
    ∃ γ : ConfigurationGroup g h, ∀ x, fibre h (β x) = γ * fibre h x * γ⁻¹
  stable : ∀ α β, IsLift (n.le_add_right 1) α β → outer α ∈ admissible g n
  tripodMap : ∃ (𝒢 : Subgroup (Out (ProSurface g n))) (GT : Subgroup (Out Tripod)) (T : 𝒢 →ₜ* GT)
    (S : GT →ₜ* 𝒢), 𝒢 = admissible g n ∧ GT = grothendieckTeichmuller ∧ LeftInverse T S ∧
    ∀ (s : 𝒢) t, TripodValue s.1 t ↔ T s = t
  isClosed : IsClosed (admissible g n)
  birman : ∀ β t, outer β ∈ admissible g (n + 1) ∧ TripodValue (outer β) t ↔
    ∃ α, IsLift (n.le_add_right 1) α β ∧ outer α ∈ admissible g n ∧ TripodValue (outer α) t
  mappingClasses_subset : closure (mappingClasses g n) ⊆ dualGroup g n
  genusZero : g = 0 → closure (mappingClasses g n) = dualGroup g n

structure GaloisTheory (g n : ℕ) {K : Type} [Field K] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K) :
    Prop where
  ihara : ∃ ι : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out Tripod, ∀ σ, ι σ ∈ grothendieckTeichmuller ∧
    ∀ t, IharaValue θ σ t ↔ ι σ = t
  belyi : ∀ σ, IharaValue θ σ 1 ↔ ∀ z, σ (θ z) = θ z
  subgroup : ∃ L : ClosedSubgroup (Out (ProSurface g n) × AnabelianReciprocityLaw.GaloisGroup K), L = lGroup g n θ
  kernel : ∀ s, (s, 1) ∈ lGroup g n θ ↔ s ∈ dualGroup g n
  split : ∃ ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n), IsParameter θ ρ
  parameter : ∀ X : AnabelianReciprocityLaw.Extension K, X.IsCurve → X.HasType g n → HasRationalCusps X →
    ∃ ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n), IsOuterAction X ρ ∧ IsParameter θ ρ

structure LGroupTheorem : Prop where
  drinfeld : ∀ m f φ m' f' φ', IsDrinfeldPair m f φ → IsDrinfeldPair m' f' φ' →
    outer φ = outer φ' → m = m' ∧ f = f'
  tripod : admissible 0 3 = grothendieckTeichmuller ∧ ∀ s ∈ admissible 0 3, TripodValue s s
  group : ∀ g n, 2 < 2 * g + n → GroupTheory g n
  galois : ∀ (K : Type) [Field K] [CharZero K], Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure K) ∧
    ∀ g n (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K), 2 < 2 * g + n → GaloisTheory g n θ

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
