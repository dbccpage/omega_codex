import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.Acyclicity
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n I : Type} [Fintype n]
  {U : I → Set (n → Af k)} {U₀ Z : Set (n → Af k)} {R : Subring ℂ_[p]}

theorem exactAt_tube (hR : R = Witt p ∨ R = ⊤) (h₀ : X.IsTube U₀) (h : ∀ i, X.IsTube (U i)) (hZ : X.IsFin Z)
    (hc : ∃ s : Finset I, Zᶜ ⊆ ⋃ i ∈ s, U i) {a : ℂ_[p]} (ha : a ∈ R) {r : ℕ} (hr : Z = ∅ ∨ r < dim k n) :
    ExactAt (fun s => X.sec R (U₀ ∩ meet U s)) (fun s => {F | ∀ x ∈ X.core (U₀ ∩ meet U s), ‖F x‖ ≤ ‖a‖}) r :=
  TowerCechCohomology.exactAt_local hR h₀ h hZ (hc.imp fun _ h _ hx => h hx.2) ha hr

theorem exactAt_spec (hR : R = Witt p ∨ R = ⊤) {S : Smoothing k n} (hS : S.Good X) (h : ∀ i, X.IsTube (U i))
    (hs : ∀ i, S.Stable (U i)) (hc : ∃ s : Finset I, ⋃ i ∈ s, U i = univ) {a : ℂ_[p]} (ha : a ∈ R) (r : ℕ) :
    ExactAt (unaugmented fun s => {F | F ∈ X.sec R (meet U s) ∧ X.HasSpec S (meet U s) F})
      (fun s => {F | ∀ x ∈ X.core (meet U s), ‖F x‖ ≤ ‖a‖}) r :=
  TowerCechCohomology.exactAt_spectralCechComplex hS h hs hc hR ha r

end ArtinSoluble.Z.K.CMTypeData
