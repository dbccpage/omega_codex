import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.Smoothness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.LocalParameters
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ G : (n × X.Φ → ℂ) → ℂ}

theorem isFn_iff (hL : tors L = X.M n) (c : Chart X.ι L) :
    c.IsFn G ↔ IsReg L c.gen G ∧ ∀ x ∈ c.tube, ‖X.ι (G x)‖ ≤ 1 := (Model.isGood X hL).isFn_iff c

theorem isInt_mul_eq (hL : tors L = X.M n) (h : IsPol L H) (hθ : IsInt X.ι L (16 • H) θ) :
    θ ∈ AddSubmonoid.closure {f | ∃ a b, IsInt X.ι L (8 • H) a ∧ IsInt X.ι L (8 • H) b ∧ f = a * b} := Model.normal X hL h hθ

theorem smooth (hL : tors L = X.M n) (c : Chart X.ι L) : Algebra.Smooth (complexPadicIntegers X.ι) c.ring := (Model.isGood X hL).smooth c

theorem points (hL : tors L = X.M n) (c : Chart X.ι L) (P : Ideal c.ring) [P.IsMaximal] (hp : (p : c.ring) ∈ P) :
    ∃ x : c.gen, x.1 ∈ c.tube ∧ ∀ g : c.ring, g ∈ P ↔ ‖X.ι (g.1 x)‖ < 1 := (Model.isGood X hL).points c P hp

theorem nullstellensatz (hL : tors L = X.M n) (c : Chart X.ι L) {I : Type} (c' : I → Chart X.ι L)
    (hg : c.gen ⊆ ⋃ i, (c' i).gen) (ht : c.tube ⊆ ⋃ i, (c' i).tube) :
    ∃ (m : ℕ) (s : Finset I) (g : I → (n × X.Φ → ℂ) → ℂ), (∀ i, IsInt X.ι L (m • c.H - (c' i).H) (g i)) ∧
      c.θ ^ m = ∑ i ∈ s, g i * (c' i).θ := (Model.isGood X hL).nullstellensatz c c' hg ht

theorem finite_subcover (hL : tors L = X.M n) {I : Type} (c : I → Chart X.ι L) :
    ∃ s : Finset I, ⋃ i ∈ s, (c i).tube = ⋃ i, (c i).tube := (Model.isGood X hL).finite_subcover c

theorem exists_params (hl : IsLat L) (hL : tors L = X.M n) {x : n × X.Φ → ℂ} (hx : x ∈ X.M n) :
    ∃ (c : Chart X.ι L) (t : n × X.Φ → (n × X.Φ → ℂ) → ℂ), x ∈ c.tube ∧ (∀ a, c.IsFn (t a) ∧ t a x = 0) ∧
      LinearIndependent ℂ (fun a => fderiv ℂ (t a) x) ∧
      ∀ c' : Chart X.ι L, c'.gen ⊆ c.gen → c'.tube ⊆ c.tube → x ∈ c'.tube → ∀ G, c'.IsFn G →
        ∃ g : n × X.Φ → _, (∀ a, c'.IsFn (g a)) ∧ ∀ z ∈ c'.gen, G z = G x + ∑ a, g a z * t a z := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨c, -, t⟩ := X.exists_unit_two hL (X.exists_pol hl hL).choose_spec {y}
  exact Model.Params.exists_params X hL (fun c _ => X.isFn_iff hL c) c (X.smooth hL c) (t y (by simp))

end ArtinSoluble.Z.K.CMTypeData
