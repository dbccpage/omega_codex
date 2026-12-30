import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.PowerSeriesDomain
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Gluing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.SpanOfImage
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.DoubleApproximation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.ExactSolution
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] 

theorem exists_newton (E : PField p) [FiniteDimensional ℚ_[p] E] {n : ℕ} (hN : ¬ p ∣ n + 1) (ν : ℕ) :
    ∃ j ≥ 2, ∀ (D : Setting p) (A : D.Cls) (S₀ : A.Level) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y x), IsLift (fun g : D.K.G => r g) →
      (∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) → (∀ m, (p : IntegerSubring₂ E) ^ ν • m ∈ Submodule.span (IntegerSubring₂ E) (r '' D.Γ)) →
      IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y → Apart D r y → IsLink D.K.G j r y x → ∀ᶠ S in far A, Near S y (.of fun g => (r g).map Subtype.val) := by
  refine ⟨7 * (ν + 1) + 8, by omega, ?_⟩
  intro D A S₀ r y x hr unr hspan hy hap hx
  have hspan' : ∀ m, (p : IntegerSubring₂ E) ^ (ν + 1) • m ∈ Submodule.span (IntegerSubring₂ E) (r '' D.Γ) := fun m => by
    rw [pow_succ, mul_smul]; exact hspan _
  obtain ⟨B, e, b, κ, f, hκ, hfl, hb, hf⟩ := ArtinAllFieldsProofs.NewtonLifting.exists_powDom E
  obtain ⟨P₀, h₀, hd, hc, hX, hj, hη, hfy, hfη⟩ :=
    ArtinAllFieldsProofs.NewtonLifting.glue E B e κ hκ f hf hN (ν + 1) (7 * (ν + 1) + 8) le_rfl D A S₀ r y x hr unr hy hx
  obtain ⟨T, -, P, hP, hPP⟩ := ArtinAllFieldsProofs.NewtonLifting.apply_twice E B e hN (ν + 1) (by omega) D A S₀ r hr P₀ h₀ hd
    (fun g hg => by
      obtain ⟨w, hw, hgw⟩ := hg
      have h1 : r g = 1 := unr w (fun h => hw (S₀.1.isLevel.pPlaces_subset h)) g ⟨hgw, g.2⟩
      simp [ArtinAllFieldsProofs.NewtonLifting.rB, h1])
    (fun v g => by rw [hc]; rfl)
    (fun Q hQ m => ArtinAllFieldsProofs.NewtonLifting.span_of_near E B e κ hκ f hf hN (ν + 1) D r y hspan' hap P₀ hX hfy Q hQ m)
  rw [RankInduction₂.far, Filter.eventually_map, Filter.eventually_atTop]
  exact ⟨T, fun S hS => ArtinAllFieldsProofs.NewtonLifting.near_of_sol E B e b hb κ hκ f hfl hf D r y P₀ hc hX hj hη hfy hfη hS P hP hPP⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
