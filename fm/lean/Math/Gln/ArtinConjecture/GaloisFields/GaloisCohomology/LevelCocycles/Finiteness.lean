import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.StabiliserField

set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ArtinGaloisProofs.StabilizerFiniteIndex

lemma fin_main {p : ℕ} (hp : p.Prime) (F : Fld) (X : Type) [AddCommGroup X] [Finite X] (a : G → X → X)
    (hF : FiniteDimensional ℚ F) :
    Set.Finite {z : G → X | ArtinGalois.Newton.Z1 (Gal F) a z ∧ ArtinGalois.Newton.C1S F (fun P => (p : Zb) ∈ P) z ∧
      ∀ g ∉ Gal F, z g = 0} := by
  obtain ⟨NB, fNB, hNB⟩ := WeilDeligneTheory.hermite F {p} (Nat.card X) hF
  let M : Fld := NB ⊔ F
  have fM : FiniteDimensional ℚ M := inferInstance
  have hFM : F ≤ M := le_sup_right
  obtain ⟨hn, hn0⟩ := relfinrank_eq hFM
  let Q := Gal F ⧸ (Gal M).subgroupOf (Gal F)
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hn] at hn0; exact hn0)
  have key : ∀ z : G → X, ArtinGalois.Newton.Z1 (Gal F) a z → ArtinGalois.Newton.C1S F (fun P => (p : Zb) ∈ P) z →
      ∀ g ∈ Gal F, ∀ u ∈ Gal M, z (g * u) = z g := by
    intro z hz hc g hg u hu
    obtain ⟨Ω, fΩ, hle, hr, hI, e⟩ := stab_field hp hF hz hc
    have hΩ : Ω ≤ NB := hNB Ω fΩ hle hr hI
    have hu' : u ∈ Gal Ω := Gal_anti (hΩ.trans le_sup_left) hu
    rw [e] at hu'
    exact hu'.2 g hg
  let Φ : (G → X) → (Q → X) := fun z q => z (q.out : G)
  refine Set.Finite.of_finite_image (f := Φ) (Set.toFinite _) ?_
  rintro z₁ ⟨h₁, c₁, o₁⟩ z₂ ⟨h₂, c₂, o₂⟩ e
  funext g
  by_cases hg : g ∈ Gal F
  · let q : Q := QuotientGroup.mk ⟨g, hg⟩
    have hq : (q.out)⁻¹ * ⟨g, hg⟩ ∈ (Gal M).subgroupOf (Gal F) :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    rw [Subgroup.mem_subgroupOf] at hq
    have e' := congrFun e q
    have k₁ := key z₁ h₁ c₁ _ q.out.2 _ hq
    have k₂ := key z₂ h₂ c₂ _ q.out.2 _ hq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at k₁ k₂
    rw [k₁, k₂]; exact e'
  · rw [o₁ g hg, o₂ g hg]

end ArtinGaloisProofs.StabilizerFiniteIndex

theorem ArtinGaloisProofs.RigidityModEta.finite_oneCocycles_holds : ArtinGaloisProofs.RigidityModEta.FiniteContinuousCocycles := by
  unfold ArtinGaloisProofs.RigidityModEta.FiniteContinuousCocycles
  intro p _ F X _ _ a hF _
  exact ArtinGaloisProofs.StabilizerFiniteIndex.fin_main (Fact.out : Nat.Prime p) F X a hF
