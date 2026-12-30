import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalPullbackValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem pull {Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)} (hΓ : IsUnit Γ) (c m : ℕ) :
    (∃ r, ∀ X : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K), Bdry.Null c X → (∀ a, (X a).Over c m) → ∀ b, (familyPullback Γ X b).Over r r) ∧
    ∀ᶠ χ in E.near ℂ_[p], ∀ X : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K), Bdry.Null c X → (∀ a, (X a).Over c m) →
      ∃ v : C.Rec.M p (Vec.Two N F), (∀ a, v a = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ) ∧
        ∀ b, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (familyPullback Γ X b) χ = 𝔈.pull Γ v b := by
  refine ⟨⟨c + 1 + m, fun X hX hm b => ?_⟩, ?_⟩
  · obtain ⟨B, hB, hB', e⟩ := LocPull.exists_values (F := F) (E := E) hΓ hX hm
    rw [LocPull.familyPullback_eq hB ⟨⟨_, hB⟩, (E.eventually_conv (LocPull.isPoint K) (c + 1)).mono e⟩]
    exact (hB' b).mono (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · filter_upwards [E.eventually_conv (LocPull.isPoint K) (c + 1)] with χ hχ X hX hm
    obtain ⟨B, hB, -, e⟩ := LocPull.exists_values (F := F) (E := E) hΓ hX hm
    rw [LocPull.familyPullback_eq hB ⟨⟨_, hB⟩, (E.eventually_conv (LocPull.isPoint K) (c + 1)).mono e⟩]
    exact e χ hχ

end ArtinAllFieldsProofs.AnalyticPairing
