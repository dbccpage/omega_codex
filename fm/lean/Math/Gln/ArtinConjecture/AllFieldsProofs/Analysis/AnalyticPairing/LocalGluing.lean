import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalVectorExistence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalPullback
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValue
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalMonomialMeasure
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

theorem glue_true (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, LocBody F S true 𝔉 j := by
  filter_upwards [exists_isVecA F hS 𝔉, small F 𝔉, eq F hS 𝔉] with j hA hsm ⟨⟨b, ⟨r₀, hb⟩, he⟩, hv⟩
  obtain ⟨c, m, ho⟩ := over_one F hA
  have hΓ : IsUnit (𝔉.change (-(j : ℤ)))⁻¹ := Matrix.isUnit_nonsing_inv_iff.2 (𝔉.isUnit_change _)
  obtain ⟨⟨r, hr⟩, -⟩ := pull F (E := E) hΓ c m
  refine ⟨2 * (r₀ ⊔ r), fun a ha b' hb' m' D Ω hΩ α β => ?_, hv⟩
  rw [he a ha b' hb' m' D Ω hΩ α β]
  have hg := ho _ (hsm a ha b' hb' m' D Ω hΩ)
  have h1 := (hb m' D).mono (le_max_left r₀ r) (le_max_left r₀ r)
  have h2 : (polePairVec F S 𝔉 j Ω α β).Over r r := hr _ hg.1 hg.2 _
  exact (h1.mul (h2.mono (le_max_right r₀ r) (le_max_right r₀ r))).mono (by omega) (by omega)

end ArtinAllFieldsProofs.AnalyticPairing
