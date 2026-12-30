import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalOverconvergenceBound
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

theorem over_one {𝔉 : Vec.Frame N F} {j : ℕ} {A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)}
    (h : IsVecA F S 𝔉 j A) : ∃ c m : ℕ, ∀ g, MahlerCoeffDivisible F g → Bdry.Null c (A g) ∧ ∀ a, (A g a).Over c m := by
  obtain ⟨M, ε, u, R, _, _, _, _, ι, ψ, T, t, c, out, κ, hM, hs, hι, hψ, eT, t0, t1, hT, hT', hp, deep, nul, pts, k0, k1, k2, eA⟩ := h
  obtain ⟨m, hm⟩ := exists_over_ball T (hT.trans_lt t1) c out nul
    (pts.mono fun χ ⟨φ, s, _, _, _, _, _, hv⟩ => ⟨φ, hv⟩) (max t ((t ^ p ^ 3)⁻¹ ^ Fintype.card (Vec.Two N F)))
  refine ⟨c, m, fun g hg => ?_⟩
  obtain ⟨lim, le⟩ := sums_bound hs ι hι ψ hψ T.1 eT t0 t1 hM hp deep κ k0 k1 hg
  refine ⟨?_, fun a => eA g a ▸ hm _ (le a)⟩
  simpa only [← eA g] using nul _ _ lim

end ArtinAllFieldsProofs.AnalyticPairing
