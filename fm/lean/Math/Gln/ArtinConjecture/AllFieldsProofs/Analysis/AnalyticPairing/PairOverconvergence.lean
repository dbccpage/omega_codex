import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetTiling
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFormula
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairOverconvergenceBoxes
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairOverconvergenceSum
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

theorem pair_over' (hS : S.IsUniv) (h : ℕ) : ∃ r, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω ∈ base N F h →
    ∀ α β, (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r := by
  classical
  obtain ⟨𝔉, htile⟩ := tile (N := N) F h
  obtain ⟨j, ht, hsh, ⟨r, hstd, -⟩, h', box⟩ :=
    (htile.and ((shift_over F (S := S) s 𝔉).and ((loc F s hS 𝔉).and (asmOver_box F 𝔉)))).exists
  have hcos : CosOver F S s 𝔉 j r := hsh r hstd
  refine ⟨r, fun Ω hΩ α β => ?_⟩
  obtain ⟨W, m, D, g, hg, hW, eq⟩ := hΩ
  obtain ⟨t, htc, hdis, hun⟩ := ht W hW g hg
  exact asmOver_sum F s t (fun ab => coset F 𝔉 j g ab.1 ab.2) (fun k => monom m D (k.1 * g * k.2)) hdis hun eq
    (fun ab hab => ⟨_, m, D, g, hg, box g hg _ (htc ab hab).1 _ (htc ab hab).2, rfl⟩) α β
    fun ab hab Ω' eΩ' => hcos g hg _ (htc ab hab).1 _ (htc ab hab).2 m D Ω' eΩ' α β

end ArtinAllFieldsProofs.AnalyticPairing
