import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IndicatorValue
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IntegersPoint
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

theorem one (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop,
    (∀ α β, (PairMeasure F S s (fun k => (𝔉.U j).indicator (fun _ => (1 : E.𝔸 (NormalClosureIntegers K))) k) α β).IsOver) ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) → ∃ c : ℂ_[p]ˣ, ∀ α β,
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (PairMeasure F S s (fun k => (𝔉.U j).indicator (fun _ => (1 : E.𝔸 (NormalClosureIntegers K))) k) α β) y.2 =
        c * tn F s (fun k => tn F (!s) (fun k' => (𝔉.U j).indicator (fun _ => (1 : ℂ_[p])) (k, k')) y.1 β) y.1 α := by
  filter_upwards [𝔉.eventually_subgroup] with j hj
  obtain ⟨H, hH, o, cU, le, descentField1⟩ := hj
  have inv (z : (Z2 p)ˣ) (k k' : GL (Fin N) K) : (Vec.cen N F z * k, Vec.cen N F z⁻¹ * k') ∈ 𝔉.U j ↔ (k, k') ∈ 𝔉.U j := by
    have a := hH (Vec.cen N F z * k, Vec.cen N F z * k'⁻¹)
    have b := hH (k, k'⁻¹)
    simp only [mul_inv_rev, inv_inv, ← map_inv, OneVal.cen_comm] at a b
    rw [← a, ← b]
    have c := H.mul_mem_cancel_left (y := ((k, k'⁻¹) : Vec.GG K N)) (descentField1 z)
    exact c
  obtain ⟨h₁, h₂⟩ := OneVal.main F (S := S) (s := s) (NormalClosureIntegers K) (ι := algebraMap (NormalClosureIntegers K) ℂ_[p]) ((ArtinAllFieldsProofs.AnalyticPairing.isPoint_algebraMap_integers (K := K))) (fun _ => rfl) o cU le inv
  simp only [Pi.one_def] at h₁ h₂
  simp only [PairMeasure]
  refine ⟨h₁, h₂.mono fun y h η le => ⟨Units.mk0 _ (h η le).1, fun α β => ?_⟩⟩
  simp only [Units.val_mk0]
  exact (h η le).2 α β

end ArtinAllFieldsProofs.AnalyticPairing
