import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerMonomialBound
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

theorem mahler (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ)
    (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ),
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x * b)) (Vec.latPt (𝔉.b j) k)) n‖ ≤ (p : ℝ)⁻¹ ^ n.degree := by
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simp [(Fact.out : p.Prime).pos]
  have small : ∀ᶠ j in atTop, ∀ i r c, ‖𝔉.b j i r c‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    simp only [eventually_all]
    intro i r c
    have e : ∀ j, ‖𝔉.b j i r c‖ = ((p : ℝ)⁻¹ ^ 2) ^ j * ‖𝔉.b₀ i r c‖ := fun j => by
      change ‖(p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i r c‖ = _
      rw [norm_smul, norm_pow, Padic.norm_p, pow_mul]
    simp only [e]
    refine Tendsto.eventually_le_const (v := (0 : ℝ)) (pow_pos p0 2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (pow_lt_one₀ p0.le p1 two_ne_zero)).mul_const ‖𝔉.b₀ i r c‖
  filter_upwards [small] with j hj a ha b hb m D n
  exact MahlerAux.monom_le hj ha hb m D n

end ArtinAllFieldsProofs.AnalyticPairing
