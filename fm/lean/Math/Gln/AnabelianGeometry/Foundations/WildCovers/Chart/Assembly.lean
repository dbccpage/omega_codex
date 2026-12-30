import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.AlgebraicEmbedding
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.IntegralSeries
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Existence
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.IndependenceStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.SeriesEvaluation

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem isometryActsOnBranches_of_isometry {Qb F : Type} [Field Qb] [Field F] [Algebra Qb F] {h : ℕ}
    (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q])
    (hv : BranchesAreTransposedExpansions c io Pe) (hu : PrimitiveConstantsAreIntegrals c io Pe) (hps : AutFixesExpansionsMovesMatrix c io Pe)
    (hA : ∀ m : ℕ, (∃ M, c.geo.A m = 1 + ((q : ℤ_[q]) ^ m) • M) ∧ c.geo.A m ≠ 1 ∧
      (∀ x, ‖c.geo.ps m x‖ = ‖x‖) ∧
      ∀ x : ℚ_[q], c.geo.ps m (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) :
    IsometryActsOnBranches c.geo := by
  intro m
  obtain ⟨hM, hne, hI, hQ⟩ := hA m
  exact ⟨hM, hne, hI, hQ, fun i n => map_branch_eq_transpose_mulVec c io Pe hv hps m i n,
    fun i => isometryActsOnIntegralConstants_holds q Qb F h c io Pe hu hps m hI i⟩

theorem chartFourIndependence_of_scalarOfDependent {h d : ℕ} (hI : FourIndependenceLemma) (hq : q ≠ 2) (hh : 35 ≤ h)
    (c : S5Chart q h d) (hc : ChartIndependenceHypotheses c) (hU : ChartPrimitivesConverge c) (hE : ChartScalarOfDependent c) :
    ChartFourIndependence c := by
  obtain ⟨⟨hρ, hε, hv, hu⟩, ⟨hzT, hz⟩, ⟨hA, hN, hA1, hBB⟩, ⟨hps1, hps2, hps3⟩, ⟨hph1, hph2⟩,
    hb, hco, hN0, -⟩ := hc
  exact hI q hq h d hh c.ρ c.ε hρ hε c.v c.u hv hU hu c.e0 c.z hzT hz c.A c.N hA hN hA1 hBB
    c.ps hps1 hps2 hps3 c.ph hph1 hph2 hb hco hN0 hE

theorem exists_independent_vector_of_chart {h d : ℕ} (hI : FourIndependenceLemma) (hq : q ≠ 2) (hh : 35 ≤ h) (hd : 4 ≤ d)
    (g : WildBranchData q h d) (M0 : ℕ) (a : (Fin h → ℤ_[q]) → Fin d → ℂ_[q] → ℂ_[q])
    (hg : AllBranchConditions g) (hb : ChartSubfieldsAndPairingExist g M0 a)
    (T : (Fin h → ℤ_[q]) → Finset ℂ_[q]) (hT : ∀ e, ∀ x ∈ T e, IsAlgebraic ℚ_[q] x) :
    ∃ (g2 : S5Geo2 q h d) (zt : Fin d → ℂ_[q]) (ℓ : ℕ) (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]),
      g2.toWildBranchData = g ∧ g2.M0 = M0 ∧ g2.a = a ∧ (∀ y ∈ T e, y ∈ g2.K2 e) ∧
      (∀ j, ∃ y, e j - g.e0 j = (q : ℤ_[q]) * y) ∧ 4 ≤ d ∧
      (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) ∧
      0 < g2.M0 ∧ (∀ z, ‖g2.ps ℓ z‖ = ‖z‖) ∧ (∀ z ∈ g2.K2 e, g2.ps ℓ z ∈ g2.K2 e) ∧
      (∃ π ∈ g2.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g2.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k) ∧
      KummerPrincipalUnitLogarithmOnDisc g2 ∧ (∀ i, ‖zt i‖ ≤ g2.ρ ∧ zt i ∈ g2.K2 e) ∧
      (∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g2.A ℓ)).natDegree + 1),
        PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g2.A ℓ)).coeff s) * (g2.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g2.u i) (zt i))) := by
  obtain ⟨g2, hg2, hM0, ha, hT2, hall⟩ := exists_allBranchAndKummerConditions g M0 a hg hb T hT
  subst hg2
  obtain ⟨-, hN, hK2F, hZK, apply_eq_root_pow_mul, -, -⟩ := hall
  obtain ⟨ε, z, m, N, hL6, hU, hE2⟩ := exists_chart_of_allBranchConditions hq g2.toWildBranchData hg
  obtain ⟨e, he0, heBB, hind⟩ :=
    chartFourIndependence_of_scalarOfDependent hI hq hh (g2.toWildBranchData.chart ε z (g2.A m) N (g2.ps m)) hL6 hU hE2
  obtain ⟨-, ⟨hzT, hz⟩, ⟨hexp, -, -, hBB⟩, ⟨hps1, hps2, -⟩, -, -, -, -, -⟩ := hL6
  have huv := hg.1.2.2.2
  obtain ⟨-, -, -, -, hpsV, hpsU⟩ := hg.2.2.1 m
  have hK : ∀ om, InClosedPolydisc g2.e0 ε om → InClosedPolydisc g2.e0 ε ((g2.A m).map PadicIntToPadicComplex₇ *ᵥ om) := by
    intro om hom
    have := hBB 1 (by simp) om hom
    rwa [one_smul, ← hexp] at this
  refine ⟨g2, fun i => z i (PadicIntVectorToPadicComplex e), m, e, fun i => L6_la' g2.u z (g2.A m) i e, rfl, hM0, ha,
    hT2 e, he0, hd, hind, hN.1, (hg.2.2.1 m).2.2.1, (hN.2 e m m).2.1, (hK2F e).2.1, apply_eq_root_pow_mul,
    fun i => ⟨(hz i _ heBB).1, hZK e i _ (hz i _ heBB).1 (hz i _ heBB).2.1 (hz i _ heBB).2.2.2⟩,
    fun i => ?_⟩
  have := primitive_eq_sum_kronecker_charpoly_coeff isometryEquivarianceOfCoeffAction_holds (g2.toWildBranchData.chart ε z (g2.A m) N (g2.ps m)) ⟨hzT, hz⟩ hps1 hps2
    huv hpsV hpsU hK i e heBB
  exact this

end Y
end PadicSections
