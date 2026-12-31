import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Defs

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

structure WildBranchData (q : ℕ) [Fact q.Prime] (h d : ℕ) where
  ρ : ℝ
  v : Fin d → ℕ → (Fin h → ℂ_[q])
  u : Fin d → ℕ → (Fin h → ℂ_[q])
  e0 : Fin h → ℤ_[q]
  ph : RingAut ℂ_[q]
  ps : ℕ → RingAut ℂ_[q]
  A : ℕ → Matrix (Fin h) (Fin h) ℤ_[q]

variable {q : ℕ} [Fact q.Prime] {h d : ℕ}

noncomputable def RingAutOnVector (s : RingAut ℂ_[q]) (x : Fin h → ℂ_[q]) : Fin h → ℂ_[q] := fun j => s (x j)

def WildBranchData.chart (g : WildBranchData q h d) (ε : ℝ) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q])
    (A : Matrix (Fin h) (Fin h) ℤ_[q]) (N : Matrix (Fin h) (Fin h) ℚ_[q]) (ps : RingAut ℂ_[q]) :
    S5Chart q h d :=
  ⟨g.ρ, ε, g.v, g.u, g.e0, z, A, N, ps, g.ph⟩

def BranchSeriesConverge (g : WildBranchData q h d) : Prop :=
  0 < g.ρ ∧
  (∀ i, Filter.Tendsto (fun n => ‖g.v i n‖ * g.ρ ^ n) Filter.atTop (nhds 0)) ∧
  (∀ i, Filter.Tendsto (fun n => ‖g.u i n‖ * g.ρ ^ n) Filter.atTop (nhds 0)) ∧
  (∀ i n, g.u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • g.v i n)

def BranchSimpleZeroAtCentre (g : WildBranchData q h d) : Prop :=
  ∀ i, ∃ t0 : ℂ_[q], ‖t0‖ ≤ g.ρ ∧
    (fun j => PadicIntToPadicComplex₇ (g.e0 j)) ⬝ᵥ L6_ev (g.v i) t0 = 0 ∧
    (fun j => PadicIntToPadicComplex₇ (g.e0 j)) ⬝ᵥ L6_ev (VectorSeriesDerivative (g.v i)) t0 ≠ 0 ∧
    ∀ t : ℂ_[q], ‖t‖ ≤ g.ρ → (fun j => PadicIntToPadicComplex₇ (g.e0 j)) ⬝ᵥ L6_ev (g.v i) t = 0 → t = t0

def IsometryActsOnBranches (g : WildBranchData q h d) : Prop :=
  ∀ m : ℕ, (∃ M, g.A m = 1 + ((q : ℤ_[q]) ^ m) • M) ∧ g.A m ≠ 1 ∧
    (∀ x, ‖g.ps m x‖ = ‖x‖) ∧
    (∀ x : ℚ_[q], g.ps m (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) ∧
    (∀ i n, RingAutOnVector (g.ps m) (g.v i n) = ((g.A m).map PadicIntToPadicComplex₇)ᵀ *ᵥ g.v i n) ∧
    (∀ i, RingAutOnVector (g.ps m) (g.u i 0) = ((g.A m).map PadicIntToPadicComplex₇)ᵀ *ᵥ g.u i 0)

def ConjugationIsIsometry (g : WildBranchData q h d) : Prop :=
  (∀ x, ‖g.ph x‖ = ‖x‖) ∧
  (∀ x : ℚ_[q], g.ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x)

def BranchCoordinatesIndependent (g : WildBranchData q h d) : Prop :=
  ∀ i, LinearIndependent ℂ_[q] (fun j : Fin h => fun n => g.v i n j)

def BranchScalarOfDependent (g : WildBranchData q h d) : Prop :=
  ∀ (N : Matrix (Fin h) (Fin h) ℚ_[q]) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ g.ρ →
      ¬ LinearIndependent ℂ_[q] ![(N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ L6_ev (g.v i) t,
        L6_ev (g.v i) t, L6_ev (VectorSeriesDerivative (g.v i)) t]) →
    ∃ ν : ℚ_[q], N = ν • 1

def ConjugateBranchesIndependent (g : WildBranchData q h d) : Prop :=
  ∀ (ε : ℝ) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (A : Matrix (Fin h) (Fin h) ℤ_[q])
    (N : Matrix (Fin h) (Fin h) ℚ_[q]) (ps : RingAut ℂ_[q]), 0 < ε →
    ChartZerosSimpleTateSeries (g.chart ε z A N ps) → ChartConjugateBranchesIndependent (g.chart ε z A N ps)

def AllBranchConditions (g : WildBranchData q h d) : Prop :=
  BranchSeriesConverge g ∧ BranchSimpleZeroAtCentre g ∧ IsometryActsOnBranches g ∧ ConjugationIsIsometry g ∧ BranchCoordinatesIndependent g ∧ BranchScalarOfDependent g ∧ ConjugateBranchesIndependent g

def ChartPrimitivesConverge (c : S5Chart q h d) : Prop :=
  ∀ i, Filter.Tendsto (fun n => ‖c.u i n‖ * c.ρ ^ n) Filter.atTop (nhds 0)

def BranchImplicitFunctionOnDisc : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h d : ℕ) (ρ : ℝ) (v : Fin d → ℕ → (Fin h → ℂ_[q]))
    (e0 : Fin h → ℤ_[q]), 0 < ρ →
    (∀ i, Filter.Tendsto (fun n => ‖v i n‖ * ρ ^ n) Filter.atTop (nhds 0)) →
    (∀ i, ∃ t0 : ℂ_[q], ‖t0‖ ≤ ρ ∧ (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (v i) t0 = 0 ∧
      (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (VectorSeriesDerivative (v i)) t0 ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ ρ → (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (v i) t = 0 → t = t0) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q],
      (∀ i, L6_Tate (fun j => PadicIntToPadicComplex₇ (e0 j)) ε (z i)) ∧
      (∀ i om, InClosedPolydisc e0 ε om →
        ‖z i om‖ ≤ ρ ∧ om ⬝ᵥ L6_ev (v i) (z i om) = 0 ∧
        om ⬝ᵥ L6_ev (VectorSeriesDerivative (v i)) (z i om) ≠ 0 ∧
        ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev (v i) t = 0 → t = z i om)

def MatrixLogExists : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h m : ℕ), q ≠ 2 → 1 ≤ m →
    ∀ A M : Matrix (Fin h) (Fin h) ℤ_[q], A = 1 + ((q : ℤ_[q]) ^ m) • M →
    ∃ N : Matrix (Fin h) (Fin h) ℚ_[q],
      A.map PadicIntToPadicComplex₇ = PadicComplexMatrixExp (N.map (algebraMap ℚ_[q] ℂ_[q])) ∧
      ∀ i j, ‖N i j‖ ≤ (q : ℝ) ^ (-(m : ℤ))

def ExpFlowPreservesPolydisc : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ), q ≠ 2 →
    ∀ (e0 : Fin h → ℤ_[q]) (ε : ℝ) (N : Matrix (Fin h) (Fin h) ℚ_[q]), 0 < ε → ε ≤ 1 →
    (∀ i j, ‖N i j‖ ≤ ε / q) →
    ∀ s : ℂ_[q], ‖s‖ ≤ 1 → ∀ om, InClosedPolydisc e0 ε om →
      InClosedPolydisc e0 ε (PadicComplexMatrixExp (s • N.map (algebraMap ℚ_[q] ℂ_[q])) *ᵥ om)

def IsometryEquivarianceOfCoeffAction : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h d : ℕ) (c : S5Chart q h d), ChartZerosSimpleTateSeries c →
    (∀ x, ‖c.ps x‖ = ‖x‖) →
    (∀ x : ℚ_[q], c.ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    (∀ i n, c.u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • c.v i n) →
    (∀ i n, RingAutOnVector c.ps (c.v i n) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.v i n) →
    (∀ i, RingAutOnVector c.ps (c.u i 0) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.u i 0) →
    (∀ om, InClosedPolydisc c.e0 c.ε om → InClosedPolydisc c.e0 c.ε (c.A.map PadicIntToPadicComplex₇ *ᵥ om)) →
    ∀ (i : Fin d) (e : Fin h → ℤ_[q]), InClosedPolydisc c.e0 c.ε (fun j => PadicIntToPadicComplex₇ (e j)) →
      c.ps (FormSeriesDotProduct c.u c.z i (fun j => PadicIntToPadicComplex₇ (e j))) =
        FormSeriesDotProduct c.u c.z i (fun j => PadicIntToPadicComplex₇ ((c.A *ᵥ e) j))

def ConjugateCoordinatesIndependent : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ) (ph : RingAut ℂ_[q]) (w : ℕ → (Fin h → ℂ_[q])),
    LinearIndependent ℂ_[q] (fun j : Fin h => fun n => w n j) →
    ∀ k : ℕ, LinearIndependent ℂ_[q] (fun j : Fin h => fun n => VectorSeriesConjugate ph k w n j)

def ChartScalarOfDependent (c : S5Chart q h d) : Prop :=
  ∀ (k : Fin 4) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ c.ρ →
      ¬ LinearIndependent ℂ_[q] ![(c.N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ
        L6_ev (VectorSeriesConjugate c.ph k (c.v i)) t, L6_ev (VectorSeriesConjugate c.ph k (c.v i)) t,
        L6_ev (VectorSeriesDerivative (VectorSeriesConjugate c.ph k (c.v i))) t]) →
      ∃ ν : ℚ_[q], c.N = ν • 1

def ConjugateScalarCriterion : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ) (ρ : ℝ) (ph : RingAut ℂ_[q]) (w : ℕ → (Fin h → ℂ_[q]))
    (N : Matrix (Fin h) (Fin h) ℚ_[q]), (∀ x, ‖ph x‖ = ‖x‖) →
    (∀ x : ℚ_[q], ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    ((∀ t : ℂ_[q], ‖t‖ ≤ ρ → ¬ LinearIndependent ℂ_[q]
        ![(N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ L6_ev w t, L6_ev w t, L6_ev (VectorSeriesDerivative w) t]) →
      ∃ ν : ℚ_[q], N = ν • 1) →
    ∀ k : ℕ, (∀ t : ℂ_[q], ‖t‖ ≤ ρ → ¬ LinearIndependent ℂ_[q]
        ![(N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ L6_ev (VectorSeriesConjugate ph k w) t,
          L6_ev (VectorSeriesConjugate ph k w) t, L6_ev (VectorSeriesDerivative (VectorSeriesConjugate ph k w)) t]) →
      ∃ ν : ℚ_[q], N = ν • 1

def DependentOfMemSpanPair : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ) (x a b : Fin h → ℂ_[q]),
    x ∈ Submodule.span ℂ_[q] {a, b} → ¬ LinearIndependent ℂ_[q] ![x, a, b]

def MatrixLogNeZero : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[q])
    (N : Matrix (Fin h) (Fin h) ℚ_[q]), A ≠ 1 →
    A.map PadicIntToPadicComplex₇ = PadicComplexMatrixExp (N.map (algebraMap ℚ_[q] ℂ_[q])) → N ≠ 0

def ExistsInvPowLeDiv : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ (q : ℝ) ^ (-(m : ℤ)) ≤ ε / q

def InvLtExpRadius : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ x : ℝ, x ≤ 1 / q → x < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))

def ThirtyFiveLeGenusProduct : Prop :=
  ∀ q l g : ℕ, 3 ≤ q → q ^ 3 < l → 4 ≤ g → 35 ≤ (l - 1) * (g - 1)

theorem exists_chart_of_branchData (hIFT : BranchImplicitFunctionOnDisc) (hLog : MatrixLogExists) (hKeep : ExpFlowPreservesPolydisc)
    (hPs : IsometryEquivarianceOfCoeffAction) (hCo : ConjugateCoordinatesIndependent) (hE : ConjugateScalarCriterion) (hSp : DependentOfMemSpanPair) (hN0 : MatrixLogNeZero)
    (hSm : ExistsInvPowLeDiv) (hRad : InvLtExpRadius) (hq : q ≠ 2) (g : WildBranchData q h d)
    (hg : AllBranchConditions g) :
    ∃ (ε : ℝ) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (m : ℕ) (N : Matrix (Fin h) (Fin h) ℚ_[q]),
      ChartIndependenceHypotheses (g.chart ε z (g.A m) N (g.ps m)) ∧ ChartPrimitivesConverge (g.chart ε z (g.A m) N (g.ps m)) ∧
        ChartScalarOfDependent (g.chart ε z (g.A m) N (g.ps m)) := by
  obtain ⟨⟨hρ, hv, hu, huv⟩, hZ, hAct, hPh, hC, hGE, hGB⟩ := hg
  obtain ⟨ε, hε, hε1, z, hzT, hz⟩ := hIFT q h d g.ρ g.v g.e0 hρ hv hZ
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq3 : 3 ≤ q := by omega
  obtain ⟨m, hm1, hmε⟩ := hSm q hq2 ε hε
  obtain ⟨⟨M, hAM⟩, hA1, hpsI, ps_algebraMap_padic, hpsV, hpsU⟩ := hAct m
  obtain ⟨N, hexp, hNle⟩ := hLog q h m hq hm1 (g.A m) M hAM
  have hNε : ∀ i j, ‖N i j‖ ≤ ε / q := fun i j => (hNle i j).trans hmε
  have hkeep := hKeep q h hq g.e0 ε N hε hε1 hNε
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hεq : ε / q ≤ 1 / q := div_le_div_of_nonneg_right hε1 hqpos.le
  have hE2 : ChartScalarOfDependent (g.chart ε z (g.A m) N (g.ps m)) :=
    fun k i hk => hE q h g.ρ g.ph (g.v i) N hPh.1 hPh.2 (hGE N i) k hk
  refine ⟨ε, z, m, N, ?_, hu, hE2⟩
  unfold ChartIndependenceHypotheses
  refine ⟨⟨hρ, hε, hv, huv⟩, ⟨hzT, hz⟩, ⟨hexp, fun i j => hRad q hq3 _ ((hNε i j).trans hεq),
    ⟨(q : ℤ_[q]) ^ (m - 1) • M, ?_⟩, hkeep⟩, ⟨hpsI, ps_algebraMap_padic, ?_⟩, hPh,
    hGB ε z (g.A m) N (g.ps m) hε ⟨hzT, hz⟩, fun k i => hCo q h g.ph (g.v i) (hC i) k,
    hN0 q h (g.A m) N hA1 hexp, ?_⟩
  · show g.A m = _
    rw [hAM, smul_smul, ← pow_succ']
    congr 3
    omega
  · intro i e he _
    refine hPs q h d (g.chart ε z (g.A m) N (g.ps m)) ⟨hzT, hz⟩ hpsI ps_algebraMap_padic huv hpsV hpsU ?_ i e he
    intro om hom
    have := hkeep 1 (by simp) om hom
    rwa [one_smul, ← hexp] at this
  · intro k i hk
    exact hE2 k i fun t ht => hSp q h _ _ _ (hk t ht)

end Y
end PadicSections
