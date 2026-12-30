import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology

noncomputable section

def seriesEvalCp {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) (f : MvPowerSeries (Fin 1) ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, coeff (Finsupp.single 0 k) f * x ^ k

def torsionRootOfUnity (p : ℕ) [Fact p.Prime] (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p]) (n : ℕ) :
    ℂ_[p] :=
  χ (fun _ => ((p : ℚ_[p]) ^ n)⁻¹)

def formalNormalFormExists : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ)
    (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)),
    A.map constantCoeff * A.map constantCoeff = A.map constantCoeff →
    (1 - A.map constantCoeff) * A.map (coeff (Finsupp.single 0 1)) * A.map constantCoeff = 0 →
    ∃ g : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K), IsUnit g ∧ ∃ Q : Finset (Fin R),
      g.map (fun f => X 0 * pderiv (R := K) 0 f) + A * g =
        g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def firstTwoTaylorCoeffs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p]),
    (∀ t ∈ (rankOneBaseCp p).T, χ t = 1) →
    torsionRootOfUnity p χ n ^ (p ^ (n + 1)) = 1 ∧ ‖torsionRootOfUnity p χ n - 1‖ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ∧
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n),
      constantCoeff (taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) =
          seriesEvalCp (torsionRootOfUnity p χ n - 1) f ∧
        coeff (Finsupp.single 0 1) (taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) =
          ((p : ℂ_[p]) ^ n)⁻¹ * torsionRootOfUnity p χ n *
            seriesEvalCp (torsionRootOfUnity p χ n - 1) (pderiv (R := ℂ_[p]) 0 f)

def torsionPointRelations : Prop :=
  diffQuotNormConvergence →
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isCocycleSenDeriv p U T → ∀ (n m : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ m) = 1 →
      ‖ζ - 1‖ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n →
      T.map (seriesEvalCp (ζ - 1)) * T.map (seriesEvalCp (ζ - 1)) = T.map (seriesEvalCp (ζ - 1)) ∧
      (1 - T.map (seriesEvalCp (ζ - 1))) * T.map (fun f => seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f)) *
        T.map (seriesEvalCp (ζ - 1)) = 0

def diffQuotLimitAtPoint : Prop :=
  diffQuotNormConvergence →
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isCocycleSenDeriv p U T → ∀ (n : ℕ) (x : ℂ_[p]), ‖x‖ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n →
      Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ • ((U a).map (padicSeriesEval p x) - 1))
        (𝓝[≠] 1) (𝓝 (T.map (seriesEvalCp x))) ∧
      Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ •
          (U a).map (fun f => padicSeriesEval p x (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f)))
        (𝓝[≠] 1) (𝓝 (T.map (fun f => seriesEvalCp x (pderiv (R := ℂ_[p]) 0 f))))

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
