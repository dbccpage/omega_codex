import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.FirstOrderMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.LevelIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FirstOrderMinorVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator

namespace AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps
  MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem rank_le_finrank_ker_one_sub {K : Type} [Field K] {R : ℕ} (P : Matrix (Fin R) (Fin R) K) (hPP : P * P = P) :
    P.rank ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' (1 - P))) := by
  have hle : LinearMap.range (Matrix.toLin' P) ≤ LinearMap.ker (Matrix.toLin' (1 - P)) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      sub_mul, one_mul, hPP, sub_self, Matrix.zero_mulVec]
  have h1 : Module.finrank K (LinearMap.range (Matrix.toLin' P)) = P.rank := rfl
  have h2 := Submodule.finrank_mono hle
  omega

theorem firstOrder_minor_bound_uniform_in_level (hExistsTypeProjector : ProjectorIdempotentKernelBound p) (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) :
    ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ (hp2 : p ≠ 2) H a U, FoxMagnusCoordinates p ρ α β x H a U → ∀ (C0 : ℝ) (y : Fin (g * 2 + m) → ℂ_[p]),
    ∃ C : ℝ, ∀ (k : ℕ)
      (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      matrixSupNorm Th ≤ (p : ℝ) ^ ((k : ℝ) + C0) → (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
      ∀ I J : Finset (Fin (g * 2 + m)), I.card = g + 1 → J.card = g + 1 →
        ‖minorEpsCoeff (g + 1) (1 - senMatrixConstTerm p Th) (-firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Th y) I J‖ ≤
          (p : ℝ) ^ (C - (k : ℝ)) := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hPH hp2 H a U hFox C0 y
  have hX1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hX0 : (0 : ℝ) < p := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ∑ i, ‖y i‖ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb p (max Y 1) := ⟨_, rfl⟩
  have hYL : Y ≤ (p : ℝ) ^ L := by
    rw [hLdef, Real.rpow_logb hX0 hX1.ne' (lt_of_lt_of_le one_pos (le_max_right Y 1))]
    exact le_max_left Y 1
  refine ⟨((g * 2 + m : ℕ) : ℝ) + 2 + ((g + 1 : ℕ) : ℝ) * max C0 0 + L, ?_⟩
  intro k Th hM hD hTh hyP I J hI hJ
  obtain ⟨hPP, hker⟩ := hExistsTypeProjector H0 V ρ g m α β x e hPH hp2 H a U hFox k Th hM hD
  obtain ⟨hrank, hcut, s, q, π, hs, hyc⟩ :=
    hCuspTorsionRelations (AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p) hp2 g m H a U hFox.2.1 k Th hM hD hPP
  have hev0 := oneSubSenMatrixAtZero_holds p (g * 2 + m) (g * 2 + m) (sharpRootEpsilonSubOne p hp2 k) Th y
  have hrk : ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → g + m ≤ Module.finrank ℂ_[p]
      (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)))) := by
    intro z hz hcz
    by_cases hz0 : z = 0
    · subst hz0
      rw [hev0.1, ← hrank]
      exact rank_le_finrank_ker_one_sub _ hPP
    · exact hker z hz hcz hz0
  have hlvl := firstOrder_minor_bound_at_level p hp2 g m k Th hM y hrk hcut s q π hs (hyc y hyP).2 I J hI hJ
  refine hlvl.trans ?_
  have hM1 : max 1 (matrixSupNorm Th) ≤ (p : ℝ) ^ ((k : ℝ) + max C0 0) := by
    refine max_le (Real.one_le_rpow hX1.le (by positivity)) (hTh.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith [le_max_left C0 0])
  have e1 : ((p : ℝ)⁻¹) ^ ((g + 1) * k) = (p : ℝ) ^ (-(((g + 1) * k : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hX0.le, Real.rpow_natCast, inv_pow]
  have e2 : ((p : ℝ) ^ ((k : ℝ) + max C0 0)) ^ (g + 1) =
      (p : ℝ) ^ (((k : ℝ) + max C0 0) * ((g + 1 : ℕ) : ℝ)) :=
    (Real.rpow_mul_natCast hX0.le _ _).symm
  rw [← hYdef]
  have hM0 : 0 ≤ max 1 (matrixSupNorm Th) := zero_le_one.trans (le_max_left _ _)
  calc Y * ((p : ℝ) ^ (((g * 2 + m : ℕ) : ℝ) + 2 - k) * (max 1 (matrixSupNorm Th)) ^ (g + 1)) *
        ((p : ℝ)⁻¹) ^ ((g + 1) * k)
      ≤ (p : ℝ) ^ L * ((p : ℝ) ^ (((g * 2 + m : ℕ) : ℝ) + 2 - k) *
          ((p : ℝ) ^ ((k : ℝ) + max C0 0)) ^ (g + 1)) * ((p : ℝ)⁻¹) ^ ((g + 1) * k) := by
        gcongr
    _ = (p : ℝ) ^ ((((g * 2 + m : ℕ) : ℝ) + 2 + ((g + 1 : ℕ) : ℝ) * max C0 0 + L) - (k : ℝ)) := by
        rw [e1, e2, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
        congr 1
        push_cast
        ring

theorem proj_deriv_proj_eq_zero_of_idempotent_of_cusp (hExistsTypeProjector : ProjectorIdempotentKernelBound p) (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) : ProjDerivProjVanishes p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hPH hp2 H a U hFox n Th hM hD y hy
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨hPP, -⟩ := hExistsTypeProjector H0 V ρ g m α β x e hPH hp2 H a U hFox n Th hM hD
  obtain ⟨hrank, -, s0, q0, π0, -, hyc⟩ :=
    hCuspTorsionRelations (AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p) hp2 g m H a U hFox.2.1 n Th hM hD hPP
  refine ⟨(hyc y hy).1, ?_⟩
  obtain ⟨-, C0, hC0⟩ := existsBoundedActionDerivative_holds p hp3 H a U hFox.2.1.1
  obtain ⟨C, hC⟩ := firstOrder_minor_bound_uniform_in_level p hExistsTypeProjector hCuspTorsionRelations H0 V ρ g m α β x e hPH hp2 H a U hFox C0 y
  refine AbsoluteGrothendieck.MagnusFoxCusps.FirstOrderMinorVanishing.fn_main ℂ_[p] (g * 2 + m) g _ _ hPP (by rw [hrank]; omega) ?_
  intro I J hI hJ
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine ge_of_tendsto' (tendsto_prime_rpow_sub_nat_zero p C) fun k => ?_
  obtain ⟨Thk, hMk, hNk, hDk⟩ := hC0 k
  obtain ⟨hPP', hDD⟩ := projector_and_derivative_eq_of_level p hp2 hFox.2.1.1 n Th hM hD k Thk hMk hDk
  have hDm : firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 n) Th y = firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Thk y := by
    unfold firstOrderMatrixCombination
    exact Finset.sum_congr rfl fun l _ => by rw [hDD l]
  have hyk : ∀ j, ∑ i, y i * senMatrixConstTerm p Thk i j = 0 := by
    intro j
    rw [← hPP']
    exact hy j
  have hk := hC k Thk hMk hDk hNk hyk I J hI hJ
  rw [← hPP', ← hDm] at hk
  exact hk

theorem proj_deriv_proj_eq_zero_of_projector_of_cusp_relations (hExistsTypeProjector : ProjectorIdempotentKernelBound p) (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) : ProjDerivProjVanishes p :=
  proj_deriv_proj_eq_zero_of_idempotent_of_cusp p hExistsTypeProjector hCuspTorsionRelations

end

end AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing
