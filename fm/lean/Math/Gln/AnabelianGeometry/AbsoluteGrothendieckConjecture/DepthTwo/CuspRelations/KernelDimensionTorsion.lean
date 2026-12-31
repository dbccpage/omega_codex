import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelFromRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TraceOfWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FibreRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FiniteOrderCharacters

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem torsionPointKernelRank_holds : torsionPointKernelRank p := by
  classical
  intro H0 V _ _ _ _ _ _ g gen ρ e0 hp2 hHyp H a U hFox k Th hIsMat hDer z hz hz0
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨hHo, hHH0, hMod, -, hFU⟩ := hFox
  have hF : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) := hHyp.2.2.2.1
  have hTw : twistedWeightOneClasses p H0 V ρ g := hHyp.2.2.2.2.2.2.2.2.2
  set b := surfaceBasisTop gen
  obtain ⟨ψ, hψb⟩ := char_exists p hF k (fun j => 1 + z j) hz
  have hzψ : z = fun j => (ψ.1 (b j) : ℂ_[p]) - 1 := by
    funext j
    rw [hψb j]
    ring
  subst hzψ
  set e := fun j => (ψ.1 (b j) : ℂ_[p]) - 1 with he
  have hψ1 : ψ.1 ≠ 1 := by
    intro h1
    apply hz0
    funext j
    simp [he, h1]
  have hIsChar : IsPPowerOrderChar p ⊤ ψ.1 := ⟨ψ.2.1, k, ψ.2.2⟩
  obtain ⟨H1, hH1o, -, hK1, φ, hφZ, hφB, hφtw⟩ := hTw ψ.1 hIsChar hψ1
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 ⊓ H1 with hHzdef
  have hHzH : Hz ≤ H := fun σ hσ => torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1 hσ.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := by
    rw [hHzdef, Subgroup.coe_inf]
    exact (torsionPointFixingSubgroup_open p hHo k ha1 hMod.2.1 hac).inter hH1o
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := fun σ hσ =>
    torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1 σ hσ.1
  have hKz : actionPreservesSubgroup p ρ Hz (⊤ : Subgroup V) := fun σ _ u => by simp
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U k e Th hMod hz hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows ρ (⊤ : Subgroup V) b ψ.1 ψ.2.1 k ψ.2.2 Hz (hHzH.trans hHH0) hKz U
    (fun σ hσ φ' hφ' j => hFU σ (hHzH hσ) ψ.1 hIsChar φ' hφ' j)
    (fun σ hσ => (hHzF σ hσ).1)
    (fun σ hσ v h => hK1.2 σ hσ.2 v h)
  set c := sharpRootEpsilonSubOne p hp2 k
  set M := Matrix.of (senMatrixAt p c e Th)
  have hj : ∀ j, Matrix.vecMul e M = 0 ∧
      ∃ β : ℂ_[p], Matrix.vecMul (fun i => φ j (b i)) M = (fun i => φ j (b i)) + β • e := by
    intro j
    obtain ⟨cc, hcc⟩ := hrows.2 (φ j) 1 H1 (hφZ j) (fun σ hσ => hφtw σ hσ j)
    have hH2 : IsOpen ((Hz ⊓ H1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]
      exact hHzo.inter hH1o
    obtain ⟨h0, β, hβ⟩ := vecMul_derivative_of_weight_row p hp3 hHzo hDz e (fun i => φ j (b i)) 1 hH2 cc hrows.1 hcc
    refine ⟨h0, β, ?_⟩
    rw [hβ]
    simp
  choose he0 β hβ using hj
  set w : Fin g → Fin (g * 2) → ℂ_[p] := fun j => (fun i => φ j (b i)) + β j • e with hw
  have hwN : ∀ j, Matrix.vecMul (w j) (1 - M) = 0 := by
    intro j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hw]
    simp only
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, hβ j, he0 j, smul_zero, add_zero, sub_self]
  have hli : LinearIndependent ℂ_[p] w := by
    refine Fintype.linearIndependent_iff.2 fun cf hcf => ?_
    set Φ := ∑ j, cf j • φ j with hΦ
    set s := ∑ j, cf j * β j with hs
    have hpsi := AbsoluteGrothendieck.FreeProPHodgeTateWeights.locallyConstant_char_sub_one_mem_crossedHomSubmodule (⊤ : Subgroup V) ψ.1 ψ.2.1
    have hΦZ : Φ ∈ crossedHomSubmodule p ⊤ ψ.1 :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hφZ j)
    have hβZ : ((-s) • fun v => (ψ.1 v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p ⊤ ψ.1 :=
      Submodule.smul_mem _ _ hpsi
    have hvals : ∀ i, Φ (b i) = ((-s) • fun v => (ψ.1 v : ℂ_[p]) - 1) (b i) := by
      intro i
      have h := congrFun hcf i
      simp only [hw, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.zero_apply] at h
      simp only [hΦ, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h' : ∑ x, cf x * (φ x (b i) + β x * e i) =
          ∑ x, cf x * φ x (b i) + (∑ j, cf j * β j) * e i := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h'] at h
      show _ = (-_) * e i
      linear_combination h
    have hopen : IsOpen ((⊤ : Subgroup V) : Set V) := by simp
    have huniq := ((free_basis_exists_homs p V (⊤ : Subgroup V) (g * 2) b hopen hF).2.2 ψ.1 hIsChar
      (fun i => Φ (b i))).unique ⟨hΦZ, fun i => rfl⟩ ⟨hβZ, fun i => (hvals i).symm⟩
    have hΦB : Φ ∈ coboundarySubmodule p ⊤ ψ.1 := by
      rw [huniq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    intro i
    exact congrFun (hφB cf hΦB) i
  rw [seriesMatrixEval_oneSubSenMatrix p hp3 hp2 k Th hIsMat e hz]
  exact le_finrank_ker_of_independent_rows g (1 - M) w hli hwN

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
