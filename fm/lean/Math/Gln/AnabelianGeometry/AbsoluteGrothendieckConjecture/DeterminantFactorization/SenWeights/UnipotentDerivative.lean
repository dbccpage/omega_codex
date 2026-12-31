import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.CovectorKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.WeightCovectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def unipotentRepThree (g l : padicInertiaSubgroup p → ℤ_[p]) (σ : padicInertiaSubgroup p) : Matrix (Fin 3) (Fin 3) ℤ_[p] :=
  !![1, 0, 0; g σ, 1, 0; l σ, 0, 1]

def unipotentRepTwo (l : padicInertiaSubgroup p → ℤ_[p]) (σ : padicInertiaSubgroup p) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1, 0; l σ, 1]

theorem inertia_smul_one₂ (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 := smul_one (σ : padicAbsGaloisGroup p)

theorem inertia_smul_zero₂ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 := smul_zero (σ : padicAbsGaloisGroup p)

theorem cyclotomicCharCp_eq_iota_cyclotomicChar (σ : padicInertiaSubgroup p) : cyclotomicCharCp p σ = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) := rfl

theorem tendstoZeroCofinite_fin₂ {n : ℕ} (v : Fin n → ℂ_[p]) : tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem B_rep (H : Subgroup (padicInertiaSubgroup p)) (g l : padicInertiaSubgroup p → ℤ_[p])
    (hg : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) (hl : ∀ σ ∈ H, ∀ τ ∈ H, l (σ * τ) = l σ + l τ)
    (hgc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ g σ)
    (hlc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ l σ) :
    isContinuousPadicRep p H (unipotentRepThree g l) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotentRepThree, Matrix.mul_apply, Fin.sum_univ_three, hg σ hσ τ hτ, hl σ hσ τ hτ, add_comm]
  · filter_upwards [hgc k, hlc k] with σ h1 h2 hσ i j
    fin_cases i <;> fin_cases j <;> simp [unipotentRepThree, Matrix.one_apply, h1 hσ, h2 hσ]

theorem B2_rep (H : Subgroup (padicInertiaSubgroup p)) (l : padicInertiaSubgroup p → ℤ_[p])
    (hl : ∀ σ ∈ H, ∀ τ ∈ H, l (σ * τ) = l σ + l τ)
    (hlc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ l σ) :
    isContinuousPadicRep p H (unipotentRepTwo l) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotentRepTwo, Matrix.mul_apply, Fin.sum_univ_two, hl σ hσ τ hτ, add_comm]
  · filter_upwards [hlc k] with σ h2 hσ i j
    fin_cases i <;> fin_cases j <;> simp [unipotentRepTwo, Matrix.one_apply, h2 hσ]

theorem col_fix {n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (V : padicInertiaSubgroup p → Fin n → Fin n → ℂ_[p]) (Θ : Fin n → Fin n → ℂ_[p])
    (hΘ : isSenDerivMatrix p H V Θ) (k : Fin n)
    (hV : ∀ σ ∈ H, ∀ i, V σ i k = if i = k then 1 else 0) (i : Fin n) : Θ i k = 0 := by
  set e : Fin n → ℂ_[p] := fun j => if j = k then 1 else 0 with he
  have hse : ∀ (σ : padicInertiaSubgroup p) (j : Fin n), σ • e j = e j := by
    intro σ j
    simp only [he]
    split_ifs
    · exact inertia_smul_one₂ σ
    · exact inertia_smul_zero₂ σ
  have hρ : ∀ σ ∈ H, semilinearMatrixAction p V σ e = e := by
    intro σ hσ
    funext i
    simp only [semilinearMatrixAction, tsum_fintype, hse]
    simp [he, hV σ hσ]
  have hD : hasSenDerivAt p H V e 0 := by
    refine ⟨tendstoZeroCofinite_fin₂ _, H, hH, le_rfl, fun σ hσ _ => hρ σ hσ, ?_⟩
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [hρ σ hσ.1]
    simp [vectorSupNorm]
  have h := congrFun (hΘ.1 e 0 (tendstoZeroCofinite_fin₂ e) hD) i
  simp [infiniteMatrixMulVec, tsum_fintype, he] at h
  exact h.symm

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
