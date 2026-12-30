import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Eigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.CubicFunction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.EigenHomomorphismRows

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sum_sum_ite_singleton_mul {R : ℕ} (g : Fin R → ℂ_[p]) (G : W0 R 4 → ℂ_[p]) :
    ∑ w : W0 R 4, (∑ a, if w.1 = [a] then g a else 0) * G w = ∑ a, g a * G (s1 a) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (s1 a)]
  · simp
  · intro w _ hw
    rw [if_neg]
    intro h; apply hw; exact Subtype.ext h
  · simp

theorem sum_ite_s1_eq_singleton {R : ℕ} (g : Fin R → ℂ_[p]) (j : Fin R) :
    (∑ a, if (s1 j : W0 R 4).1 = [a] then g a else 0) = g j := by
  simp [List.cons.injEq]

theorem hom_weight_zero_of_senDeriv_eq_zero (hp2 : p ≠ 2) (hL : CovectorEigenform p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup F) R b) (hμ : IsMagnusSeries₂ p b μ)
    (hW : homSpannedByWeightsZeroOne p H0 F ρ) (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix (W0 R 4) (W0 R 4) ℤ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hle1 : H1 ≤ H0)
    (hB : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : F) (w : W0 R 4),
      μ (ρ σ v) w.1 = ∑ w', B σ w w' * μ v w'.1)
    (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ)
    (φ : Fin R → ℂ_[p]) (hφ : rt p Θ φ = 0) :
    (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ (⊤ : Subgroup F) 0) := by
  obtain ⟨HW, hWo, hWle, hsp⟩ := hW
  have hhom : isContinuousHomToCp p ⊤ (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) := by
    refine ⟨continuous_finsetSum _ fun a _ => continuous_const.mul
      ((rankOneBaseCp p).ι_cont.comp ((hμ.1 [a]).comp continuous_subtype_val)), fun u v => ?_⟩
    show magnusLinearForm p μ φ ((u : F) * v) = _
    exact magnusLinearForm_mul p hμ φ u v
  obtain ⟨n, c, ψ, kk, hk, hφe⟩ := hsp _ hhom
  have hexp : ∀ i u, ψ i u = ∑ a, ψ i (b a) * padicIntToComplexPadic p (μ (u : F) [a]) := fun i u =>
    AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.hom_eq_sum_basis_mul_magnus p b hPicZeroTorsionFree μ hμ (ψ i) (hk i).2.1 u
  set d : Fin n → W0 R 4 → ℂ_[p] := fun i w => ∑ a, if w.1 = [a] then ψ i (b a) else 0
  have hco : ∀ i (v : F), ∑ w, d i w * padicIntToComplexPadic p (μ v w.1) = ψ i ⟨v, Subgroup.mem_top _⟩ := by
    intro i v
    rw [sum_sum_ite_singleton_mul p (fun a => ψ i (b a)) (fun w => padicIntToComplexPadic p (μ v w.1)), hexp]
  have heig : ∀ i j, ∑ a, ψ i (b a) * Θ (s1 a) (s1 j) = (kk i : ℂ_[p]) * ψ i (b j) := by
    intro i j
    have hwt : HasCyclotomicWeightOn p ρ HW (kk i) (fun v => ∑ w, d i w * padicIntToComplexPadic p (μ v w.1)) := by
      intro σ hσ y
      simp only [hco]
      exact (hk i).2.2 σ hσ ⟨y, Subgroup.mem_top _⟩ (Subgroup.mem_top _)
    have h := eigenform_of_magnus_combination_weight p hp2 hL ρ hμ H1 B hH1 hle1 hB Θ hD HW hWo (d i) (kk i) hwt (s1 j)
    rw [sum_sum_ite_singleton_mul p (fun a => ψ i (b a)) (fun w => Θ w (s1 j))] at h
    rw [h]
    simp only [d, sum_ite_s1_eq_singleton]
  have hφj : ∀ j, φ j = ∑ i, c i * ψ i (b j) := by
    intro j
    have h := congrFun hφe (b j)
    simp only [magnusLinearForm, hμ.2.2.2 j, wordSeriesOnePlusX] at h
    rw [← h]
    simp [apply_ite, Finset.sum_ite_eq']
  have hz : ∀ j, ∑ i, c i * ((kk i : ℂ_[p]) * ψ i (b j)) = 0 := by
    intro j
    have h := congrFun hφ j
    simp only [rt, Pi.zero_apply, hφj, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← heig i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hφ2 : ∀ a, φ a = ∑ i, (c i * (1 - (kk i : ℂ_[p]))) * ψ i (b a) := by
    intro a
    rw [hφj a]
    have h := hz a
    rw [← sub_zero (∑ i, c i * ψ i (b a)), ← h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfun : (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) =
      ∑ i, (c i * (1 - (kk i : ℂ_[p]))) • ψ i := by
    funext v
    rw [show (∑ i, (c i * (1 - (kk i : ℂ_[p]))) • ψ i) v =
      ∑ i, (c i * (1 - (kk i : ℂ_[p]))) * ψ i v by simp [Finset.sum_apply]]
    conv_rhs => arg 2; ext i; rw [hexp i v]
    simp only [magnusLinearForm, hφ2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
  rw [hfun]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases (hk i).1 with h0 | h1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨HW, hWo, hWle, by rw [← h0]; exact (hk i).2⟩)
  · rw [h1]; simp

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
