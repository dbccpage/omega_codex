import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Eigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Differences

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cubicFunctionCoeff {F : Type} [Group F] {R : ℕ} (b : Fin R → (⊤ : Subgroup F)) :
    (F → ℂ_[p]) →ₗ[ℂ_[p]] (W0 R 4 → ℂ_[p]) where
  toFun g w := if w.1.length ≤ 3 then dif (bw b w.1) g else 0
  map_add' g h := by
    funext w
    simp only [Pi.add_apply]
    split_ifs
    · exact AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_add _ g h
    · simp
  map_smul' c g := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · exact AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul c _ g
    · simp

theorem sum_cubicFunctionCoeff_mul_magnus {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hP : PolynomialFunctionStatement p) (hPro : ProP p F)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup F) R b) (hμ : IsMagnusSeries₂ p b μ) (g : F → ℂ_[p])
    (hg : IsJetFunctional p ⊤ 3 g) (y : F) :
    ∑ w, cubicFunctionCoeff p b g w * padicIntToComplexPadic p (μ y w.1) = g y := by
  obtain ⟨-, hpoly⟩ := hP.2 F R b μ hPro hPicZeroTorsionFree hμ
  have hhi : ∀ w : List (Fin R), 3 < w.length → dif (bw b w) g = 0 := fun w hw =>
    jet_hi g (fun l hl y => hg.2.2.2 l (fun _ _ => Subgroup.mem_top _) hl y) (bw b w)
      (by simp [bw]; exact hw)
  rw [hpoly ℂ_[p] (rankOneBaseCp p).ι (rankOneBaseCp p).ι_cont 3 g hg.1 hhi y]
  symm
  refine Fintype.sum_of_injective (fun w : W0 R 3 => (⟨w.1, w.2.trans (by norm_num)⟩ : W0 R 4))
    (fun w w' h => Subtype.ext (by have := congrArg Subtype.val h; simpa using this)) _ _ ?_ ?_
  · intro w hw
    have h4 : ¬ w.1.length ≤ 3 := fun h => hw ⟨⟨w.1, h⟩, rfl⟩
    simp [cubicFunctionCoeff, h4]
  · intro w
    simp [cubicFunctionCoeff, w.2, mul_comm]

theorem eigenform_of_weightVector (hp2 : p ≠ 2) (hL : CovectorEigenform p) (hP : PolynomialFunctionStatement p) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) {R : ℕ}
    {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]} (hPro : ProP p F)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup F) R b) (hμ : IsMagnusSeries₂ p b μ) (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix (W0 R 4) (W0 R 4) ℤ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hle1 : H1 ≤ H0)
    (hB : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : F) (w : W0 R 4),
      μ (ρ σ v) w.1 = ∑ w', B σ w w' * μ v w'.1)
    (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ)
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (g : F → ℂ_[p])
    (hg : IsJetFunctional p ⊤ 3 g) (k : ℤ) (hW : HasCyclotomicWeightOn p ρ H k g) :
    (∀ w : W0 R 4, w.1.length = 4 → cubicFunctionCoeff p b g w = 0) ∧
      ∃ k : ℤ, ∀ y, ∑ w, cubicFunctionCoeff p b g w * tt p Θ y w = (k : ℂ_[p]) * ∑ w, cubicFunctionCoeff p b g w * y w := by
  refine ⟨fun w hw => by simp [cubicFunctionCoeff, hw], k, fun y => ?_⟩
  have hW' : HasCyclotomicWeightOn p ρ H k (fun v => ∑ w, cubicFunctionCoeff p b g w * padicIntToComplexPadic p (μ v w.1)) := by
    intro σ hσ v
    simp only [sum_cubicFunctionCoeff_mul_magnus p hP hPro hPicZeroTorsionFree hμ g hg]
    exact hW σ hσ v
  have he := eigenform_of_magnus_combination_weight p hp2 hL ρ hμ H1 B hH1 hle1 hB Θ hD H hHo _ k hW'
  simp only [tt, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  have := he w'
  rw [← mul_assoc, ← this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
