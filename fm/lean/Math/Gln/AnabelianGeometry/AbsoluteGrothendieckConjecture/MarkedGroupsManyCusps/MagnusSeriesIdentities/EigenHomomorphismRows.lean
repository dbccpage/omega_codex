import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def eigenHomRows₂ {H0 : Subgroup (padicInertiaSubgroup p)} (V : Type) [Group V] [TopologicalSpace V] {R : ℕ}
    (b : Fin R → (⊤ : Subgroup V)) (ρ : H0 →* MulAut V) (HW : Subgroup (padicInertiaSubgroup p)) :
    Set (Fin R → ℂ_[p]) :=
  {r | ∃ (w : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p]), (w = 0 ∨ w = 1) ∧
    isCyclotomicEigenHom p ρ ⊤ HW w ψ ∧ r = fun j => ψ (b j)}

theorem hom_eq_sum_basis_mul_magnus {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R (b))
    (μ : V → List (Fin R) → ℤ_[p]) (hMag : IsMagnusSeries₂ p b μ)
    (ψ : (⊤ : Subgroup V) → ℂ_[p]) (hψ : isContinuousHomToCp p ⊤ ψ) (u : (⊤ : Subgroup V)) :
    ψ u = ∑ i, ψ (b i) * padicIntToComplexPadic p (μ (u : V) [i]) := by
  have hA1 := (free_basis_exists_homs p V ⊤ R (b) (by simp) hPicZeroTorsionFree).2.2 1
    (isPPowerOrderChar_one p) (fun i => ψ (b i))
  have hZψ : ψ ∈ crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) :=
    ⟨hψ.1, fun u v => by rw [hψ.2]; simp⟩
  have hZf : (fun u : (⊤ : Subgroup V) =>
      ∑ i, ψ (b i) * padicIntToComplexPadic p (μ (u : V) [i])) ∈
      crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) := by
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul
      ((rankOneBaseCp p).ι_cont.comp ((hMag.1 [i]).comp continuous_subtype_val)), fun u v => ?_⟩
    simp only [Subgroup.coe_mul, hMag.2.2.1, wordSeriesMul_singleton, hMag.2.1, one_mul, mul_one, map_add,
      mul_add, Finset.sum_add_distrib, MonoidHom.one_apply, Units.val_one]
    ring
  have hval : ∀ j, (fun u : (⊤ : Subgroup V) =>
      ∑ i, ψ (b i) * padicIntToComplexPadic p (μ (u : V) [i])) (b j) =
      ψ (b j) := by
    intro j
    simp only [hMag.2.2.2 j, wordSeriesOnePlusX]
    simp [apply_ite, Finset.sum_ite_eq']
  exact congrFun (hA1.unique ⟨hZψ, fun i => rfl⟩ ⟨hZf, hval⟩) u

theorem sum_eigenHom_mul_repMatrix_eq_cyclotomicCharPow {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ}
    (b : Fin R → (⊤ : Subgroup V)) (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R (b))
    (ρ : H0 →* MulAut V) (μ : V → List (Fin R) → ℤ_[p]) (hMag : IsMagnusSeries₂ p b μ)
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p])
    (hA : ∀ σ : H0, ∀ v w, μ (ρ σ v) w.1 = ∑ w', A σ w w' * μ v w'.1)
    (HW : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p])
    (hE : isCyclotomicEigenHom p ρ ⊤ HW k ψ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ HW) (j : Fin R) :
    ∑ i, ψ (b i) * repMatrixComplexPadic p A σ (wordOfLetter i) (wordOfLetter j) =
      cyclotomicCharPow p σ k * (σ : padicInertiaSubgroup p) • ψ (b j) := by
  have h1 := hE.2 σ hσ (b j) (Subgroup.mem_top _)
  rw [hom_eq_sum_basis_mul_magnus p b hPicZeroTorsionFree μ hMag ψ hE.1] at h1
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hx : μ ((ρ σ) (b j : V)) [i] =
      ∑ w', A σ (wordOfLetter i) w' * μ (b j : V) w'.1 := hA σ _ (wordOfLetter i)
  show padicIntToComplexPadic p (A σ (wordOfLetter i) (wordOfLetter j)) = padicIntToComplexPadic p (μ ((ρ σ) (b j : V)) [i])
  rw [hx]
  congr 1
  simp only [hMag.2.2.2 j, gen1_w p j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem isDiagonalisableZeroOne_lengthOneBlock (hp2 : p ≠ 2) {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ}
    (b : Fin R → (⊤ : Subgroup V)) (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R b)
    (ρ : H0 →* MulAut V) (hW : homSpannedByWeightsZeroOne p H0 V ρ) (μ : V → List (Fin R) → ℤ_[p])
    (hMag : IsMagnusSeries₂ p b μ) (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p])
    (hAct : isMagnusCoordAction p ρ μ 2 A) (Θ : nonemptyWordLe R 2 → nonemptyWordLe R 2 → ℂ_[p])
    (hDer : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ) : isDiagonalisableZeroOne p (lengthOneBlock p Θ) := by
  obtain ⟨HW, hWo, -, hWsp⟩ := hW
  have hSsp : Submodule.span ℂ_[p] (eigenHomRows₂ p V b ρ HW) = ⊤ := by
    rw [eq_top_iff]
    have hA1 := (free_basis_exists_homs p V ⊤ R (b) (by simp) hPicZeroTorsionFree).2.2 1
      (isPPowerOrderChar_one p)
    intro v _
    obtain ⟨φ, ⟨hφc, hφm⟩, hφg⟩ := (hA1 v).exists
    have hφ : isContinuousHomToCp p ⊤ φ := ⟨hφc, fun u w => by rw [hφm]; simp⟩
    obtain ⟨n, c, ψ, kk, hk, hφe⟩ := hWsp φ hφ
    have hv : v = ∑ i, c i • (fun j => ψ i (b j)) := by
      funext j
      rw [← hφg j, hφe]
      simp [Finset.sum_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨kk i, ψ i, (hk i).1, (hk i).2, rfl⟩)
  obtain ⟨r, hrS, hrli⟩ : ∃ r : Fin R → Fin R → ℂ_[p],
      (∀ m, r m ∈ eigenHomRows₂ p V b ρ HW) ∧ LinearIndependent ℂ_[p] r := by
    obtain ⟨bb, hbS, hbsp, hbli⟩ := exists_linearIndependent ℂ_[p] (eigenHomRows₂ p V b ρ HW)
    have hbtop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range ((↑) : bb → Fin R → ℂ_[p])) := by
      rw [Subtype.range_coe, hbsp, hSsp]
    let eqv := (Module.Basis.mk hbli hbtop).indexEquiv (Pi.basisFun ℂ_[p] (Fin R))
    exact ⟨fun m => (eqv.symm m : Fin R → ℂ_[p]), fun m => hbS (eqv.symm m).2,
      hbli.comp _ eqv.symm.injective⟩
  have hrS' : ∀ m, ∃ (w : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p]), (w = 0 ∨ w = 1) ∧
      isCyclotomicEigenHom p ρ ⊤ HW w ψ ∧ r m = fun j => ψ (b j) := fun m => hrS m
  choose w ψr hw01 hEig hr using hrS'
  have hrowΘ : ∀ m j, ∑ i, r m i * lengthOneBlock p Θ i j = (w m : ℂ_[p]) * r m j := by
    intro m j
    have hc : ∀ σ ∈ H0, σ ∈ HW → ∀ w', ∑ x, lengthOneCovector p (r m) x * repMatrixComplexPadic p A σ x w' =
        cyclotomicCharPow p σ (w m) * σ • lengthOneCovector p (r m) w' := by
      intro σ hσ0 hσW w'
      refine lengthOneCovector_eigen p A σ (w m) (r m) (fun j => ?_) (hAct.2.1 σ) w'
      rw [hr m]
      exact sum_eigenHom_mul_repMatrix_eq_cyclotomicCharPow p b hPicZeroTorsionFree ρ μ hMag A hAct.1 HW (w m) (ψr m) (hEig m) ⟨σ, hσ0⟩ hσW j
    have h := covector_eigen_of_hasSenDerivAt p H0 (repMatrixComplexPadic p A) Θ hDer (lengthOneCovector p (r m)) (w m)
      (fun v d hD => senDeriv_cyclotomic_eigen_sum_key p hp2 H0 HW hWo _ _ (w m) (hw01 m) hc v d hD) (wordOfLetter j)
    rw [lengthOneCovector_dot, lengthOneCovector_w1] at h
    exact h
  have hRu : IsUnit (Matrix.of r) := Matrix.linearIndependent_rows_iff_isUnit.1 hrli
  have hdet : IsUnit (Matrix.of r).det := (Matrix.isUnit_iff_isUnit_det (A := Matrix.of r)).1 hRu
  have hRQ : Matrix.of r * (Matrix.of r)⁻¹ = 1 := Matrix.mul_nonsing_inv (A := Matrix.of r) hdet
  have hQR : (Matrix.of r)⁻¹ * Matrix.of r = 1 := Matrix.nonsing_inv_mul (A := Matrix.of r) hdet
  generalize (Matrix.of r)⁻¹ = Q at hRQ hQR
  have hRT : Matrix.of r * lengthOneBlock p Θ =
      Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r := by
    ext m j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    exact hrowΘ m j
  have hTQ : lengthOneBlock p Θ * Q = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) := by
    calc lengthOneBlock p Θ * Q = Q * (Matrix.of r * lengthOneBlock p Θ) * Q := by
          rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * (Matrix.of r * Q) := by
          rw [hRT]
          simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) := by rw [hRQ, Matrix.mul_one]
  refine ⟨R, fun l i => Q i l, w, hw01, fun l => ?_, fun v => ⟨Matrix.mulVec (Matrix.of r) v, ?_⟩⟩
  · funext i
    have h := congrFun (congrFun hTQ i) l
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [h, mul_comm]
  · have h := congrArg (fun M => Matrix.mulVec M v) hQR
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
    funext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← h]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _


theorem lengthOneBlockDiagonalisable_holds : LengthOneBlockDiagonalisable p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e μ A Θ hG
  obtain ⟨hP, hMag, hAct, hDer⟩ := hG
  have hp2 := hP.1
  have hW := hP.2.2.2.2.2.2.2.2.2.1
  exact isDiagonalisableZeroOne_lengthOneBlock p hp2 (bs α β x) (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p H0 V ρ g m α β x e hP) ρ hW μ hMag A hAct
    Θ hDer

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
