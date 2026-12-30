import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Idempotent

namespace AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def eigenHomRowsWeightZeroOne (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] {R : ℕ}
    (b : Fin R → (⊤ : Subgroup V)) (ρ : H0 →* MulAut V) (HW : Subgroup (padicInertiaSubgroup p)) :
    Set (Fin R → ℂ_[p]) :=
  {r | ∃ (w : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p]), (w = 0 ∨ w = 1) ∧
    isCyclotomicEigenHom p ρ ⊤ HW w ψ ∧ r = fun j => ψ (b j)}

theorem projector_mul_self_of_free_basis {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (ρ : H0 →* MulAut V) {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R b) (hW : homSpannedByWeightsZeroOne p H0 V ρ) (hp2 : p ≠ 2)
    (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p R)) (hMod : isSemilinearModuleData p H a U)
    (hHH0 : H ≤ H0)
    (hFz : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      ∀ φ ∈ crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ), ∀ j,
        φ ⟨ρ σ (b j : V), Subgroup.mem_top _⟩ =
          ∑ i, φ (b i) * evalPadicIntSeries p
            (fun k => (((1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (b k) : ℂ_[p]) - 1)) (U σ i j))
    (k : ℕ) (Th : Fin R × (Fin R →₀ ℕ) → Fin R × (Fin R →₀ ℕ) → ℂ_[p])
    (hMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th) :
    senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th := by
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := hMod.1
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨ha1, hcont⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.mod_cong p hMod k
  have hHzo := AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.torsionPointFixingSubgroup_open p hHo k ha1 hMod.2.1 hcont
  have hHzH := AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hDz := (senMatrix_at_torsion_point p hp3 H (AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.torsionPointFixingSubgroup p H a k ha1 hMod.2.1) a U k 0 Th hMod
    (fun _ => by simp) hHzo hHzH (AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1) hMat hDer).1
  generalize AbsoluteGrothendieck.FreeProPHodgeTateWeights.D.torsionPointFixingSubgroup p H a k ha1 hMod.2.1 = Hz at hHzo hHzH hDz
  obtain ⟨HW, hWo, -, hWsp⟩ := hW
  have hSsp : Submodule.span ℂ_[p] (eigenHomRowsWeightZeroOne p H0 V b ρ HW) = ⊤ := by
    rw [eq_top_iff]
    have hA1 := (free_basis_exists_homs p V ⊤ R b (by simp) hPicZeroTorsionFree).2.2 1 (isPPowerOrderChar_one p)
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
      (∀ m, r m ∈ eigenHomRowsWeightZeroOne p H0 V b ρ HW) ∧ LinearIndependent ℂ_[p] r := by
    obtain ⟨bb, hbS, hbsp, hbli⟩ := exists_linearIndependent ℂ_[p] (eigenHomRowsWeightZeroOne p H0 V b ρ HW)
    have hbtop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range ((↑) : bb → Fin R → ℂ_[p])) := by
      rw [Subtype.range_coe, hbsp, hSsp]
    let eqv := (Module.Basis.mk hbli hbtop).indexEquiv (Pi.basisFun ℂ_[p] (Fin R))
    exact ⟨fun m => (eqv.symm m : Fin R → ℂ_[p]), fun m => hbS (eqv.symm m).2,
      hbli.comp _ eqv.symm.injective⟩
  have hrS' : ∀ m, ∃ (w : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p]), (w = 0 ∨ w = 1) ∧
      isCyclotomicEigenHom p ρ ⊤ HW w ψ ∧ r m = fun j => ψ (b j) := fun m => hrS m
  choose w ψr hw01 hEig hr using hrS'
  have hRu : IsUnit (Matrix.of r) := Matrix.linearIndependent_rows_iff_isUnit.1 hrli
  have hdet : IsUnit (Matrix.of r).det := (Matrix.isUnit_iff_isUnit_det (A := Matrix.of r)).1 hRu
  have hRQ : Matrix.of r * (Matrix.of r)⁻¹ = 1 := Matrix.mul_nonsing_inv (A := Matrix.of r) hdet
  have hQR : (Matrix.of r)⁻¹ * Matrix.of r = 1 := Matrix.nonsing_inv_mul (A := Matrix.of r) hdet
  generalize (Matrix.of r)⁻¹ = Q at hRQ hQR
  have hrow : ∀ σ : padicInertiaSubgroup p, σ ∈ Hz → σ ∈ HW → ∀ m j,
      ∑ i, r m i * fibreMatrix p U 0 σ i j =
        (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w m : ℤ_[p]ˣ) : ℤ_[p]) * σ • r m j := by
    intro σ hσz hσW m j
    have hσH := hHzH hσz
    have hZ : ψr m ∈ crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) :=
      ⟨(hEig m).1.1, fun u v => by rw [(hEig m).1.2]; simp⟩
    have hF := hFz ⟨σ, hHH0 hσH⟩ hσH (ψr m) hZ j
    have hE := (hEig m).2 ⟨σ, hHH0 hσH⟩ hσW (b j) (Subgroup.mem_top _)
    have h0 : (fun k => (((1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (b k) : ℂ_[p]) - 1)) = 0 := by
      funext k; simp
    rw [h0] at hF
    rw [hr m]
    simp only
    rw [← hE, hF]
    rfl
  have hcol : ∀ σ : padicInertiaSubgroup p, σ ∈ Hz → σ ∈ HW → ∀ m,
      semilinearMatrixAction p (fibreMatrix p U 0) σ (fun i => Q i m) =
        (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w m : ℤ_[p]ˣ) : ℤ_[p]) • fun i => Q i m := by
    intro σ hσz hσW m
    have hinj : ∀ x y : Fin R → ℂ_[p], Matrix.of r *ᵥ x = Matrix.of r *ᵥ y → x = y := by
      intro x y hxy
      have := congrArg (fun z => Q *ᵥ z) hxy
      simpa only [Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec] using this
    apply hinj
    funext l
    have hδ : ∑ j, r l j * Q j m = (1 : Matrix (Fin R) (Fin R) ℂ_[p]) l m := by
      rw [← hRQ]; rfl
    have hσδ : σ • (1 : Matrix (Fin R) (Fin R) ℂ_[p]) l m =
        (1 : Matrix (Fin R) (Fin R) ℂ_[p]) l m := by
      rw [Matrix.one_apply]
      split_ifs
      · exact inertia_smul_one_complexPadic p σ
      · exact inertia_smul_zero_complexPadic p σ
    calc (Matrix.of r *ᵥ semilinearMatrixAction p (fibreMatrix p U 0) σ fun i => Q i m) l
        = ∑ i, r l i * ∑ j, fibreMatrix p U 0 σ i j * σ • Q j m := by
          simp only [Matrix.mulVec, dotProduct, semilinearMatrixAction, tsum_fintype, Matrix.of_apply]
      _ = ∑ j, (∑ i, r l i * fibreMatrix p U 0 σ i j) * σ • Q j m := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w l : ℤ_[p]ˣ) : ℤ_[p]) *
            σ • ∑ j, r l j * Q j m := by
          simp only [hrow σ hσz hσW, inertia_smul_sum_mul_fin, Finset.mul_sum, mul_assoc]
      _ = (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w m : ℤ_[p]ˣ) : ℤ_[p]) *
            (1 : Matrix (Fin R) (Fin R) ℂ_[p]) l m := by
          rw [hδ, hσδ]
          by_cases hlm : l = m
          · subst hlm; rfl
          · rw [Matrix.one_apply_ne hlm, mul_zero, mul_zero]
      _ = (Matrix.of r *ᵥ ((rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w m : ℤ_[p]ˣ) : ℤ_[p]) •
            fun i => Q i m)) l := by
          rw [← hδ]
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hvn0 : vectorSupNorm p (fun _ : Fin R => (0 : ℂ_[p])) = 0 := by
    simp [vectorSupNorm, Real.iSup_const_zero]
  have hDiff : ∀ m, hasSenDerivAt p Hz (fibreMatrix p U 0) (fun i => Q i m)
      ((w m : ℂ_[p]) • fun i => Q i m) := by
    intro m
    refine ⟨by rw [tendstoZeroCofinite, Filter.cofinite_eq_bot]; exact Filter.tendsto_bot,
      Hz ⊓ HW, by rw [Subgroup.coe_inf]; exact hHzo.inter hWo, inf_le_left, ?_, ?_⟩
    · intro σ hσ hχ
      rw [hcol σ hσ.1 hσ.2, hχ]
      simp
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      obtain ⟨⟨hσz, hσW⟩, hχ⟩ := hσ
      dsimp only
      rw [hcol σ hσz hσW]
      convert hvn0.symm using 2
      funext i
      rcases hw01 m with h | h
      · rw [h]
        simp
      · rw [h]
        have hc := sub_ne_zero.2 (chiC_ne p σ hχ)
        simp only [zpow_one, rankOneBaseCp_iota_inertiaCyclotomicChar, Pi.smul_apply, smul_eq_mul, Int.cast_one, one_mul]
        rw [show cyclotomicCharCp p σ * Q i m - Q i m = (cyclotomicCharCp p σ - 1) * Q i m by ring,
          ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]
  have hPQ : senMatrixConstTerm p Th * Q = Q * Matrix.diagonal fun m => (w m : ℂ_[p]) := by
    ext i m
    have h1 := hDz.1 (fun i => Q i m) _
      (by rw [tendstoZeroCofinite, Filter.cofinite_eq_bot]; exact Filter.tendsto_bot) (hDiff m)
    have h2 := congrFun h1 i
    simp only [infiniteMatrixMulVec, tsum_fintype, Pi.smul_apply, smul_eq_mul, senMatrixAt_zero_apply] at h2
    rw [Matrix.mul_diagonal, Matrix.mul_apply, ← h2, mul_comm]
  have hP : senMatrixConstTerm p Th = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r := by
    rw [← hPQ, Matrix.mul_assoc, hQR, Matrix.mul_one]
  have hDD : Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.diagonal (fun m => (w m : ℂ_[p])) =
      Matrix.diagonal fun m => (w m : ℂ_[p]) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext m
    rcases hw01 m with h | h <;> simp [h]
  rw [hP]
  calc Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r *
        (Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r)
      = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * (Matrix.of r * Q) *
          Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r := by
        simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r := by
        rw [hRQ, Matrix.mul_one, Matrix.mul_assoc Q, hDD]

end

end AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector
