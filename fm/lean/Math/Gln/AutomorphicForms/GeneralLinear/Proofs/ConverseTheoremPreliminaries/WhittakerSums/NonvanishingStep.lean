import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.TraceFunctional

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem step (hB : St_base) {T : Finset (Pl k)} {m : ℕ} {W : G k (m + 1) → ℂ} (hW : Fam T 1 W) (l : ℕ) (hl0 : 0 < l)
    (hl : l ≤ m) (γ : GL (Fin m) k) : ∃ ξ : Fin l → k, IsUnipotentFromRow l γ → (IsUnipotentFromRow (l - 1) γ ↔ ξ = lastRow₄ 1) ∧
      ∀ (x : Fin l → EE k) (g : G k (m + 1)), W (up m.le_succ (rat γ) * (col l (infiniteInclusion ∘ x) * g)) =
        exp (L ξ x * I) * W (up m.le_succ (rat γ) * g) := by
  by_cases hγ : IsUnipotentFromRow l γ
  swap
  · exact ⟨0, fun h => absurd h hγ⟩
  obtain ⟨y, a, hy, rfl⟩ := ((hB.mat k m).qz l hl γ).1 hγ
  refine ⟨lastRow₄ a, fun _ => ⟨?_, ?_⟩⟩
  · have hyq : IsUnipotentFromRow (l - 1) y := partialUnipotent_mono_index (Nat.zero_le _) (((hB.mat k m).z0 y).1.1 hy.1)
    rw [← ((hB.mat k l).z0 a).2.2.2.2.2.1 hl0, ← ((hB.mat k m).up l hl a).2.1 (l - 1) (Nat.sub_le _ _)]
    constructor
    · intro h
      have := ((hB.mat k m).qs (l - 1)).2.1 _ _ (((hB.mat k m).qs (l - 1)).2.2 _ hyq) h
      rwa [inv_mul_cancel_left] at this
    · intro h
      exact ((hB.mat k m).qs (l - 1)).2.1 _ _ hyq h
  · intro x g
    have hb := hB.bas k
    have M := hB.mat (Ad k) (m + 1)
    obtain ⟨Y, hYd⟩ : ∃ Y : G k (m + 1), Y = up m.le_succ (rat y) := ⟨_, rfl⟩
    obtain ⟨A, hAd⟩ : ∃ A : GL (Fin l) (Ad k), A = rat a := ⟨_, rfl⟩
    have e1 : up m.le_succ (rat (y * up hl a)) = Y * up (hl.trans m.le_succ) A := by
      rw [map_mul, map_mul, hYd, hAd, ← (M.reductionTheoryField1.2 l m hl m.le_succ).1]
      congr 2
      exact ((hB.mat k m).map (Ad k) (algebraMap k (Ad k))).2.1 l hl a
    have hY : IsUnipotentTrivialColumns₂ l Y := by
      rw [hYd]
      exact (M.up m _ (rat y)).2.2.1 l ((((hB.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.2.2 l hy)
    have hYi : IsUnipotentTrivialColumns₂ l Y⁻¹ := (M.zs l).2.2 _ hY
    obtain ⟨cj1, cj2⟩ := M.cj l (hl.trans m.le_succ) A (infiniteInclusion ∘ x)
    obtain ⟨X', hX'⟩ : ∃ X' : Fin l → Ad k, X' = A.val *ᵥ (infiniteInclusion ∘ x) := ⟨_, rfl⟩
    rw [← hX'] at cj1 cj2
    have hC : IsUnipotentTrivialColumns₂ l (col l X' : G k (m + 1)) := (M.col l X' X').1
    have e2 : Y * up (hl.trans m.le_succ) A * (col l (infiniteInclusion ∘ x) * g) =
        Y * col l X' * Y⁻¹ * (Y * up (hl.trans m.le_succ) A * g) := by
      calc Y * up (hl.trans m.le_succ) A * (col l (infiniteInclusion ∘ x) * g)
          = Y * (up (hl.trans m.le_succ) A * col l (infiniteInclusion ∘ x)) * g := by group
        _ = Y * (col l X' * up (hl.trans m.le_succ) A) * g := by rw [cj1]
        _ = _ := by group
    have hu : IsUnipotentTrivialColumns₂ l (Y * col l X' * Y⁻¹) := (M.zs l).2.1 _ _ ((M.zs l).2.1 _ _ hY hC) hYi
    have hs : SymmetricFunctions.sup 0 (Y * col l X' * Y⁻¹) = lastEntry X' := by
      rw [M.sup 0 _ _ ((M.zs l).2.1 _ _ hY hC).1 hYi.1, M.sup 0 _ _ hY.1 hC.1, (M.col l X' X').2.2 0,
        if_pos ⟨hl0, Nat.lt_succ_of_le hl⟩]
      have := M.sup 0 _ _ hY.1 hYi.1
      rw [mul_inv_cancel, sup_one M] at this
      linear_combination -this
    have hv : ∀ v ∈ T, gv v (Y * col l X' * Y⁻¹) = 1 := by
      intro v _
      have : gv v (col l X' : G k (m + 1)) = 1 := by
        have h0 : pv v ∘ X' = 0 := by
          funext i
          simp only [hX', Function.comp, mulVec, dotProduct, map_sum, map_mul, (hb.infiniteEmbeddingComponents _).2, mul_zero,
            Finset.sum_const_zero, Pi.zero_apply]
        have := (M.map _ (pv v)).1 l X'
        rw [h0, col_zero (hB.mat _ (m + 1))] at this
        exact this
      rw [map_mul, map_mul, this, mul_one, map_inv, mul_inv_cancel]
    rw [e1, e2, hW.2 _ _ hu.1 hv, hs, cj2, map_one, one_mul, hAd]
    have : lastRow₄ (rat a) = algebraMap k (Ad k) ∘ lastRow₄ a := (((hB.mat k l).map (Ad k) (algebraMap k (Ad k))).2.2.2 a).1
    rw [this, psi_dot hB]

end GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
