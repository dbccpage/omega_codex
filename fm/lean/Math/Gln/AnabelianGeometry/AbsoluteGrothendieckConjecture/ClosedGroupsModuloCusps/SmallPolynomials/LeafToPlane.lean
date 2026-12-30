import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SmallPolynomials.Numerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DominationStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R : ℕ}

theorem sum_ite_sub_ite_mul_eq_minor {X : Type} [CommRing X] (ρ x : Fin R → X) (i i' : Fin R) :
    ∑ l, ((if l = i then ρ i' else 0) - if l = i' then ρ i else 0) * x l = x i * ρ i' - x i' * ρ i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

variable [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC}

theorem plane_bound_of_leaf_recursion (hDc : RowsToColumnsTransfer p) (L : LeafModule₂ p CC m h R 1) {β' : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
    {r' : Fin 2 → ℝ} {Γ : Finset CC} {μ : ℝ} (hL : Lin io L.β) (hG : Gen L.β r) (hL' : Lin io β') (hG' : Gen β' r')
    (h0 : r' 0 = r 0) (σ : PS m CC →+* PS 1 CC) (hC : ∀ c, σ (C c) = C c) (hX : σ (X 0) = X 0)
    (hσ : ∀ g K, DLe L.β Set.univ r g K → HLe β' r' (σ g) K) (hE : ∀ f, σ (WeightedEulerOperator L.w f) = WeightedEulerOperator ![1, 0] (σ f))
    (hw : L.w = Fin.cons 1 0) (hT : ∀ i j, L.T i j ∈ CharacterSumFunctions L.β Set.univ r) (hd : ∀ i, L.d i ∈ CharacterSumFunctions L.β Set.univ r)
    (hρ : ∀ i, L.ρ 0 i ∈ CharacterSumFunctions L.β Set.univ r) (hd0 : L.d ≠ 0) (hμ : 1 ≤ μ * r 0) (hA : L.Acts r Γ μ) :
    ∃ Γ' : Finset CC, ∀ (z : Fin R → PS m CC) (zz : ℕ → Fin R → LeafSeriesFractionField 1 CC) (ε : ℕ → Fin R → Fin R → PS 1 CC),
      (∀ i, z i ∈ CharacterSumFunctions L.β Set.univ r) → ∑ i, L.d i * z i = 0 → (∀ i, zz 0 i = ik (σ (z i))) →
      (∀ j i, sK 1 CC * zz (j + 1) i = EulerDerivationFractionField ![1, 0] (zz j i) + ∑ l, ik (σ (L.T i l)) * zz j l - zz j i) →
      (∀ j i i', ε j i i' ∈ HolomorphicFunctions β' r' ∧ zz j i * ik (σ (L.ρ 0 i')) - zz j i' * ik (σ (L.ρ 0 i)) = ik (ε j i i')) →
      ∃ K : ℝ, ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ' μ P B → ∀ i i',
        HLe β' r' (P.sum fun j a => C a * ε j i i') (K * B) := by
  classical
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hβ := (discClassDeformation_radii_of_lin_of_gen hL hG).add
  have hw0 : L.w 0 = 1 := by rw [hw]; rfl
  obtain ⟨Γ', H⟩ := hDc CC io m h R 1 L r Γ μ hL hG hw (fun i j => mem_Hl_of_mem_characterSumFunctions (hT i j)) (fun i => mem_Hl_of_mem_characterSumFunctions (hd i))
    hd0 hμ hA
  refine ⟨Γ', fun z zz ε hz hdz hz0 hzs hε => ?_⟩
  have hY := eulerProductIterate_mem (characterSumSubring₂ hr hβ ⊤) (w := L.w) (A := L.T) (z := z)
    (fun f hf => euler_mem_characterSumFunctions hr hβ (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _) _ hf) hT hz
  have hρ' : ∀ i, L.ρ 0 i ∈ characterSumSubring₂ hr hβ ⊤ := hρ
  have key : ∀ i i' : Fin R, ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ' μ P B →
      HLe β' r' (P.sum fun j a => C a * ε j i i') (K * B) := fun i i' => by
    have hψ : ∀ l, (ik ((if l = i then L.ρ 0 i' else 0) - if l = i' then L.ρ 0 i else 0) : LeafSeriesFractionField m CC) =
        (if l = i then ik (L.ρ 0 i') else 0) - if l = i' then ik (L.ρ 0 i) else 0 := fun l => by
      simp only [map_sub, apply_ite (ik : PS m CC → LeafSeriesFractionField m CC), map_zero]
    obtain ⟨K, hK⟩ := H (fun l => (if l = i then L.ρ 0 i' else 0) - if l = i' then L.ρ 0 i else 0) z
      (eulerShiftPowerIterate L.w L.T z) (fun l => ⟨mem_Hl_of_mem_characterSumFunctions (show _ ∈ characterSumSubring₂ hr hβ ⊤ from sub_mem
        (by split_ifs; exacts [hρ' _, zero_mem _]) (by split_ifs; exacts [hρ' _, zero_mem _])), mem_Hl_of_mem_characterSumFunctions (hz l)⟩)
      ((mem_W1 L _).2 fun k => by
        rw [Subsingleton.elim k 0]
        simp only [hψ]
        rw [sum_ite_sub_ite_mul_eq_minor (fun l => (ik (L.ρ 0 l) : LeafSeriesFractionField m CC)), mul_comm, sub_self]) hdz rfl (eulerShiftPowerIterate_succ _ _ _)
    refine ⟨max K 0, le_max_right _ _, fun P B hB hP => ?_⟩
    have n1 := mul_pow_eq_eulerProductIterate hw0 (fun _ => rfl) (eulerShiftPowerIterate_succ L.w L.T z)
    have n2 := mul_pow_eq_eulerProductIterate (w := ![1, 0]) (A := L.T.map σ) rfl hz0 hzs
    refine polynomial_bound_on_smaller_leaf hL hG hL' hG' h0 σ hC hX hσ
      (y := fun j => eulerProductIterate L.w L.T z j i * L.ρ 0 i' - eulerProductIterate L.w L.T z j i' * L.ρ 0 i) (fun j => ?_)
      (fun j => show _ ∈ characterSumSubring₂ hr hβ ⊤ from sub_mem (mul_mem (hY j i) (hρ' _)) (mul_mem (hY j i') (hρ' _)))
      (fun j => (hε j i i').1) (fun j => ?_) P (mul_nonneg (le_max_right _ _) hB)
      (NLe_mono (hr 0) (hK P B hB hP) (mul_le_mul_of_nonneg_right (le_max_left _ _) hB))
    · simp only [hψ]
      rw [sum_ite_sub_ite_mul_eq_minor (fun l => (ik (L.ρ 0 l) : LeafSeriesFractionField m CC)), map_sub, map_mul, map_mul, ← n1, ← n1]
      ring
    · rw [← (hε j i i').2]
      simp only [map_sub, map_mul, eulerProductIterate_map σ hE, ← n2]
      ring
  choose K hK0 hK using key
  refine ⟨∑ q : Fin R × Fin R, K q.1 q.2, fun P B hB hP i i' => HLe_mono (hK i i' P B hB hP)
    (mul_le_mul_of_nonneg_right ?_ hB)⟩
  exact Finset.single_le_sum (f := fun q : Fin R × Fin R => K q.1 q.2) (fun q _ => hK0 _ _) (Finset.mem_univ (i, i'))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
