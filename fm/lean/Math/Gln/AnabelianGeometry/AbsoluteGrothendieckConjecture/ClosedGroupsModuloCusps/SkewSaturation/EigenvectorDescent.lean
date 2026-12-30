import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.DirectSumDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Matrix
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin 2 → Finset (Fin h → ℤ_[p])}

theorem sa_diag_strong {k k' q : ℕ} (A : Matrix (Fin k) (Fin k) (PS 1 CC)) (L : Matrix (Fin k') (Fin k) (PS 1 CC))
    (v : Fin k → PS 1 CC) (w : Fin q → Fin k → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC)
    (hL : LeafAlmostInvariantDescent.Lin io β) (hG : Gen β r) (hD : Dom p β r) (hA : ∀ i j, A i j ∈ CharacterSumFunctions β Set.univ r)
    (hLO : ∀ i j, L i j ∈ CharacterSumFunctions β Set.univ r) (hv : ∀ i, v i ∈ CharacterSumFunctions β Set.univ r)
    (hw : ∀ j, a j ∈ HolomorphicFunctions β r ∧ (∀ i, w j i ∈ HolomorphicFunctions β r) ∧ L *ᵥ w j = 0 ∧
      ∀ i, WeightedEulerOperator ![1, 0] (w j i) + (A *ᵥ w j) i = C (x j) * X 0 * w j i) (e : v = ∑ j, a j • w j) :
    ∃ (q' : ℕ) (w' : Fin q' → Fin k → PS 1 CC) (x' : Fin q' → CC) (a' : Fin q' → PS 1 CC),
      (∀ j, a' j ∈ CharacterSumFunctions β Set.univ r ∧ (∀ i, w' j i ∈ CharacterSumFunctions β Set.univ r) ∧ L *ᵥ w' j = 0 ∧
        ∀ i, WeightedEulerOperator ![1, 0] (w' j i) + (A *ᵥ w' j) i = C (x' j) * X 0 * w' j i) ∧
      v = ∑ j, a' j • w' j ∧ ∀ j, ∃ j0, x' j = x j0 := by
  classical
  obtain ⟨Ξ, S⟩ := Set_exists hL.1 (fun i => (hL.2 i).2) (fun i => (hG i).1)
  choose W hW hWe using fun j i => exists_eq_sum_e_mul_of_mem_Hl S ((hw j).2.1 i)
  choose F hF hFe using fun j b => exists_eq_sum_e_mul_of_mem_Hl S (f := a j * sa_e β b)
    ((thickLeafHolomorphicSubring β r (Set_nn S) (Set_add S)).mul_mem (hw j).1 (e_mem_Hl b))
  have hmv : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin k) (PS 1 CC)) j i, (M *ᵥ w j) i =
      ∑ b ∈ Ξ 1, sa_e β b * (M *ᵥ fun l => W j l b) i := fun M j i => by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hWe j l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hmO : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin k) (PS 1 CC)), (∀ i l, M i l ∈ CharacterSumFunctions β Set.univ r) → ∀ j i b,
      (M *ᵥ fun l => W j l b) i ∈ sa_O S := fun M hM j i b =>
    (sa_O S).sum_mem (t := Finset.univ) fun l _ => (sa_O S).mul_mem (hM i l) (hW j l b)
  have h1 : ∀ j, ∀ b ∈ Ξ 1, (L *ᵥ fun l => W j l b) = 0 := fun j b hb => funext fun i =>
    eq_zero_of_sum_e_mul_eq_zero S hG hD (fun b => (L *ᵥ fun l => W j l b) i) (hmO L hLO j i)
      (by rw [← hmv, (hw j).2.2.1]; rfl) b hb
  have h2 : ∀ j, ∀ b ∈ Ξ 1, ∀ i, WeightedEulerOperator ![1, 0] (W j i b) + (A *ᵥ fun l => W j l b) i = C (x j) * X 0 * W j i b :=
    fun j b hb i => sub_eq_zero.1 (eq_zero_of_sum_e_mul_eq_zero S hG hD
      (fun b => WeightedEulerOperator ![1, 0] (W j i b) + (A *ᵥ fun l => W j l b) i - C (x j) * X 0 * W j i b)
      (fun b => (sa_O S).sub_mem ((sa_O S).add_mem
        (euler_mem_characterSumFunctions (Set_nn S) (Set_add S) (Set.mem_univ _) (fun _ _ _ _ => trivial) _ (hW j i b))
        (hmO A hA j i b)) ((sa_O S).mul_mem ((sa_O S).mul_mem (sa_C S _) (sa_X S 0)) (hW j i b))) (by
        have h3 := (hw j).2.2.2 i
        rw [hmv, hWe j i, seriesEuler_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib] at h3
        rw [← h3]
        exact Finset.sum_congr rfl fun b _ => by rw [euler_e_mul S]; ring) b hb)
  have h3 : ∀ i, v i = ∑ j, ∑ b ∈ Ξ 1, F j b 0 * W j i b := fun i =>
    eq_component_zero_of_eq_sum_e_mul S hG hD (fun c => ∑ j, ∑ b ∈ Ξ 1, F j b c * W j i b)
      (fun c => (sa_O S).sum_mem fun j _ => (sa_O S).sum_mem fun b _ => (sa_O S).mul_mem (hF j b c) (hW j i b))
      (hv i) (by
        rw [e, Finset.sum_apply]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := Ξ 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Pi.smul_apply, smul_eq_mul, hWe j i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, hFe j b, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring)
  let E := (Fintype.equivFin (Fin q × Ξ 1)).symm
  refine ⟨_, fun n l => W (E n).1 l (E n).2, fun n => x (E n).1, fun n => F (E n).1 (E n).2 0,
    fun n => ⟨hF _ _ _, fun i => hW _ _ _, h1 _ _ (E n).2.2, h2 _ _ (E n).2.2⟩, funext fun i => ?_,
    fun n => ⟨_, rfl⟩⟩
  rw [Finset.sum_apply, h3]
  refine Eq.trans ?_ (E.sum_comp fun z : Fin q × Ξ 1 => F z.1 z.2 0 * W z.1 i z.2).symm
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_coe_sort (Ξ 1) fun b => F j b 0 * W j i b).symm

theorem sa_Diag (p : ℕ) [Fact p.Prime] : PlaneSplitting.Diag_Cut p := by
  intro CC _ _ _ _ _ io h k k' q β r A L v w x a hL hG hD hA hLO hv hw e
  obtain ⟨q', w', x', a', h1, h2, -⟩ := sa_diag_strong A L v w x a hL hG hD hA hLO hv hw e
  exact ⟨q', w', x', a', h1, h2⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
