import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SmallPolynomials.VariableIdentification
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.DiscRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.DecompositionComparisonKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m m' h R : ℕ}

def eulerProductIterate (w : Fin (m + 1) → ℤ) (A : Matrix (Fin R) (Fin R) (PS m CC)) (z : Fin R → PS m CC) : ℕ → Fin R → PS m CC
  | 0 => z
  | j + 1 => fun i => WeightedEulerOperator w (eulerProductIterate w A z j i) + ∑ l, A i l * eulerProductIterate w A z j l - ((j + 1 : ℕ) : PS m CC) * eulerProductIterate w A z j i

def eulerShiftPowerIterate (w : Fin (m + 1) → ℤ) (A : Matrix (Fin R) (Fin R) (PS m CC)) (z : Fin R → PS m CC) : ℕ → Fin R → LeafSeriesFractionField m CC
  | 0 => fun i => ik (z i)
  | j + 1 => fun i => (sK m CC)⁻¹ * (EulerDerivationFractionField w (eulerShiftPowerIterate w A z j i) + ∑ l, ik (A i l) * eulerShiftPowerIterate w A z j l - eulerShiftPowerIterate w A z j i)

theorem eulerShiftPowerIterate_succ (w : Fin (m + 1) → ℤ) (A : Matrix (Fin R) (Fin R) (PS m CC)) (z : Fin R → PS m CC) (j : ℕ)
    (i : Fin R) : sK m CC * eulerShiftPowerIterate w A z (j + 1) i =
      EulerDerivationFractionField w (eulerShiftPowerIterate w A z j i) + ∑ l, ik (A i l) * eulerShiftPowerIterate w A z j l - eulerShiftPowerIterate w A z j i := by
  rw [eulerShiftPowerIterate, mul_inv_cancel_left₀ sK_ne]

theorem mul_pow_eq_eulerProductIterate {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) {A : Matrix (Fin R) (Fin R) (PS m CC)} {z : Fin R → PS m CC}
    {zz : ℕ → Fin R → LeafSeriesFractionField m CC} (h0 : ∀ i, zz 0 i = ik (z i))
    (hs : ∀ j i, sK m CC * zz (j + 1) i = EulerDerivationFractionField w (zz j i) + ∑ l, ik (A i l) * zz j l - zz j i) (j : ℕ) :
    ∀ i, zz j i * sK m CC ^ j = ik (eulerProductIterate w A z j i) := by
  induction j with
  | zero => intro i; simp [h0, eulerProductIterate]
  | succ j ih =>
    intro i
    rw [eulerProductIterate]
    simp only [map_sub, map_add, map_sum, map_mul, map_natCast, ← ih, ← fractionEuler_toFraction, fractionEuler_mul, fractionEuler_sK_pow w hw]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [pow_succ', ← mul_assoc, mul_comm (zz (j + 1) i), hs]
    push_cast
    ring

theorem eulerProductIterate_map (σ : PS m CC →+* PS m' CC) {w : Fin (m + 1) → ℤ} {w' : Fin (m' + 1) → ℤ}
    (hE : ∀ f, σ (WeightedEulerOperator w f) = WeightedEulerOperator w' (σ f)) (A : Matrix (Fin R) (Fin R) (PS m CC)) (z : Fin R → PS m CC) (j : ℕ) :
    ∀ i, σ (eulerProductIterate w A z j i) = eulerProductIterate w' (A.map σ) (fun i => σ (z i)) j i := by
  induction j with
  | zero => intro i; rfl
  | succ j ih => intro i; simp only [eulerProductIterate, map_sub, map_add, map_sum, map_mul, map_natCast, hE, ih, Matrix.map_apply]

theorem eulerProductIterate_mem (O : Subring (PS m CC)) {w : Fin (m + 1) → ℤ} (hE : ∀ f ∈ O, WeightedEulerOperator w f ∈ O)
    {A : Matrix (Fin R) (Fin R) (PS m CC)} (hA : ∀ i l, A i l ∈ O) {z : Fin R → PS m CC} (hz : ∀ i, z i ∈ O) (j : ℕ) :
    ∀ i, eulerProductIterate w A z j i ∈ O := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    exact fun i => sub_mem (add_mem (hE _ (ih i)) (sum_mem fun l _ => mul_mem (hA i l) (ih l)))
      (mul_mem (natCast_mem O _) (ih i))

def combinationNumerator (P : Polynomial CC) (y : ℕ → PS m CC) : PS m CC :=
  ∑ j ∈ P.support, C (P.coeff j) * (X 0 ^ (P.natDegree - j) * y j)

theorem combinationNumerator_eq (P : Polynomial CC) {x : ℕ → LeafSeriesFractionField m CC} {y : ℕ → PS m CC} (hy : ∀ j, x j * sK m CC ^ j = ik (y j)) :
    (P.sum fun j a => ik (C a) * x j) * sK m CC ^ P.natDegree = ik (combinationNumerator P y) := by
  rw [combinationNumerator, Polynomial.sum_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, map_mul, map_pow, ← hy, ← fractionCoord_eq_X_zero]
  nth_rw 1 [← Nat.sub_add_cancel (Polynomial.le_natDegree_of_mem_supp j hj)]
  ring

variable [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC}

theorem discClassDeformation_radii_of_lin_of_gen {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} (hL : Lin io β) (hG : Gen β r) :
    DiscClassDeformation.Rg β r :=
  ⟨nu_norm_p hL.1, beta_add_of_lin io fun i => (hL.2 i).2,
    let ⟨B, _, hB⟩ := exists_norm_linearForm_le (β := β) hL.1 fun i => (hL.2 i).2; ⟨B, hB⟩, hG⟩

theorem polynomial_bound_on_smaller_leaf {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {β' : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC}
    {r : Fin (m + 1) → ℝ} {r' : Fin (m' + 1) → ℝ} (hL : Lin io β) (hG : Gen β r) (hL' : Lin io β') (hG' : Gen β' r')
    (h0 : r' 0 = r 0) (σ : PS m CC →+* PS m' CC) (hC : ∀ c, σ (C c) = C c) (hX : σ (X 0) = X 0)
    (hσ : ∀ g K, DLe β Set.univ r g K → HLe β' r' (σ g) K) {x : ℕ → LeafSeriesFractionField m CC} {y : ℕ → PS m CC}
    (hy : ∀ j, x j * sK m CC ^ j = ik (y j)) (hD : ∀ j, y j ∈ CharacterSumFunctions β Set.univ r) {ε : ℕ → PS m' CC}
    (hε : ∀ j, ε j ∈ HolomorphicFunctions β' r') (he : ∀ j, ik (ε j) * sK m' CC ^ j = ik (σ (y j))) (P : Polynomial CC) {K : ℝ}
    (hK : 0 ≤ K) (hN : NLe β r (P.sum fun j a => ik (C a) * x j) K) :
    HLe β' r' (P.sum fun j a => C a * ε j) K := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hr' : ∀ i, 0 ≤ r' i := fun i => (hG' i).1.le
  have hβ := (discClassDeformation_radii_of_lin_of_gen hL hG).add
  have hβ' := (discClassDeformation_radii_of_lin_of_gen hL' hG').add
  have hg : combinationNumerator P y ∈ characterSumSubring₂ hr hβ ⊤ := sum_mem fun j _ =>
    mul_mem (C_mem_characterSumFunctions₂ (additiveForm_apply_zero hβ) (Set.mem_univ _) _) (mul_mem (pow_mem
      (show X 0 ∈ characterSumSubring₂ hr hβ ⊤ from ⟨_, DLe_of_Le_of_zero_mem (additiveForm_apply_zero hβ) (Set.mem_univ _) (gaussLe_X hr 0)⟩) _) (hD j))
  have h1 := (DiscClassDeformation.discClass_component_norms p CC m h β r (discClassDeformation_radii_of_lin_of_gen hL hG)).1 _ K _ _ hK hN (combinationNumerator_eq P hy) (mem_Hl_of_mem_characterSumFunctions hg)
  have h2 := hσ _ _ (DLe_of_HLe_sublattice hL.1 (fun i => (hL.2 i).2) hG (fun i x => ⟨x, rfl⟩) hg
    (mul_nonneg hK (pow_nonneg (hr 0) _)) h1)
  have h3 : σ (combinationNumerator P y) = combinationNumerator P fun j => σ (y j) := by simp only [combinationNumerator, map_sum, map_mul, map_pow, hC, hX]
  have h4 : (P.sum fun j a => ik (C a) * ik (ε j) : LeafSeriesFractionField m' CC) = ik (P.sum fun j a => C a * ε j) := by
    simp only [Polynomial.sum_def, map_sum, map_mul]
  have h5 := combinationNumerator_eq P he
  rw [h4, ← h3] at h5
  have h6 : (P.sum fun j a => C a * ε j) ∈ holomorphicSubringOfExpAdd β' r' hr' expSeries_mul_expSeries hβ' := sum_mem fun j _ =>
    mul_mem (show C _ ∈ HolomorphicFunctions β' r' from ⟨_, HLe_C (additiveForm_apply_zero hβ') _⟩) (hε j)
  simpa using (DiscClassDeformation.discClass_component_norms p CC m' h β' r' (discClassDeformation_radii_of_lin_of_gen hL' hG')).1 _ K 0 _ hK ⟨_, _, h5, h0 ▸ h2⟩ (by simp) h6

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
