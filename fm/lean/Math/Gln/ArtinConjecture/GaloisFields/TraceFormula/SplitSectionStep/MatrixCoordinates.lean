import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.JointMeasurePreserving
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)

theorem Dq_apply_eq_sc_mul (f : FlatSectionIndex n r j → Q.x.K) (t : I6 n r (j - 1)) :
    ScaledCoordinateExchange Q hr hj f t = sc (2 * Q.dv) t * f (bwd hr hj t) := by
  conv_lhs => rw [← forward_backward_sixfoldIndex hr hj t]
  rw [scaledCoordinateExchange_apply, forward_backward_sixfoldIndex]

variable (x : PP r Q.x.K) (w : W6 Q.x.K n r j × ((Fin r → Q.x.K) × (Fin r → Q.x.K)))

abbrev a0 : FlatSectionIndex n r j → Q.x.K := (unflattenSection Q.x.K n r j).symm w

theorem tX (i k : ℕ) : lowerLeftBlockEntry (Tm Q hr hj (x, w)).2.1 i k =
    if r ≤ i ∧ i < j - 1 ∧ k < r then FX n r j (a0 Q w) i k + dX n r j (2 * Q.dv) x (a0 Q w) i k else 0 := by
  rw [sectionChangeOfVariables_apply]
  unfold lowerLeftBlockEntry
  split_ifs with h1
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd, one_mul, Pi.add_apply, inc, FX, lowerLeftBlockEntry]
    rw [dif_pos (by omega), Nat.sub_add_cancel h1.1]
  · rfl

theorem tY1 (i c : ℕ) : deltaCoordEntry (Tm Q hr hj (x, w)).2.2.1 i c + baseCoordEntry (Tm Q hr hj (x, w)).2.2.2.1.1 i c =
    if r ≤ i ∧ i < c ∧ c < n then FlatFirstUpperEntry n r j (a0 Q w) i c + shearIncrementEntry n r j (2 * Q.dv) x (a0 Q w) i c else 0 := by
  rw [sectionChangeOfVariables_apply]
  by_cases hB : r ≤ i ∧ i < c ∧ c < n
  · rw [if_pos hB]
    by_cases hT : j - 1 - r ≤ i - r ∧ n - 2 * r + (j - 1 + r - n) ≤ c - r
    · rw [deltaCoordEntry_eq_zero _ _ _ (by tauto), zero_add]
      unfold baseCoordEntry; rw [dif_pos ⟨hB.1, hB.2.1, hB.2.2, hT⟩]
      show ScaledCoordinateExchange Q hr hj _ _ = _
      rw [Dq_apply_eq_sc_mul]
      by_cases hi : i = j - 1
      · simp only [sc, bwd, one_mul, Pi.add_apply]
        rw [dif_pos (by first | omega | (dsimp only; omega))]
        simp only [inc, FlatFirstUpperEntry, deltaCoordEntry, baseCoordEntry]
        rw [dif_pos (by omega), dif_neg (by omega), add_zero, Nat.sub_add_cancel hB.1,
          Nat.sub_add_cancel (by omega : r ≤ c)]
      · simp only [sc, bwd, one_mul, Pi.add_apply]
        rw [dif_neg (by first | omega | (dsimp only; omega))]
        simp only [inc, FlatFirstUpperEntry, deltaCoordEntry, baseCoordEntry, add_zero, shearIncrementEntry]
        rw [dif_neg (by omega), dif_pos (by omega), zero_add, if_neg (by omega), if_neg (by omega), add_zero]
    · rw [baseCoordEntry_eq_zero _ _ _ (by tauto), add_zero]
      unfold deltaCoordEntry; rw [dif_pos ⟨hB.1, hB.2.1, hB.2.2, hT⟩]
      show ScaledCoordinateExchange Q hr hj _ _ = _
      rw [Dq_apply_eq_sc_mul]
      simp only [sc, bwd, one_mul, Pi.add_apply, inc, FlatFirstUpperEntry, deltaCoordEntry, baseCoordEntry]
      rw [dif_pos (by omega), dif_neg (by omega), add_zero, Nat.sub_add_cancel hB.1,
        Nat.sub_add_cancel (by omega : r ≤ c)]
  · rw [if_neg hB, deltaCoordEntry_eq_zero _ _ _ (by tauto), baseCoordEntry_eq_zero _ _ _ (by tauto), add_zero]

theorem t2_eq (k : ℕ) (hk : k < r) :
    (2 * Q.dv)⁻¹ * (FX n r j (a0 Q w) (j - 1) k + dX n r j (2 * Q.dv) x (a0 Q w) (j - 1) k) =
      t2 n r j (2 * Q.dv) x (a0 Q w) (n - r + k) := by
  have h0 := ArtinGaloisProofs.a5x_xs2.tw_ne Q
  have hd0 : Q.dv ≠ 0 := right_ne_zero_of_mul h0
  unfold dX t2 mm
  rw [if_neg (by omega), if_neg (by omega), show n - r + k - (n - r) = k by omega]
  field_simp
  ring

theorem tK2 (i c : ℕ) : baseCoordEntry (Tm Q hr hj (x, w)).2.2.2.2.1 i c =
    if r ≤ i ∧ i < c ∧ c < n ∧ j - 1 ≤ i ∧ n - r ≤ c then
      (if i = j - 1 then t2 n r j (2 * Q.dv) x (a0 Q w) c else FlatSecondUpperEntry n r j (a0 Q w) i c) else 0 := by
  rw [sectionChangeOfVariables_apply]
  unfold baseCoordEntry
  split_ifs with h1 h2 h3 h3
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [if_pos (by first | omega | (dsimp only; omega)), dif_pos (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc]
    conv_rhs => rw [show c = n - r + (c - r - (n - 2 * r)) by omega]
    rw [← t2_eq Q x w _ (by omega), show j - 1 - r + r = j - 1 by omega]
    simp only [FX, lowerLeftBlockEntry]
    rw [dif_pos (by omega)]
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [if_neg (by first | omega | (dsimp only; omega)), dif_neg (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc, one_mul, add_zero, FlatSecondUpperEntry, baseCoordEntry]
    rw [dif_pos (by omega)]
  all_goals first | rfl | (exfalso; omega)

theorem tZ1 (i c : ℕ) : upperRightBlockEntry (n := n) (Tm Q hr hj (x, w)).2.2.2.1.2 i c = FlatFirstColumnEntry n r j (a0 Q w) i c := by
  rw [sectionChangeOfVariables_apply]
  unfold upperRightBlockEntry FlatFirstColumnEntry
  split_ifs with h1 h2 h2
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [dif_pos (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc, one_mul, add_zero, xp]
    rw [dif_pos h1.1]
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [dif_neg (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc, one_mul, add_zero, upperRightBlockEntry]
    rw [dif_pos (by omega)]
    have e : c - (j - 1) - 1 - 1 = c - j - 1 := by omega
    simp only [e]
  · simp only [xp]; rw [dif_neg (by omega)]
  · unfold upperRightBlockEntry; rw [dif_neg (by omega)]

theorem tZ2 (i c : ℕ) : upperRightBlockEntry (n := n) (Tm Q hr hj (x, w)).2.2.2.2.2 i c = FlatSecondColumnEntry n r j (a0 Q w) i c := by
  rw [sectionChangeOfVariables_apply]
  unfold upperRightBlockEntry FlatSecondColumnEntry
  split_ifs with h1 h2 h2
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [dif_pos (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc, one_mul, add_zero, xp]
    rw [dif_pos h1.1]
  · show ScaledCoordinateExchange Q hr hj _ _ = _
    rw [Dq_apply_eq_sc_mul]
    simp only [sc, bwd]
    rw [dif_neg (by first | omega | (dsimp only; omega))]
    simp only [Pi.add_apply, inc, one_mul, add_zero, upperRightBlockEntry]
    rw [dif_pos (by omega)]
    have e : c - (j - 1) - 1 - 1 = c - j - 1 := by omega
    simp only [e]
  · simp only [xp]; rw [dif_neg (by omega)]
  · unfold upperRightBlockEntry; rw [dif_neg (by omega)]

end ArtinGaloisProofs.TriangularShearMeasure
