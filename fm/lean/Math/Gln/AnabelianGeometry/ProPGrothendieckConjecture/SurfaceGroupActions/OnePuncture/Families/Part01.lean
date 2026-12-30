import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Genericity.Surjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix ProPGrothendieck.SurfaceGroupOuterActions.A
attribute [local instance 100] LieRing.ofAssociativeRing
theorem isCommutatorAddScalar_of_snd_eq_zero {C n : Type} [Field C] [CharZero C] [Fintype n] [DecidableEq n] {g m : ℕ} {Y : Fin g ⊕ Fin g → Matrix n n C} (m1 : 1 ≤ m) (m2 : Even m) (gp : MatrixTupleGeneralPosition m Y) (l₀ : ℕ) (ξ)
    (h : ∀ x u : Fin g ⊕ Fin g → C, mu x u = 0 → ∀ l ≥ l₀, (fq (m * l) (∑ k, x k • du Y ξ k) (∑ k, u k • du Y ξ k)).snd = 0) : isCommutatorAddScalar Y ξ := by
  obtain ⟨o, o', P, a, V, W, oo, e1, e2, e3, h1, h2⟩ := gp
  let c (x : Matrix n n C) : Matrix n n C := (P⁻¹).1 * x * P.1
  have c1 : ∀ x y, x * P.1 = P.1 * y → c x = y := fun x y e => by simp only [c]; rw [mul_assoc, e, Units.inv_mul_cancel_left]
  have c2 : ∀ (Y : Fin g ⊕ Fin g → Matrix n n C) x, matrixLinearCombination (c ∘ Y) x = c (matrixLinearCombination Y x) := fun Y x => by
    simp only [c, Fintype.linearCombination_apply, Function.comp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have c3 : ∀ x : Fin g ⊕ Fin g → C, c2d (matrixLinearCombination (c ∘ Y) x) (matrixLinearCombination (c ∘ ξ) x) = c2d (P⁻¹).1 0 * (∑ k, x k • du Y ξ k) * c2d P.1 0 := fun x => by
    have : ∑ k, x k • du Y ξ k = c2d (matrixLinearCombination Y x) (matrixLinearCombination ξ x) := by
      change ∑ k, x k • c2d (Y k) (ξ k) = _
      ext i j <;> simp [Fintype.linearCombination_apply, Matrix.sum_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
    rw [this, c2, c2, dualPairMatrix_mul, dualPairMatrix_mul]
    simp only [c, mul_zero, zero_mul, add_zero, zero_add]
  obtain ⟨Z, s, e⟩ := c2_s0 (Y := c ∘ Y) (ξ := c ∘ ξ) (l₀ := l₀) m1 m2 (fun i j ij => ⟨(h1 i j ij).1, (h1 i j ij).2.2⟩) (c1 _ _ e1) oo
    (fun i j ij => by simpa only [Function.comp, c1 _ _ e2, c1 _ _ e3] using (h1 i j ij).2.1) (by simpa only [cocycleClause, Function.comp, c1 _ _ e2] using h2) fun x u xu l hl => by
      rw [c3, c3, c2_conj _ _ _ _ _ (by rw [dualPairMatrix_mul, Units.mul_inv, mul_zero, zero_mul, add_zero, dualPairMatrix_one_zero])]
      exact h x u xu l hl.le
  refine ⟨P.1 * Z * (P⁻¹).1, s, fun k => ?_⟩
  have := congrArg (fun x => P.1 * x * (P⁻¹).1) (e k)
  have k2 := (scalar_commute (s k) (fun _ => mul_comm _ _) (P⁻¹).1).eq
  simpa only [c, Function.comp, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k2, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using this
theorem onePunctureFamily_C4 : C4 := by
  intro p _ n _ _ g m g2 m1 m2 n3
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  let a : n → ℂ_[p] := fun i => ((Fintype.equivFin n i : ℕ) : ℂ_[p])
  obtain ⟨A, B, -, k, s, gp, i, t⟩ := c1_gen (K := ℂ_[p]) g2 m1 m2 n3 (fun i => if i.1 = 0 then diagonal a else of fun _ _ => 1) 0
    (fun Z h => c1_sc a (of fun _ _ => 1) Z (fun i j ij e => ij ((Fintype.equivFin n).injective (Fin.ext (Nat.cast_injective e)))) (by simp)
      (by simpa using h ⟨0, by omega⟩) (by simpa using h ⟨1, by omega⟩)) (by simp) _ isOpen_univ trivial
  exact ⟨Sum.elim A B, k, fun Z h => s Z fun i => h (.inl i), ⟨.inl i, t⟩, isCommutatorAddScalar_of_snd_eq_zero m1 m2 gp⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
