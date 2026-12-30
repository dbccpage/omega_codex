import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix
later_mathlib

open Function ParabolicBundle Matrix
open scoped Kronecker

noncomputable section

variable {σ R R' : Type} [CommRing R] [CommRing R'] {β : Type} {r : ℕ}

namespace ModP.SpectralMeasure

variable (σ) in
structure PolynomialCoords where
  β : Type
  r : ℕ
  coord : β × Fin (r + 1) ≃ σ

namespace PolynomialCoords

variable (P : PolynomialCoords σ) (i : P.β × Fin P.r) (x : σ) (s : R) (v : σ → R)

def lower : σ := P.coord (i.1, i.2.castSucc)

def upper : σ := P.coord (i.1, i.2.succ)

def order : ℕ := (P.coord.symm x).2

def rev : Equiv.Perm σ := P.coord.permCongr (.prodCongr (.refl _) Fin.revPerm)

@[simp] theorem order_coord (y) : P.order (P.coord y) = y.2 := by simp [order]

@[simp] theorem rev_coord (y) : P.rev (P.coord y) = P.coord (y.1, y.2.rev) := by
  simp [rev, Prod.map]

theorem order_upper : P.order (P.upper i) = P.order (P.lower i) + 1 := by simp [lower, upper]

@[simp] theorem rev_rev : P.rev (P.rev x) = x := by simp [rev, Prod.map]

theorem order_rev_lower : P.order (P.rev (P.lower i)) = P.order (P.rev (P.upper i)) + 1 := by
  simp only [lower, upper, rev_coord, order_coord, Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ,
    Fin.val_castSucc]

@[irreducible] def chart (s : OnePoint R) : (σ → R) ≃ₗ[R] σ → R :=
  let e := .funCongrLeft R R P.coord ≪≫ₗ .curry ..
  e ≪≫ₗ .piCongrRight (fun _ => toLinearEquiv' _ (isUnit_jetMatrix s _).invertible) ≪≫ₗ e.symm

theorem chart_coord (s : OnePoint R) (b l) :
    P.chart s v (P.coord (b, l)) = ∑ m, jetMatrix s _ _ l m * v (P.coord (b, m)) := by
  simp [chart, toLinearEquiv', mulVec, dotProduct]

theorem map_chart (f : R →+* R') (s : OnePoint R) :
    f ∘ P.chart s v = P.chart (s.map f) (f ∘ v) := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, ← jetMatrix_map]

theorem chart_zero : P.chart (.some 0) v = v := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_zero, Matrix.one_apply]

theorem chart_infty : P.chart .infty v = v ∘ P.rev := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_infty_apply]

variable (γ δ : Matrix (Fin 2) (Fin 2) R)

open Classical in
def substMatrix : Matrix σ σ R :=
  reindex P.coord P.coord (1 ⊗ₖ ParabolicBundle.substMatrix γ (P.r + 1) (P.r + 1))

open Classical in
theorem substMatrix_coord (y y') : P.substMatrix γ (P.coord y) (P.coord y') =
    if y.1 = y'.1 then ParabolicBundle.substMatrix γ _ _ y.2 y'.2 else 0 := by
  simp [substMatrix, Matrix.one_apply]

theorem substMatrix_map (f : R →+* R') : (P.substMatrix γ).map f = P.substMatrix (γ.map f) := by
  simp [substMatrix, ← Matrix.ext_iff, Matrix.one_apply,
    ← ParabolicBundle.substMatrix_map, apply_ite f]

theorem substMatrix_diagonal [DecidableEq σ] (a d : R) :
    P.substMatrix !![a, 0; 0, d] = diagonal fun x => a ^ P.order x * d ^ P.order (P.rev x) := by
  simp [substMatrix, ParabolicBundle.substMatrix_diagonal, ← diagonal_one,
    diagonal_kronecker_diagonal, order, rev, comp_def]

variable [Fintype σ]

instance : Fintype P.β := .ofInjective (P.coord <| .mk · 0) fun _ _ => by simp

theorem substMatrix_mul_substMatrix :
    P.substMatrix δ * P.substMatrix γ = P.substMatrix (γ * δ) := by
  simp [substMatrix, ← mul_kronecker_mul, ParabolicBundle.substMatrix_mul_substMatrix]

theorem chart_apply (s : OnePoint R) : P.chart s v = P.substMatrix (frame s).1 *ᵥ v := by
  classical simp [funext_iff, P.coord.surjective.forall, chart_coord, mulVec, dotProduct,
    ← P.coord.sum_comp, Fintype.sum_prod_type, substMatrix_coord, jetMatrix]

theorem le_of_chart_ne_zero [DecidableEq σ] {α : Type*} [Preorder α] {a : σ → α}
    (le : ∀ i, a (P.lower i) ≤ a (P.upper i)) :
    ∀ x y, (P.chart (.some s)).toMatrix' x y ≠ 0 → a x ≤ a y := by
  refine P.coord.surjective.forall₂.2 fun (b, l) (b', m) ne => ?_
  obtain ⟨rfl, entry⟩ : b = b' ∧ jetMatrix (.some s) _ _ l m ≠ 0 := by
    simpa [chart_apply, substMatrix_coord] using! ne
  have higher : l ≤ m := le_of_not_gt fun lower =>
    entry (by simp [jetMatrix_coe_apply, Nat.choose_eq_zero_of_lt lower])
  have monotone : Monotone fun m => a (P.coord (b, m)) :=
    Fin.monotone_iff_le_succ.2 fun m => le (b, m)
  exact monotone higher

end PolynomialCoords

variable (β r) in
abbrev stdPolynomialCoords : PolynomialCoords (β × Fin (r + 1)) := ⟨β, r, .refl _⟩

@[simp] theorem stdPolynomialCoords_lower (i) :
    (stdPolynomialCoords β r).lower i = (i.1, i.2.castSucc) := rfl

@[simp] theorem stdPolynomialCoords_upper (i) :
    (stdPolynomialCoords β r).upper i = (i.1, i.2.succ) := rfl

@[simp] theorem stdPolynomialCoords_order (x) : (stdPolynomialCoords β r).order x = x.2 := rfl

@[simp] theorem stdPolynomialCoords_rev (x) :
    (stdPolynomialCoords β r).rev x = (x.1, x.2.rev) := rfl

abbrev _root_.ParabolicBundle.jet (s : OnePoint R) := (stdPolynomialCoords β r).chart s

theorem _root_.ParabolicBundle.jet_coe_apply (Z : β × Fin (r + 1) → R) (b l) (s : R) :
    jet (.some s) Z (b, l) = ∑ m : Fin (r + 1), (m : ℕ).choose l * s ^ (m - l : ℕ) * Z (b, m) := by
  simpa [jetMatrix_coe_apply, mul_comm (s ^ _)] using
    (stdPolynomialCoords β r).chart_coord Z (.some s) b l

variable (β) in
def linearPolynomialCoords : PolynomialCoords (β ⊕ β) :=
  ⟨β, 1, (Equiv.prodComm ..).trans ((finTwoEquiv.prodCongr (.refl β)).trans (.boolProdEquivSum β))⟩

@[simp] theorem linearPolynomialCoords_order (x) :
    (linearPolynomialCoords β).order x = x.elim (fun _ => 0) fun _ => 1 := by
  cases x <;> rfl

@[simp] theorem linearPolynomialCoords_rev (x) : (linearPolynomialCoords β).rev x = x.swap := by
  cases x <;> rfl

theorem linearPolynomialCoords_chart_some (s : R) (v : β ⊕ β → R) :
    (linearPolynomialCoords β).chart (.some s) v =
      Sum.elim (fun b => v (.inl b) + s * v (.inr b)) (v <| .inr ·) := by
  let P := linearPolynomialCoords β
  have entry (b) (l : Fin 2) : P.chart (.some s) v (P.coord (b, l)) =
      jetMatrix (.some s) 2 2 l 0 * v (.inl b) + jetMatrix (.some s) 2 2 l 1 * v (.inr b) :=
    (P.chart_coord ..).trans (Fin.sum_univ_two _)
  ext (b | b)
  · simpa [jetMatrix_coe_apply] using! entry b 0
  · simpa [jetMatrix_coe_apply] using! entry b 1

end ModP.SpectralMeasure
