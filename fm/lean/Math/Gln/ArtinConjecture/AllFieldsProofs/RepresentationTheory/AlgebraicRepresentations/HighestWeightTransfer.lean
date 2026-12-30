import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.RationalPointsZariskiDensity
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG

def vmap (c : Type) (a b : ℕ) : (c × Fin a × Fin a) ⊕ (c × Fin b × Fin b) → c × ((Fin a × Fin a) ⊕ (Fin b × Fin b)) :=
  Sum.elim (fun v => (v.1, Sum.inl v.2)) (fun v => (v.1, Sum.inr v.2))

def leviDetProductPoly (c : Type) [Fintype c] (a b : ℕ) : MvPolynomial (c × ((Fin a × Fin a) ⊕ (Fin b × Fin b))) ℂ :=
  ∏ τ : c, (Matrix.of fun i j => MvPolynomial.X (τ, Sum.inl (i, j)) : Matrix (Fin a) (Fin a) _).det *
    (Matrix.of fun i j => MvPolynomial.X (τ, Sum.inr (i, j)) : Matrix (Fin b) (Fin b) _).det

def pt {c : Type} {a b : ℕ} (A : c → Matrix (Fin a) (Fin a) ℂ) (B : c → Matrix (Fin b) (Fin b) ℂ) :
    c × ((Fin a × Fin a) ⊕ (Fin b × Fin b)) → ℂ :=
  fun u => Sum.elim (fun w => A u.1 w.1 w.2) (fun w => B u.1 w.1 w.2) u.2

theorem eval_leviDetProductPoly {c : Type} [Fintype c] {a b : ℕ} (A : c → Matrix (Fin a) (Fin a) ℂ)
    (B : c → Matrix (Fin b) (Fin b) ℂ) :
    MvPolynomial.eval (pt A B) (leviDetProductPoly c a b) = ∏ τ, (A τ).det * (B τ).det := by
  simp only [leviDetProductPoly, map_prod, map_mul, RingHom.map_det]
  refine Finset.prod_congr rfl fun τ _ => ?_
  congr 2 <;> (ext i j; simp [pt])

theorem eval_rename_varMap {c : Type} {a b : ℕ} (A : c → Matrix (Fin a) (Fin a) ℂ) (B : c → Matrix (Fin b) (Fin b) ℂ)
    (P : MvPolynomial ((c × Fin a × Fin a) ⊕ (c × Fin b × Fin b)) ℂ) :
    MvPolynomial.eval (pt A B) (MvPolynomial.rename (vmap c a b) P) =
      MvPolynomial.eval (Sum.elim (fun v => A v.1 v.2.1 v.2.2) (fun v => B v.1 v.2.1 v.2.2)) P := by
  rw [MvPolynomial.eval_rename]
  congr 2
  funext v
  rcases v with v | v <;> rfl

theorem main (hD : NumberFieldZariskiDensity) : RationalPointsDensity := by
  intro E _ a b m m' _ _ _ _ ρ₁ ρ₂ ⟨e₁, P₁, h₁⟩ ⟨e₂, P₂, h₂⟩ f X hrat z v hv
  funext q
  let D := leviDetProductPoly (E →+* ℂ) a b
  let r := MvPolynomial.rename (R := ℂ) (vmap (E →+* ℂ) a b)
  let Q := (∑ p, ∑ p', MvPolynomial.C (f q p * v p') * r (P₁ p p')) * D ^ e₂ -
    (∑ p, MvPolynomial.C ((f *ᵥ v) p) * r (P₂ q p)) * D ^ e₁
  have hQ : ∀ w, MvPolynomial.eval (pt (fun τ => (w.1 τ).val) (fun τ => (w.2 τ).val)) Q =
      ((f *ᵥ (ρ₁ w *ᵥ v)) q - (ρ₂ w *ᵥ (f *ᵥ v)) q) *
        (∏ τ, (w.1 τ).val.det * (w.2 τ).val.det) ^ (e₁ + e₂) := by
    intro w
    simp only [Q, r, D, map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval_C, eval_rename_varMap, eval_leviDetProductPoly, ← h₁, ← h₂]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, sub_mul, pow_add]
    congr 1 <;> (repeat (refine Finset.sum_congr rfl fun _ _ => ?_)) <;> ring
  have hzero : D * Q = 0 := by
    refine hD E ((Fin a × Fin a) ⊕ (Fin b × Fin b)) (D * Q) fun x => ?_
    let A : Matrix (Fin a) (Fin a) E := Matrix.of fun i j => x (Sum.inl (i, j))
    let B : Matrix (Fin b) (Fin b) E := Matrix.of fun i j => x (Sum.inr (i, j))
    have hx : (fun u : (E →+* ℂ) × ((Fin a × Fin a) ⊕ (Fin b × Fin b)) => u.1 (x u.2)) =
        pt (fun τ : E →+* ℂ => A.map τ) (fun τ : E →+* ℂ => B.map τ) := by
      funext u; rcases u with ⟨τ, i | i⟩ <;> rfl
    rw [map_mul, hx, eval_leviDetProductPoly]
    by_cases h : A.det * B.det = 0
    · obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, h,
          map_zero]), zero_mul]
    · let g : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b :=
        (Matrix.GeneralLinearGroup.mkOfDetNeZero A (left_ne_zero_of_mul h),
          Matrix.GeneralLinearGroup.mkOfDetNeZero B (right_ne_zero_of_mul h))
      have := hQ (tP g)
      rw [hrat g v hv, sub_self, zero_mul] at this
      exact mul_eq_zero_of_right _ this
  have h0 := congrArg (MvPolynomial.eval (pt (fun τ => (z.1 τ).val) (fun τ => (z.2 τ).val))) hzero
  have hne : (∏ τ, (z.1 τ).val.det * (z.2 τ).val.det) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ => mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _)
      (Matrix.GeneralLinearGroup.det_ne_zero _)
  rw [map_mul, map_zero, eval_leviDetProductPoly, hQ z] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hne
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (pow_ne_zero _ hne)

end ArtinAllFieldsLemmas.RationalPointsZariskiDensity

theorem ArtinAllFieldsProofs.P3_11.rationalToComplexTransfer_holds : ArtinAllFieldsProofs.P3_11.RationalToComplexTransfer := by
  unfold ArtinAllFieldsProofs.P3_11.RationalToComplexTransfer
  exact ArtinAllFieldsLemmas.RationalPointsZariskiDensity.main
