import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.SemilinearForms

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
open Matrix

section
variable {S : Type} [CommRing S] [IsDomain S] {J : Type} [AddCommGroup J] [Module S J] {ι : S ≃+* S}

theorem bL_apply_eq (b : J → J → S) (hb : ∀ (a : S) (z z' w : J), b (a • z + z') w = a * b z w + b z' w)
    (z : J) : pairingToForms b hb z = b z := rfl

def evalAtFamily {n : ℕ} (y : Fin n → J) : (J → S) →ₗ[S] (Fin n → S) where
  toFun l j := l (y j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAtFamily_apply {n : ℕ} (y : Fin n → J) (l : J → S) (j : Fin n) : evalAtFamily y l j = l (y j) := rfl

theorem evalAtFamily_inj {n : ℕ} (y : Fin n → J)
    (hy : ∀ z : J, ∃ a : S, a ≠ 0 ∧ a • z ∈ Submodule.span S (Set.range y))
    {l l' : J → S} (hl : l ∈ semilinearFormsSubmodule ι) (hl' : l' ∈ semilinearFormsSubmodule ι) (h : evalAtFamily y l = evalAtFamily y l') : l = l' := by
  have hd : l - l' ∈ semilinearFormsSubmodule ι := Submodule.sub_mem _ hl hl'
  have h0 : ∀ j, (l - l') (y j) = 0 := fun j => by
    have := congrFun h j
    rw [evalAtFamily_apply, evalAtFamily_apply] at this
    rw [Pi.sub_apply, this, sub_self]
  funext w
  obtain ⟨a, ha, hw⟩ := hy w
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hw
  have e1 := semilinearForm_map_sum_smul hd t y
  rw [ht, semilinearForm_map_smul hd] at e1
  simp only [h0, mul_zero, Finset.sum_const_zero] at e1
  have hι : ι a ≠ 0 := fun h => ha (ι.injective (by rw [h, map_zero]))
  have := (mul_eq_zero.mp e1).resolve_left hι
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this

theorem exists_gramDet_mul_semilinearForm_eq {n : ℕ} (b : J → J → S)
    (hb1 : ∀ (a : S) (z z' w : J), b (a • z + z') w = a * b z w + b z' w)
    (hb2 : ∀ z, b z ∈ semilinearFormsSubmodule ι) (y : Fin n → J)
    (hy : ∀ z : J, ∃ a : S, a ≠ 0 ∧ a • z ∈ Submodule.span S (Set.range y))
    {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) :
    ∃ z : J, ∀ w, (Matrix.of fun i j : Fin n => b (y i) (y j)).det * l w = b z w := by
  let Γ : Matrix (Fin n) (Fin n) S := Matrix.of fun i j : Fin n => b (y i) (y j)
  let lam : Fin n → S := fun j => l (y j)
  let x : Fin n → S := lam ᵥ* Γ.adjugate
  refine ⟨∑ i, x i • y i, ?_⟩
  have key : x ᵥ* Γ = Γ.det • lam := by
    simp only [x]
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hsum : ∀ w, b (∑ i, x i • y i) w = ∑ i, x i * b (y i) w := by
    intro w
    have e := congrFun (map_sum (pairingToForms b hb1) (fun i => x i • y i) Finset.univ) w
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bL_apply_eq] at e
    exact e
  have hz : ∀ j, b (∑ i, x i • y i) (y j) = Γ.det * l (y j) := by
    intro j
    have k2 := congrFun key j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Γ, Matrix.of_apply] at k2
    rw [hsum]; exact k2
  intro w
  obtain ⟨a, ha, hw⟩ := hy w
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hw
  have e1 := semilinearForm_map_sum_smul (hb2 (∑ i, x i • y i)) t y
  have e2 := semilinearForm_map_sum_smul hl t y
  rw [ht, semilinearForm_map_smul (hb2 _)] at e1
  rw [ht, semilinearForm_map_smul hl] at e2
  simp only [hz] at e1
  have hι : ι a ≠ 0 := fun h => ha (ι.injective (by rw [h, map_zero]))
  apply mul_left_cancel₀ hι
  show ι a * (Γ.det * l w) = ι a * b (∑ i, x i • y i) w
  rw [e1, show ι a * (Γ.det * l w) = Γ.det * (ι a * l w) by ring, e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
