import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

abbrev PlaneField := FractionRing (Plane p)

variable {p}

def away (f : Plane p) : Subalgebra (Plane p) (PlaneField p) where
  carrier := {z | ∃ (k : ℕ) (a : Plane p), algebraMap _ _ (f ^ k) * z = algebraMap _ _ a}
  mul_mem' := by
    rintro z z' ⟨k, a, h⟩ ⟨k', a', h'⟩
    exact ⟨k + k', a * a', by rw [pow_add, map_mul, map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro z z' ⟨k, a, h⟩ ⟨k', a', h'⟩
    exact ⟨k + k', a * f ^ k' + a' * f ^ k, by simp only [pow_add, map_mul, map_add, ← h, ← h']; ring⟩
  algebraMap_mem' a := ⟨0, a, by simp⟩

theorem away_mono {f f' : Plane p} (h : f ∣ f') : away f ≤ away f' := by
  obtain ⟨c, rfl⟩ := h
  rintro z ⟨k, a, h⟩
  exact ⟨k, a * c ^ k, by rw [mul_pow, map_mul, map_mul, ← h]; ring⟩

theorem inv_mem_away (f : Plane p) : (algebraMap _ (PlaneField p) f)⁻¹ ∈ away f := by
  rcases eq_or_ne f 0 with rfl | h
  · simp
  · exact ⟨1, 1, by simp [h]⟩

def extend (α : Plane p ≃+* Plane p) : PlaneField p →+* PlaneField p :=
  (IsFractionRing.ringEquivOfRingEquiv (K := PlaneField p) (L := PlaneField p) α).toRingHom

@[simp]
theorem extend_algebraMap (α : Plane p ≃+* Plane p) (a : Plane p) :
    extend α (algebraMap _ _ a) = algebraMap _ _ (α a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap α a

theorem extend_mem_away (α : Plane p ≃+* Plane p) {f : Plane p} {z : PlaneField p} (h : z ∈ away f) :
    extend α z ∈ away (α f) := by
  obtain ⟨k, a, h⟩ := h
  exact ⟨k, α a, by simpa using congrArg (extend α) h⟩

variable (p) in
def negation : Plane p ≃+* Plane p :=
  .ofRingHom (rescale (-1)) (rescale (-1)) (by rw [← rescale_mul]; simp [rescale_one])
    (by rw [← rescale_mul]; simp [rescale_one])

theorem negation_apply (a : Plane p) : negation p a = rescale (-1) a := rfl

@[simp]
theorem negation_X (k : Fin 2) : negation p (X k) = -X k := by
  ext d
  rw [negation_apply, coeff_rescale, map_neg, coeff_X]
  split_ifs with h <;> simp [h]

@[simp]
theorem extend_negation_extend_negation (z : PlaneField p) :
    extend (negation p) (extend (negation p) z) = z := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Plane p) z
  have h (a : Plane p) : negation p (negation p a) = a := (negation p).symm_apply_apply a
  simp [h]

variable (p) in
def polar : Submodule ℤ_[p] (PlaneField p) :=
  .span _ {z | ∃ i j : ℕ, Even (i + j) ∧ z = (algebraMap (Plane p) _ (X 0 ^ (i + 1) * X 1 ^ (j + 1)))⁻¹}

structure IsGauge (f : Plane p) (u : Matrix (Index n) (Index n) (Plane p))
    (g : Matrix (Index n) (Index n) (Ambient p n)) : Prop where
  mem : ∀ i j d, coeff d (g i j) ∈ away f
  const : g.map constantCoeff = u.map (algebraMap _ _)

structure IsSymmetric (Θ : Matrix (Index n) (Index n) (Ambient p n)) : Prop where
  isGauge : IsGauge (X 0 * X 1) 1 Θ
  transverse : ∀ A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p], ∃ (s : Index n → Transverse p n)
    (u : Matrix (Index n) (Index n) (Plane p)) (g : Fin 2 → Matrix (Index n) (Index n) (Ambient p n)),
      HasLinearPart s A ∧ u.map constantCoeff = A ∧ (∀ k, IsGauge (X k) u (g k)) ∧
        Θ * g 0 = g 1 * Θ.map (subst fun j => (map (algebraMap ℤ_[p] (PlaneField p)) (s j) : Ambient p n))
  plane : ∀ B : Matrix (Fin 2) (Fin 2) ℤ_[p], B.det = 1 → ∃ (α : Plane p ≃ₐ[ℤ_[p]] Plane p)
    (u : Matrix (Index n) (Index n) (Plane p)) (g : Fin 2 → Matrix (Index n) (Index n) (Ambient p n)),
      HasLinearPart (fun j => α (X j)) B ∧ (∀ j, (∀ i ≠ j, B i j = 0) → Associated (X j) (α (X j))) ∧
        u.map constantCoeff = 1 ∧ (∀ k, IsGauge (X k * α (X k)) u (g k)) ∧
        Θ * g 0 = g 1 * Θ.map (map (extend α.toRingEquiv))

def IsPolar (Θ : Matrix (Index n) (Index n) (Ambient p n)) : Prop :=
  ∀ i j d, d ≠ 0 → coeff d (Θ i j) ∈ polar p

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
