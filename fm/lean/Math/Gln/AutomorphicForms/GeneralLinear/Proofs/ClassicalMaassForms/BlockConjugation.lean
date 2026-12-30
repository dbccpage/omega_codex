import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open Matrix RamanujanSelberg GeneralLinearForms.SatakeSystemBackground

namespace GeneralLinearForms.Proofs₂.MaassBlockConjugation

variable {n i : ℕ}

def IsBlockUpperTriangular₆ {A : Type} [CommRing A] (i : ℕ) (P : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ a b : Fin n, b.val < i → i ≤ a.val → P a b = 0

def BlockConjugationMatrix {A : Type} [CommRing A] (i : ℕ) (P Q : Matrix (Fin n) (Fin n) A) : Matrix (Blk n i) (Blk n i) A :=
  of fun s t => P s.1.1 t.1.1 * Q t.1.2 s.1.2

theorem blk_at {A : Type} [CommRing A] (x : Blk n i → A) (t : Blk n i) : blk x t.1.1 t.1.2 = x t := by
  simp [blk, t.2.1, t.2.2]

theorem blk_off {A : Type} [CommRing A] (x : Blk n i → A) (a b : Fin n) (h : ¬ (a.val < i ∧ i ≤ b.val)) :
    blk x a b = 0 := by
  simp only [blk, of_apply, dif_neg h]

theorem sum_blk {A : Type} [CommRing A] (x : Blk n i → A) (f : Fin n → Fin n → A) :
    ∑ c, ∑ d, f c d * blk x c d = ∑ t : Blk n i, f t.1.1 t.1.2 * x t := by
  have h1 : ∑ t : Blk n i, f t.1.1 t.1.2 * x t
      = ∑ t : Blk n i, (fun q : Fin n × Fin n => f q.1 q.2 * blk x q.1 q.2) t.1 :=
    Finset.sum_congr rfl fun t _ => by simp only [blk_at]
  rw [h1]
  refine Eq.trans ?_ (Finset.sum_subtype (p := fun q : Fin n × Fin n => q.1.val < i ∧ i ≤ q.2.val) (Finset.univ.filter fun q : Fin n × Fin n => q.1.val < i ∧ i ≤ q.2.val)
    (by simp) (fun q : Fin n × Fin n => f q.1 q.2 * blk x q.1 q.2))
  rw [Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · rw [blk_off x _ _ h, mul_zero]

theorem conj_blk {A : Type} [CommRing A] (P Q : Matrix (Fin n) (Fin n) A) (hP : IsBlockUpperTriangular₆ i P) (hQ : IsBlockUpperTriangular₆ i Q)
    (x : Blk n i → A) : P * blk x * Q = blk (BlockConjugationMatrix i P Q *ᵥ x) := by
  ext a b
  have h0 : (P * blk x * Q) a b = ∑ c, ∑ d, (P a c * Q d b) * blk x c d := by
    simp only [mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h0, sum_blk]
  by_cases h : a.val < i ∧ i ≤ b.val
  · have := blk_at (BlockConjugationMatrix i P Q *ᵥ x) ⟨(a, b), h⟩
    simp only at this
    rw [this]; rfl
  · rw [blk_off _ _ _ h]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ha : a.val < i
    · have hb : b.val < i := by by_contra hb; exact h ⟨ha, not_lt.mp hb⟩
      rw [hQ _ _ hb t.2.2]; ring
    · rw [hP _ _ t.2.1 (not_lt.mp ha)]; ring

theorem blk_inj {A : Type} [CommRing A] (x y : Blk n i → A) (h : blk x = blk y) : x = y := by
  funext t; rw [← blk_at x t, ← blk_at y t, h]

theorem Lm_inv {A : Type} [CommRing A] [DecidableEq (Blk n i)] (P Q : Matrix (Fin n) (Fin n) A)
    (hP : IsBlockUpperTriangular₆ i P) (hQ : IsBlockUpperTriangular₆ i Q) (h : P * Q = 1) : BlockConjugationMatrix i P Q * BlockConjugationMatrix i Q P = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply blk_inj
  rw [← mulVec_mulVec, ← conj_blk P Q hP hQ, ← conj_blk Q P hQ hP, one_mulVec]
  calc P * (Q * blk x * P) * Q = (P * Q) * blk x * (P * Q) := by simp only [Matrix.mul_assoc]
    _ = blk x := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem Sh_inv (p : GL (Fin n) ℚ) (h : IsBlockUpperTriangular₆ i p.val) : IsBlockUpperTriangular₆ i (p⁻¹).val := by
  have : Invertible p.val := p.invertible
  have hb : BlockTriangular p.val (fun a : Fin n => if a.val < i then 0 else 1 : Fin n → ℕ) := by
    intro a b hab
    by_cases hb : b.val < i <;> by_cases ha : a.val < i <;> simp [ha, hb] at hab
    exact h a b hb (not_lt.mp ha)
  have := blockTriangular_inv_of_blockTriangular hb
  intro a b hb' ha'
  rw [Matrix.coe_units_inv]
  exact this (by simp [hb', not_lt.mpr ha'])

theorem main : GeneralLinearForms.ClassicalMaassForms.ParabolicConjugationOnRadical := by
  intro n i p hp
  have hq : IsBlockUpperTriangular₆ i (p⁻¹).val := Sh_inv p hp
  have h1 : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have h2 : (p⁻¹).val * p.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  let _ : DecidableEq (Blk n i) := fun a b => Classical.propDecidable (a = b)
  refine ⟨⟨BlockConjugationMatrix i p.val (p⁻¹).val, BlockConjugationMatrix i (p⁻¹).val p.val, Lm_inv _ _ hp hq h1, Lm_inv _ _ hq hp h2⟩, ?_⟩
  intro A _ _ x
  apply Units.ext
  have e1 : (GeneralLinearGroup.map (algebraMap ℚ A) p).val = p.val.map (algebraMap ℚ A) := rfl
  have e2 : ((GeneralLinearGroup.map (algebraMap ℚ A) p)⁻¹).val = (p⁻¹).val.map (algebraMap ℚ A) := by
    rw [← map_inv]; rfl
  have s1 : IsBlockUpperTriangular₆ i (p.val.map (algebraMap ℚ A)) := fun a b hb ha => by rw [map_apply, hp a b hb ha, map_zero]
  have s2 : IsBlockUpperTriangular₆ i ((p⁻¹).val.map (algebraMap ℚ A)) := fun a b hb ha => by rw [map_apply, hq a b hb ha, map_zero]
  have e3 : p.val.map (algebraMap ℚ A) * (p⁻¹).val.map (algebraMap ℚ A) = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have e4 : (BlockConjugationMatrix i p.val (p⁻¹).val).map (algebraMap ℚ A)
      = BlockConjugationMatrix i (p.val.map (algebraMap ℚ A)) ((p⁻¹).val.map (algebraMap ℚ A)) := by
    ext s t; simp [BlockConjugationMatrix]
  rw [Units.val_mul, Units.val_mul, e1, e2]
  show _ * (1 + blk x) * _ = 1 + blk _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, e3, conj_blk _ _ s1 s2]
  show _ = 1 + blk ((BlockConjugationMatrix i p.val (p⁻¹).val).map (algebraMap ℚ A) *ᵥ x)
  rw [e4]

end GeneralLinearForms.Proofs₂.MaassBlockConjugation
