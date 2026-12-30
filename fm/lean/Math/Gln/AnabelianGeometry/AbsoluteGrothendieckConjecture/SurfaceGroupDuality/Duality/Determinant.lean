import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

theorem as_prod_a (l : List (TwistedHeisenbergMatrix R)) (h : ∀ B ∈ l, B.a = 0) : l.prod.a = 0 := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    rw [List.prod_cons, TwistedHeisenbergMatrix.mul_def]
    simp [h A (by simp), ih fun B hB => h B (by simp [hB])]

theorem as_prod_z (l : List (TwistedHeisenbergMatrix R)) (h : l.Pairwise fun A B => A.b = 0 ∨ B.a = 0) :
    l.prod.z = (l.map TwistedHeisenbergMatrix.z).sum := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    rw [List.pairwise_cons] at h
    rw [List.prod_cons, TwistedHeisenbergMatrix.mul_def, List.map_cons, List.sum_cons, ← ih h.2]
    by_cases hA : A.b = 0
    · simp [hA]
    · simp [as_prod_a l fun B hB => (h.1 B hB).resolve_left hA]

def as_blk : Gen g n → ℕ := Sum.elim (fun i => i) (Sum.elim (fun i => i) fun c => g + c)

theorem as_comm (s t : Rˣ) (a b a' b' : R) :
    ((⟨s, a, a', 0⟩ : TwistedHeisenbergMatrix R) * ⟨t, b, b', 0⟩ * (⟨s, a, a', 0⟩ : TwistedHeisenbergMatrix R)⁻¹ * (⟨t, b, b', 0⟩ : TwistedHeisenbergMatrix R)⁻¹).z =
      a' * a * (1 - t) + a' * b * (s + (t⁻¹ : Rˣ) - 1) - b' * a * (t * (s⁻¹ : Rˣ)) +
        b' * b * (1 - (s⁻¹ : Rˣ)) := by
  have hs := s.inv_mul
  have ht := t.inv_mul
  simp only [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, _root_.mul_inv_rev, Units.val_mul, inv_inv]
  grind

theorem as_ev_z (u : Gen g n → Rˣ) (a b : Gen g n → R) (k : ℕ) (ha : ∀ j : Gen g n, k < as_blk j → a j = 0)
    (hb : ∀ j : Gen g n, as_blk j < k → b j = 0) :
    (ev u a b).z = ∑ i : Fin g, (b (ga i) * a (ga i) * (1 - u (gb i)) +
      b (ga i) * a (gb i) * (u (ga i) + ((u (gb i))⁻¹ : Rˣ) - 1) -
      b (gb i) * a (ga i) * (u (gb i) * ((u (ga i))⁻¹ : Rˣ)) + b (gb i) * a (gb i) * (1 - ((u (ga i))⁻¹ : Rˣ))) := by
  rw [ev, surfaceRelator₄, ← List.prod_append, as_prod_z]
  · rw [List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, as_comm, Finset.sum_const_zero, add_zero]
  · have cb0 : ∀ i : Fin g, (i : ℕ) < k → b (ga i) = 0 ∧ b (gb i) = 0 := fun i hi => ⟨hb _ hi, hb _ hi⟩
    have ca0 : ∀ i : Fin g, k < (i : ℕ) → a (ga i) = 0 ∧ a (gb i) = 0 := fun i hi => ⟨ha _ hi, ha _ hi⟩
    rw [List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun A hA B hB => ?_⟩
    · rcases lt_or_ge (i : ℕ) k with h | h
      · left
        simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, cb0 i h]
      · right
        simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, ca0 j (h.trans_lt hij)]
    · rcases lt_or_ge (g + (i : ℕ)) k with h | h
      · exact Or.inl (hb (gx i) h)
      · exact Or.inr (ha (gx j) (h.trans_lt (Nat.add_lt_add_left hij g)))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
      rcases lt_or_ge (i : ℕ) k with h | h
      · left
        simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, cb0 i h]
      · exact Or.inr (ha (gx j) (h.trans_lt (i.2.trans_le (Nat.le_add_right g j))))

def as_D (u : Gen g n → Rˣ) : Matrix (Gen g n) (Gen g n) R :=
  Sum.elim (fun i => Pi.single (ga i) (((u (ga i))⁻¹ : Rˣ) - 1 : R) -
      Pi.single (gb i) (u (gb i) * ((u (ga i))⁻¹ : Rˣ) : R))
    (Sum.elim (fun i => Pi.single (ga i) (u (ga i) + ((u (gb i))⁻¹ : Rˣ) - 1 : R) +
      Pi.single (gb i) (u (gb i) - 1 : R)) fun c => Pi.single (gx c) 1)

theorem mul_cupProductMatrix_apply_of_block_le (hA : Alg_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (s t : Gen g n) (h : as_blk s ≤ as_blk t) :
    (as_D u * CupProductMatrix u) s t = if s = t then 1 else 0 := by
  have e := (hA R g n u hu).2.2.2.1 (as_D u s) (Pi.single t 1)
  rw [mulVec_single_one] at e
  have e2 : (as_D u * CupProductMatrix u) s t = cup u (as_D u s) (Pi.single t 1) := e.symm
  rw [e2, cup, as_ev_z u _ _ (as_blk s)]
  · rcases s with i | i | c
    · have hs := (u (ga i)).inv_mul
      have ht := (u (gb i)).inv_mul
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [as_D, hj]) (by simp)]
      rcases t with j | j | c <;> simp only [as_D, UnderlyingCochain, jd, Pi.single_apply, Pi.sub_apply, Sum.elim_inl,
        Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_true, if_false] <;>
        (try split_ifs) <;> simp <;> grind
    · have hs := (u (ga i)).inv_mul
      have ht := (u (gb i)).inv_mul
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [as_D, hj]) (by simp)]
      rcases t with j | j | c <;> simp only [as_D, UnderlyingCochain, jd, Pi.single_apply, Pi.add_apply, Sum.elim_inl,
        Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_true, if_false] <;>
        (try split_ifs) <;> simp <;> grind
    · simp [as_D, Pi.single_apply]
  · intro j hj
    have hne : ∀ r : Gen g n, as_blk r = as_blk s → j ≠ r := fun r hr hjr => by
      rw [hjr, hr] at hj
      exact lt_irrefl _ hj
    rcases s with i | i | c
    · simp [as_D, hne (ga i) rfl, hne (gb i) rfl]
    · simp [as_D, hne (ga i) rfl, hne (gb i) rfl]
    · simp [as_D, hne (gx c) rfl]
  · intro j hj
    have : j ≠ t := fun hjt => by
      rw [hjt] at hj
      exact absurd h (not_le.2 hj)
    simp [UnderlyingCochain, this]

theorem as_det (hA : Alg_Cut) : Det_Cut := by
  intro R _ g n u hu
  have hT : (as_D u * CupProductMatrix u)ᵀ.BlockTriangular as_blk := by
    intro t s h
    rw [transpose_apply, mul_cupProductMatrix_apply_of_block_le hA u hu s t h.le, if_neg]
    rintro rfl
    exact lt_irrefl _ h
  have h1 : (as_D u * CupProductMatrix u).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [← det_one (n := {a : Gen g n // as_blk a = k})]
    congr 1
    ext t s
    rw [toSquareBlock_def, of_apply, transpose_apply, mul_cupProductMatrix_apply_of_block_le hA u hu _ _ (s.2.trans t.2.symm).le, one_apply]
    simp only [Subtype.ext_iff, eq_comm]
  rw [det_mul] at h1
  exact IsUnit.of_mul_eq_one_right _ h1
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
