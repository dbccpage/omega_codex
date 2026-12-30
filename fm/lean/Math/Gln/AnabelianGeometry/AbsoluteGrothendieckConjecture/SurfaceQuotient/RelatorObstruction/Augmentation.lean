import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {Φ M : Type} [Group Φ] [AddCommGroup M] [DistribMulAction Φ M]

theorem d2_one {c : Φ → M} (h : ∀ y z : Φ, c (y * z) = c y + y • c z) : c 1 = 0 := by
  have := h 1 1
  rw [mul_one, one_smul] at this
  exact left_eq_add.1 this

theorem d2_inv {c : Φ → M} (h : ∀ y z : Φ, c (y * z) = c y + y • c z) (y : Φ) : y • c y⁻¹ = -c y := by
  have := h y y⁻¹
  rw [mul_inv_cancel, d2_one h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

def crossedHomZeros {c : Φ → M} (h : ∀ y z : Φ, c (y * z) = c y + y • c z) : Subgroup Φ where
  carrier := {y | c y = 0}
  one_mem' := d2_one h
  mul_mem' := fun {y z} hy hz => by
    show c (y * z) = 0
    rw [h, hy, hz, smul_zero, add_zero]
  inv_mem' := fun {y} hy => by
    have := d2_inv h y
    rw [show c y = 0 from hy, neg_zero] at this
    exact (smul_eq_zero_iff_eq y).1 this

def d2_fix {N : Type} [AddCommGroup N] (Φ : Type) [Group Φ] [DistribMulAction Φ M] (π : M →+ N) : Subgroup Φ where
  carrier := {y | ∀ m : M, π (y • m) = π m}
  one_mem' := fun m => by rw [one_smul]
  mul_mem' := fun {y z} hy hz m => by rw [mul_smul, hy, hz]
  inv_mem' := fun {y} hy m => by rw [← hy (y⁻¹ • m), smul_inv_smul]

theorem d2_comm {c : Φ → M} (h : ∀ y z : Φ, c (y * z) = c y + y • c z) (a b : Φ) :
    c (a * b * a⁻¹ * b⁻¹) = c a - (a * b * a⁻¹) • c a + (a • c b - (a * b * a⁻¹ * b⁻¹) • c b) := by
  have e1 : (a * b) • c a⁻¹ = -((a * b * a⁻¹) • c a) := by
    rw [← smul_neg, ← d2_inv h a, ← mul_smul, inv_mul_cancel_right]
  have e2 : (a * b * a⁻¹) • c b⁻¹ = -((a * b * a⁻¹ * b⁻¹) • c b) := by
    rw [← smul_neg, ← d2_inv h b, ← mul_smul, inv_mul_cancel_right]
  rw [h, h, h, e1, e2]
  abel

theorem d2_aug {N : Type} [AddCommGroup N] (π : M →+ N) {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ)
    (h : ∀ (j : ProPSurfaceGroupDuality.Gen g 0) (m : M), ∃ c : Φ → M, (∀ y z : Φ, c (y * z) = c y + y • c z) ∧ c (x j) = m ∧
      (∀ i : ProPSurfaceGroupDuality.Gen g 0, i ≠ j → c (x i) = 0) ∧ π (c (ProPSurfaceGroupDuality.surfaceRelator₄ x)) = 0) :
    ∀ j : ProPSurfaceGroupDuality.Gen g 0, x j ∈ d2_fix Φ π := by
  let f : Fin g → Φ := fun i => x (ProPSurfaceGroupDuality.ga i) * x (ProPSurfaceGroupDuality.gb i) * (x (ProPSurfaceGroupDuality.ga i))⁻¹ * (x (ProPSurfaceGroupDuality.gb i))⁻¹
  have cm : ∀ (K : Subgroup Φ) (i : Fin g), x (ProPSurfaceGroupDuality.ga i) ∈ K → x (ProPSurfaceGroupDuality.gb i) ∈ K → f i ∈ K := fun K i h1 h2 =>
    K.mul_mem (K.mul_mem (K.mul_mem h1 h2) (K.inv_mem h1)) (K.inv_mem h2)
  have tk : ∀ (K : Subgroup Φ) (n : ℕ), (∀ l : Fin g, (l : ℕ) < n → f l ∈ K) → ((List.ofFn f).take n).prod ∈ K := by
    intro K n hK
    refine K.list_prod_mem fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_take_iff_getElem.1 hy
    rw [List.getElem_ofFn]
    exact hK _ (lt_of_lt_of_le hl (min_le_left _ _))
  have dr : ∀ (K : Subgroup Φ) (n : ℕ), (∀ l : Fin g, n ≤ (l : ℕ) → f l ∈ K) → ((List.ofFn f).drop n).prod ∈ K := by
    intro K n hK
    refine K.list_prod_mem fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_drop_iff_getElem.1 hy
    rw [List.getElem_ofFn]
    exact hK _ (Nat.le_add_right _ _)
  have key : ∀ (n : ℕ) (i : Fin g), (i : ℕ) = n → x (ProPSurfaceGroupDuality.ga i) ∈ d2_fix Φ π ∧ x (ProPSurfaceGroupDuality.gb i) ∈ d2_fix Φ π := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro i rfl
      have sp : ProPSurfaceGroupDuality.surfaceRelator₄ x = ((List.ofFn f).take i).prod * (f i * ((List.ofFn f).drop (i + 1)).prod) := by
        have h1 : (i : ℕ) < (List.ofFn f).length := by simp
        have h2 := List.prod_take_mul_prod_drop (List.ofFn f) i
        rw [List.drop_eq_getElem_cons h1, List.prod_cons, List.getElem_ofFn] at h2
        unfold ProPSurfaceGroupDuality.surfaceRelator₄
        rw [List.ofFn_zero, List.prod_nil, mul_one]
        exact h2.symm
      have hA := tk (d2_fix Φ π) i fun l hl => cm _ l (ih l hl l rfl).1 (ih l hl l rfl).2
      have red : ∀ (c : Φ → M) (hc : ∀ y z : Φ, c (y * z) = c y + y • c z),
          (∀ l : Fin g, l ≠ i → c (x (ProPSurfaceGroupDuality.ga l)) = 0 ∧ c (x (ProPSurfaceGroupDuality.gb l)) = 0) → π (c (ProPSurfaceGroupDuality.surfaceRelator₄ x)) = π (c (f i)) := by
        intro c hc h0
        have k1 : c _ = 0 := tk (crossedHomZeros hc) i fun l hl =>
          cm _ l (h0 l (Fin.ne_of_lt hl)).1 (h0 l (Fin.ne_of_lt hl)).2
        have k2 : c _ = 0 := dr (crossedHomZeros hc) (i + 1) fun l hl =>
          cm _ l (h0 l (Fin.ne_of_gt hl)).1 (h0 l (Fin.ne_of_gt hl)).2
        rw [sp, hc, hc, k1, k2, smul_zero, add_zero, zero_add, hA]
      have ha : x (ProPSurfaceGroupDuality.ga i) * x (ProPSurfaceGroupDuality.gb i) * (x (ProPSurfaceGroupDuality.ga i))⁻¹ ∈ d2_fix Φ π := fun m => by
        obtain ⟨c, h1, h2, h3, h4⟩ := h (ProPSurfaceGroupDuality.ga i) m
        rw [red c h1 fun l hl => ⟨h3 _ (by simpa using hl), h3 _ (by simp)⟩, d2_comm h1, h2, h3 (ProPSurfaceGroupDuality.gb i) (by simp)] at h4
        simp only [smul_zero, sub_zero, add_zero, map_sub] at h4
        exact (sub_eq_zero.1 h4).symm
      have hb : x (ProPSurfaceGroupDuality.ga i) * x (ProPSurfaceGroupDuality.gb i) ∈ d2_fix Φ π := fun m => by
        obtain ⟨c, h1, h2, h3, h4⟩ := h (ProPSurfaceGroupDuality.gb i) (x (ProPSurfaceGroupDuality.gb i) • m)
        rw [red c h1 fun l hl => ⟨h3 _ (by simp), h3 _ (by simpa using hl)⟩, d2_comm h1, h2, h3 (ProPSurfaceGroupDuality.ga i) (by simp)] at h4
        simp only [smul_zero, sub_zero, zero_add, map_sub] at h4
        rw [← mul_smul, ← mul_smul, inv_mul_cancel_right, ha] at h4
        exact sub_eq_zero.1 h4
      have hc : x (ProPSurfaceGroupDuality.ga i) ∈ d2_fix Φ π := by
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hb
        simpa [mul_assoc] using this
      exact ⟨hc, by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) hb⟩
  rintro (i | i | i)
  · exact (key i i rfl).1
  · exact (key i i rfl).2
  · exact i.elim0

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
