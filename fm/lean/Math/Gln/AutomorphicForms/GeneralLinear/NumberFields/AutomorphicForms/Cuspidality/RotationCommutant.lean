import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
open Matrix Finset Function
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal.OrthStep
open Ten
variable {k n : ℕ} {B C : TensorPowerOperator k n} {s t : Fin k → Fin n} {i j : Fin n} {a : Fin k}

def rot (k : ℕ) (i j : Fin n) : TensorPowerOperator k n := der k (single i j 1 - single j i 1)

theorem mul_single (C : TensorPowerOperator k n) (i j s t) : (C * der k (single i j 1)) s t = ∑ a, if t a = j then C s (update t a i) else 0 := by
  rw [der_eq, Matrix.mul_sum, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_apply, sum_eq_single (update t a i)]
  · rw [atSlot_apply, prod_eq_one fun b hb => by simp [ne_of_mem_erase hb]]
    simp [single_apply, eq_comm]
  · intro u _ hu
    rw [atSlot_apply]
    by_cases h : i = u a
    · obtain ⟨b, hb⟩ := ne_iff.1 hu
      have ba : b ≠ a := by rintro rfl; simp [h] at hb
      rw [prod_eq_zero (mem_erase.2 ⟨ba, mem_univ b⟩) (by simpa [ba] using hb)]; simp
    · simp [h]
  · simp

theorem single_out (h : j ∉ Set.range t) : (C * der k (single i j 1)) s t = 0 := by
  rw [mul_single]; exact sum_eq_zero fun a _ => ite_eq_right fun e => h ⟨a, e⟩
theorem single_in (hC : ∀ s t, ¬ Injective t → C s t = 0) (ij : i ≠ j) (h : i ∈ Set.range t) : (C * der k (single i j 1)) s t = 0 := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_single]
  refine sum_eq_zero fun a _ => ite_eq_right_iff.2 fun e => hC _ _ fun inj => ?_
  have ba : b ≠ a := by rintro rfl; exact ij e
  exact ba (inj (by simp [ba]))
theorem rot_move (ht : Injective t) (h : i ∉ Set.range t) : (C * rot k i (t a)) s t = C s (update t a i) := by
  rw [rot, der_sub, mul_sub, Matrix.sub_apply, single_out h, mul_single]; simp [ht.eq_iff]
theorem rot_zero (hC : ∀ s t, ¬ Injective t → C s t = 0) (ij : i ≠ j) (h : i ∈ Set.range t ↔ j ∈ Set.range t) : (C * rot k i j) s t = 0 := by
  rw [rot, der_sub, mul_sub, Matrix.sub_apply]
  by_cases e : i ∈ Set.range t
  · rw [single_in hC ij e, single_in hC ij.symm (h.1 e), sub_zero]
  · rw [single_out e, single_out (mt h.2 e), sub_zero]
theorem rot_tr : (rot k i j)ᵀ = -rot k i j := by rw [rot, der_tr, ← der_neg]; simp [transpose_single]

theorem reorder (hs : Injective s) (h : Set.range s ⊆ Set.range t) : ∃ σ : Equiv.Perm (Fin k), s = t ∘ σ := by
  choose f hf using fun a => h ⟨a, rfl⟩
  exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun a b e => hs (by rw [← hf, e, hf])), funext fun a => (hf a).symm⟩

variable (l : proj false k n * B = B) (r : B * proj false k n = B) (c : ∀ i j, Commute B (rot k i j))
include r c

theorem apart (hs : Injective s) (hj : j ∉ Set.range s) (h : s a ∈ Set.range t ↔ j ∈ Set.range t) : B s t = 0 := by
  have ne : ∀ b, s b ≠ j := fun b e => hj ⟨b, e⟩
  have inj : Injective (update s a j) := fun b b' e => by
    by_cases p : b = a <;> by_cases q : b' = a <;> simp_all [hs.eq_iff, (ne _).symm]
  have out : s a ∉ Set.range (update s a j) := fun ⟨b, e⟩ => by
    by_cases p : b = a <;> simp_all [hs.eq_iff]
  have := rot_move (C := Bᵀ) (s := t) (a := a) inj out
  rw [update_idem, update_eq_self, update_self, ← neg_neg (rot k _ _), ← rot_tr, mul_neg, ← transpose_mul, ← (c _ _).eq, Matrix.neg_apply, transpose_apply,
    rot_zero (fun s t h => r ▸ mul_alt_zero B s h) (ne a) h] at this
  simpa using this.symm

theorem spread (ht : Injective t) (h : ∀ s, B s t = 0) : B = 0 := by
  have one : ∀ (u : Fin k → Fin n) a i, Injective u → (∀ s, B s u = 0) → ∀ s, B s (Equiv.swap (u a) i ∘ u) = 0 := fun u a i hu z s => by
    by_cases e : i ∈ Set.range u
    · obtain ⟨b, rfl⟩ := e
      rw [hu.swap_comp, ← r, mul_proj_comp, r, z, mul_zero]
    · have : Equiv.swap (u a) i ∘ u = update u a i := funext fun b => by
        by_cases p : b = a
        · simp [p]
        · rw [update_of_ne p]; exact Equiv.swap_apply_of_ne_of_ne (hu.ne p) fun q => e ⟨b, q⟩
      rw [this, ← rot_move (C := B) (s := s) hu e, (c _ _).eq, mul_apply]; simp [z]
  have all : ∀ (π : Equiv.Perm (Fin n)) s, B s (π ∘ t) = 0 := fun π => by
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact h
    | swap_mul π x y _ ih =>
      have hu := π.injective.comp ht
      rw [Equiv.Perm.coe_mul, comp_assoc]
      by_cases p : x ∈ Set.range (π ∘ t)
      · obtain ⟨a, rfl⟩ := p
        exact one _ a y hu ih
      by_cases q : y ∈ Set.range (π ∘ t)
      · obtain ⟨a, rfl⟩ := q
        exact Equiv.swap_comm _ x ▸ one _ a x hu ih
      rwa [show Equiv.swap x y ∘ π ∘ t = π ∘ t from funext fun b => Equiv.swap_apply_of_ne_of_ne (fun e => p ⟨b, e⟩) fun e => q ⟨b, e⟩]
  ext s u
  by_cases hu : Injective u
  · obtain ⟨π, e⟩ := Equiv.Perm.exists_extending_pair _ _ ht hu
    exact (funext e : π ∘ t = u) ▸ all π s
  · exact r ▸ mul_alt_zero B s hu

include l
theorem core (k0 : 0 < k) (kn : k < n) (ht : Injective t) (h : B t t = 0) (h' : ∀ s, Injective s → Set.range s = (Set.range t)ᶜ → B s t = 0) : B = 0 := by
  refine spread r c ht fun s => ?_
  by_cases hs : Injective s
  swap
  · exact l ▸ alt_mul_zero B hs t
  by_contra z
  have sep : ∀ a j, j ∉ Set.range s → ¬ (s a ∈ Set.range t ↔ j ∈ Set.range t) := fun a j hj e => z (apart r c hs hj e)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range s := not_forall.1 fun e => by simpa [kn.not_ge] using Fintype.card_le_of_surjective s e
  have s0 := sep ⟨0, k0⟩
  by_cases e : j ∈ Set.range t
  · refine z (h' s hs (Set.ext fun x => ⟨?_, fun p => by_contra fun q => ?_⟩))
    · rintro ⟨a, rfl⟩ p; exact sep a j hj (iff_of_true p e)
    · exact s0 x q (iff_of_false (fun y => s0 j hj (iff_of_true y e)) p)
  · obtain ⟨σ, rfl⟩ := reorder (t := t) hs (by rintro _ ⟨a, rfl⟩; exact by_contra fun p => sep a j hj (iff_of_false p e))
    exact z (by rw [← l, proj_mul_comp, l, h, mul_zero])
end GeneralLinearForms.Cuspidal.OrthStep
