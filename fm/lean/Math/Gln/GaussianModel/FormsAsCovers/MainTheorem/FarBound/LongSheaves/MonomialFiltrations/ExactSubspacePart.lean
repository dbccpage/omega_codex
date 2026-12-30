import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Supply

open QuaternionForms Submodule Diagonal Wide
open Grand.Limit (Divisors)

section

variable {R M B : Type} [Ring R] [AddCommGroup M] [Module R M] [Ring B] (G : Gauge R) (y : B →+* Module.End R M) (S : Set B) (T : Submodule R M) (N F : ℕ → Submodule R M)

def staying : ℕ → ℕ → Submodule R M
  | 0, i => F i ⊓ T
  | k + 1, i => F i ⊓ (staying k (i + 1) ⊓ ⨅ s : S, (staying k (i + 1) ⊔ N (i + 1)).comap (y s))

def trimmed (n i : ℕ) : Submodule R M := staying y S T N F (n - i) i

variable {y S T N F} {F' : ℕ → Submodule R M} {n : ℕ}

theorem staying_le : ∀ k i, staying y S T N F k i ≤ F i ⊓ T
  | 0, _ => le_rfl
  | k + 1, _ => inf_le_inf_left _ (inf_le_of_left_le ((staying_le k _).trans inf_le_right))

theorem staying_mono (l : F ≤ F') : ∀ k i, staying y S T N F k i ≤ staying y S T N F' k i
  | 0, i => inf_le_inf_right _ (l i)
  | k + 1, i => inf_le_inf (l i) (inf_le_inf (staying_mono l k _) (iInf_mono fun _ => comap_mono (sup_le_sup_right (staying_mono l k _) _)))

theorem ladder_trimmed (mono : Monotone F) : IsLadder y S n (trimmed y S T N F n) N := by
  refine ⟨monotone_nat_of_le_succ fun i => ?_, fun i s l m => map_le_iff_le_comap.2 ?_⟩ <;> unfold trimmed
  · obtain l | l := lt_or_ge i n
    · rw [show n - i = n - (i + 1) + 1 by omega]; exact inf_le_of_right_le inf_le_left
    rw [Nat.sub_eq_zero_of_le l, Nat.sub_eq_zero_of_le (l.trans i.le_succ)]; exact inf_le_inf_right _ (mono i.le_succ)
  rw [show n - i = n - (i + 1) + 1 by omega]; exact inf_le_of_right_le (inf_le_of_right_le (iInf_le _ (⟨s, m⟩ : S)))

theorem null_trimmed (h : IsLadder y S n F N) (few : S.Finite) (null : G (F n) T = 0) {i} (le : i ≤ n) : G (F i) (trimmed y S T N F n i) = 0 := by
  have := few.fintype
  suffices ∀ k i, i + k = n → G (F i) (staying y S T N F k i) = 0 from this _ _ (by omega)
  intro k
  induction k with
  | zero => rintro i rfl; exact (G.self_inf ..).trans null
  | succ k ih =>
    intro i e
    have next := ih (i + 1) (by omega)
    refine (G.self_inf ..).trans (G.inf_eq_zero.2 ⟨G.zero_trans (G.eq_zero (h.mono i.le_succ)) next,
      nonpos_iff_eq_zero.1 ((G.iInf_le_sum ..).trans (Finset.sum_nonpos fun s _ => ?_))⟩)
    rw [← G.map_left]; exact (G.mono_left (h.step (by omega) s.2)).trans ((G.sup_sup ..).trans (by rw [next, G.self, add_zero]))

end

theorem full_staying {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {A : Native X} {S : Set X.self.Ring} {T N F} (central : S ⊆ Subring.center X.self.Ring) (t : A.Full T)
    (a : ∀ i, A.Full (N i)) (b : ∀ i, A.Full (F i)) : ∀ k i, A.Full (staying (acting A) S T N F k i)
  | 0, i => full_inf (b i) t
  | k + 1, i => have h := full_staying central t a b k (i + 1); full_inf (b i) (full_inf h (full_iInf fun s => full_comap (central s.2) (full_join h (a _))))

end FormsAsCovers.Summit.Far.Supply
