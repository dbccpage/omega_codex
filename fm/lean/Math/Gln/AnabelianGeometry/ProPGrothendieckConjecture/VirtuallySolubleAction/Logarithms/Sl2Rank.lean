import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Polynomial Module
section
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {e f h : Module.End K V}
omit [CharZero K] in
theorem sl2_h_e_pow_apply (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (k : ℕ) (v) : h ((e ^ k) v) = (e ^ k) (h v) + (2 * k : K) • (e ^ k) v := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', End.mul_apply, a, ih, map_add, map_smul, Nat.cast_succ]; module
theorem s2_nil [FiniteDimensional K V] (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) : ∃ N, e ^ N = 0 := by
  by_contra! c
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 * k : K)) (fun i j x => by simpa using x) (fun k => ?_) (End.finite_hasEigenvalue (LinearMap.mulLeft K h - LinearMap.mulRight K h))
  refine End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 ?_, c k⟩
  ext v; simp [sl2_h_e_pow_apply a]
omit [CharZero K] in
theorem sl2_e_pow_succ_f_apply (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (c : ∀ v, e (f v) = f (e v) + h v) (k : ℕ) (v) :
    (e ^ (k + 1)) (f v) = f ((e ^ (k + 1)) v) + (k + 1 : K) • (h ((e ^ k) v) - (k : K) • (e ^ k) v) := by
  induction k generalizing v with
  | zero => simp [c]
  | succ k ih =>
    have z (v) : (e ^ k) (e v) = (e ^ (k + 1)) v := by rw [pow_succ]; rfl
    rw [pow_succ e (k + 1), End.mul_apply, End.mul_apply, c, map_add, ih, z, sl2_h_e_pow_apply a (k + 1)]
    simp only [Nat.cast_succ]; module
theorem s2_id (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (c : ∀ v, e (f v) = f (e v) + h v) {m : ℕ} {v} (z : (e ^ (m + 1)) v = 0) (n : ℕ) :
    (e ^ (m + n + 1)) ((f ^ n) v) = 0 ∧ ∃ t : K, t ≠ 0 ∧ (e ^ (m + n)) ((f ^ n) v) = t • aeval h (∏ j ∈ Finset.Ico m (m + n), (X - C (j : K))) ((e ^ m) v) := by
  induction n with
  | zero => exact ⟨z, 1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨i, t, t0, ht⟩ := ih
    rw [pow_succ' f, End.mul_apply, ← add_assoc]
    refine ⟨by rw [sl2_e_pow_succ_f_apply a c, pow_succ' e (m + n + 1), End.mul_apply, i]; simp, ((m + n : ℕ) + 1) * t, mul_ne_zero (Nat.cast_add_one_ne_zero _) t0, ?_⟩
    rw [sl2_e_pow_succ_f_apply a c, i, ht, Finset.prod_Ico_succ_top (Nat.le_add_right m n), mul_comm (Finset.prod _ _), map_mul]
    simp only [map_zero, map_smul, map_sub, aeval_X, aeval_C, End.mul_apply, LinearMap.sub_apply, algebraMap_end_apply]; module
theorem s2_kill [FiniteDimensional K V] (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v) {m : ℕ} {v}
    (z : (e ^ (m + 1)) v = 0) : ∃ n, aeval h (∏ j ∈ Finset.Ico m n, (X - C (j : K))) ((e ^ m) v) = 0 := by
  obtain ⟨N, hN⟩ := s2_nil b
  obtain ⟨-, t, t0, ht⟩ := s2_id a c z N
  rw [hN, LinearMap.zero_apply, map_zero] at ht
  exact ⟨_, (smul_eq_zero.1 ht.symm).resolve_left t0⟩
theorem s2_dec (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (G : Submodule K V) (s : Finset ℕ) : (∀ v, ∀ j ∈ s, e v = 0 → h v = (j : K) • v → v ∈ G) →
    ∀ u, e u = 0 → aeval h (∏ j ∈ s, (X - C (j : K))) u = 0 → u ∈ G := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro g u z k
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have : u = 0 := by simpa using k
    exact this ▸ zero_mem _
  rcases Finset.eq_singleton_or_nontrivial hi with rfl | ⟨i, hi, j, hj, ne⟩
  · exact g u i hi z (by simpa [sub_eq_zero, Nat.cast_smul_eq_nsmul] using k)
  have q (i) (hi : i ∈ s) : h u - (i : K) • u ∈ G := by
    refine ih _ (Finset.erase_ssubset hi) (fun v j m => g v j (Finset.mem_of_mem_erase m)) _ ?_ ?_
    · have := a u
      simp only [z, map_zero, smul_zero, add_zero] at this
      simp [z, ← this]
    · rw [← Finset.prod_erase_mul _ _ hi, map_mul] at k
      simpa only [map_sub, aeval_X, aeval_C, End.mul_apply, LinearMap.sub_apply, algebraMap_end_apply] using k
  have := sub_mem (q j hj) (q i hi)
  rwa [sub_sub_sub_cancel_left, ← sub_smul, G.smul_mem_iff (sub_ne_zero.2 (Nat.cast_injective.ne ne))] at this
theorem s2_top [FiniteDimensional K V] (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v)
    (S : Submodule K V) (s1 : ∀ v ∈ S, f v ∈ S) (s2 : ∀ v (j : ℕ), e v = 0 → h v = (j : K) • v → v ∈ S) : S = ⊤ := by
  have fp (n : ℕ) (v) (m : v ∈ S) : (f ^ n) v ∈ S := by
    induction n with
    | zero => exact m
    | succ n ih => rw [pow_succ']; exact s1 _ ih
  have (m : ℕ) : ∀ v, (e ^ m) v = 0 → v ∈ S := by
    induction m with
    | zero => intro v z; rw [show v = 0 from z]; exact zero_mem _
    | succ m ih =>
      intro v z
      obtain ⟨n, k⟩ := s2_kill a b c z
      obtain ⟨y, my, ey⟩ := s2_dec a (S.map (e ^ m)) _ (fun x j mj ex hx => by
        obtain ⟨-, t, t0, ht⟩ := s2_id a c (m := 0) (v := x) (by simpa using ex) m
        rw [zero_add, pow_zero, End.one_apply, End.aeval_apply_of_mem_apply_eq_smul hx, smul_smul] at ht
        refine (Submodule.smul_mem_iff _ (mul_ne_zero t0 ?_)).1 ⟨_, fp m x (s2 x j ex hx), ht⟩
        rw [eval_prod]
        refine Finset.prod_ne_zero_iff.2 fun i mi => ?_
        have : j ≠ i := by simp only [Finset.mem_Ico] at mi mj; omega
        simpa [sub_eq_zero] using this) _ (by rwa [pow_succ'] at z) k
      have := add_mem (ih (v - y) (by rw [map_sub, ey, sub_self])) my
      rwa [sub_add_cancel] at this
  obtain ⟨N, hN⟩ := s2_nil a
  exact eq_top_iff.2 fun v _ => this N v (by simp [hN])
variable {r : ℕ} (β : Basis (Fin r) K V) (w : Fin r → ℤ)
def s2_T (P : ℤ → Prop) : Submodule K V := Submodule.span K (β '' {i | P (w i)})
variable {β w} {P P' : ℤ → Prop}
omit [CharZero K] in
theorem s2_mem {v} : v ∈ s2_T β w P ↔ ∀ i, ¬ P (w i) → β.repr v i = 0 := by
  rw [s2_T, β.mem_span_image]
  exact forall_congr' fun i => by simp [not_imp_comm]
omit [CharZero K] in
theorem s2_dim : finrank K (s2_T β w P) = Nat.card {i | P (w i)} := by
  classical
  rw [s2_T, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (β.linearIndependent.comp _ Subtype.val_injective)
omit [CharZero K] in
theorem s2_co (d : ∀ i, h (β i) = (w i : K) • β i) (q : K[X]) (v i) : β.repr (aeval h q v) i = q.eval (w i : K) * β.repr v i := by
  have : β.coord i ∘ₗ aeval h q = q.eval (w i : K) • β.coord i := β.ext fun j => by
    simp only [LinearMap.comp_apply, End.aeval_apply_of_mem_apply_eq_smul (d j), map_smul, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs with x
    · rw [x]
    · simp
  exact LinearMap.congr_fun this v
theorem s2_map (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (d : ∀ i, h (β i) = (w i : K) • β i) (k : ℕ) (l : ∀ x, P x → P' (x + 2 * k)) : (s2_T β w P).map (e ^ k) ≤ s2_T β w P' := by
  rw [s2_T, Submodule.map_span_le]
  rintro _ ⟨j, m, rfl⟩
  refine s2_mem.2 fun i n => ?_
  have := s2_co d X ((e ^ k) (β j)) i
  rw [aeval_X, eval_X, sl2_h_e_pow_apply a, d, map_smul, ← add_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff] at this
  refine this.resolve_left fun x => n ?_
  have : w j + 2 * k = w i := by exact_mod_cast x
  exact this ▸ l _ m
theorem s2_inj (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v) (d : ∀ i, h (β i) = (w i : K) • β i)
    (k : ℕ) (l : ∀ x, P x → x ≤ -k) : finrank K ((s2_T β w P).map (e ^ k)) = Nat.card {i | P (w i)} := by
  have := Module.Finite.of_basis β
  have (m : ℕ) (v) (mv : v ∈ s2_T β w P) : m ≤ k → (e ^ m) v = 0 → v = 0 := by
    induction m with
    | zero => exact fun _ z => z
    | succ m ih =>
      refine fun mk z => ih (by omega) (β.ext_elem fun i => ?_)
      obtain ⟨n, q⟩ := s2_kill a b c z
      have := s2_co d (∏ j ∈ Finset.Ico m n, (X - C (j : K))) ((e ^ m) v) i
      rw [q, map_zero, Finsupp.zero_apply, zero_eq_mul, eval_prod, Finset.prod_eq_zero_iff] at this
      rw [map_zero, Finsupp.zero_apply]
      refine this.elim (fun ⟨j, mj, x⟩ => s2_mem.1 (s2_map (P' := (· < m)) a d m (fun x y => by have := l x y; omega) ⟨v, mv, rfl⟩) i ?_) id
      have : (w i : K) = j := by simpa [sub_eq_zero] using x
      have : w i = j := by exact_mod_cast this
      have := (Finset.mem_Ico.1 mj).1
      omega
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, s2_dim]
  exact (injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (this k v v.2 le_rfl z)
theorem s2_le (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v) (d : ∀ i, h (β i) = (w i : K) • β i)
    (k : ℕ) : Nat.card {i | w i = -k} ≤ Nat.card {i | w i = k} := by
  have := Module.Finite.of_basis β
  rw [← s2_inj (P := (· = -k)) a b c d k fun x y => y.le, ← s2_dim (β := β) (P := (· = k))]
  exact Submodule.finrank_mono (s2_map a d k fun x y => by omega)
theorem s2_sym (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v) (d : ∀ i, h (β i) = (w i : K) • β i)
    (k : ℕ) : Nat.card {i | w i = k} = Nat.card {i | w i = -k} := by
  refine le_antisymm ?_ (s2_le a b c d k)
  simpa only [neg_inj, neg_eq_iff_eq_neg, neg_neg] using s2_le (β := β) (w := fun i => -w i) b (f := e) (by rwa [neg_neg]) (fun v => by simp [c]) (fun i => by simp [d]) k
theorem s2_rk (a : ∀ v, h (e v) = e (h v) + (2 : K) • e v) (b : ∀ v, (-h) (f v) = f ((-h) v) + (2 : K) • f v) (c : ∀ v, e (f v) = f (e v) + h v) (d : ∀ i, h (β i) = (w i : K) • β i)
    (k : ℕ) : finrank K (LinearMap.range (e ^ k)) = Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} := by
  have := Module.Finite.of_basis β
  rw [← s2_inj (P := (· < -k)) a b c d k fun x y => y.le, ← s2_dim (β := β) (P := (k ≤ ·)), ← Submodule.finrank_sup_add_finrank_inf_eq]
  have x : (s2_T β w (· < -k)).map (e ^ k) ⊓ s2_T β w (k ≤ ·) = ⊥ := eq_bot_iff.2 fun v m => β.ext_elem fun i => by
    rw [map_zero, Finsupp.zero_apply]
    by_cases y : (k : ℤ) ≤ w i
    · exact s2_mem.1 (s2_map (P' := (· < k)) a d k (fun x y => by omega) m.1) i (by omega)
    · exact s2_mem.1 m.2 i y
  rw [x, finrank_bot, add_zero]
  refine congrArg (fun S : Submodule K V => finrank K S) (le_antisymm ?_ (sup_le LinearMap.map_le_range (Submodule.span_le.2 ?_)))
  · rw [LinearMap.range_eq_map, ← β.span_eq, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    by_cases y : w i < -k
    · exact Submodule.mem_sup_left ⟨_, Submodule.subset_span ⟨i, y, rfl⟩, rfl⟩
    · exact Submodule.mem_sup_right (s2_map (P := fun x => ¬ x < -k) a d k (fun x y => by omega) ⟨_, Submodule.subset_span ⟨i, y, rfl⟩, rfl⟩)
  · rintro _ ⟨i, y, rfl⟩
    obtain ⟨n, hn⟩ := Int.le.dest (show (k : ℤ) ≤ w i from y)
    have := Submodule.eq_of_le_of_finrank_le (s2_map (P := (· = -(k + n : ℕ))) (P' := (· = (k + n : ℕ))) a d (k + n) fun x y => by omega)
      (by rw [s2_inj a b c d _ fun x y => y.le, s2_dim, s2_sym a b c d])
    obtain ⟨v, -, ev⟩ := this.ge (Submodule.subset_span ⟨i, (by simpa using hn.symm), rfl⟩)
    exact ⟨(e ^ n) v, by rw [← ev, pow_add]; rfl⟩
end
theorem s2_holds : S2 := by
  intro K _ _ r e f h c a b
  replace c : ∀ v, e.toLin' (f.toLin' v) = f.toLin' (e.toLin' v) + h.toLin' v := fun v => by simp [c]
  replace a : ∀ v, h.toLin' (e.toLin' v) = e.toLin' (h.toLin' v) + (2 : K) • e.toLin' v := fun v => by
    simp [sub_eq_iff_eq_add'.1 a, Matrix.add_mulVec, two_smul]
  replace b : ∀ v, (-h.toLin') (f.toLin' v) = f.toLin' ((-h.toLin') v) + (2 : K) • f.toLin' v := fun v => by
    simp [sub_eq_iff_eq_add'.1 b, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, two_smul, add_comm]
  have t := s2_top a b c (Submodule.span K {v | ∃ j : ℤ, h.toLin' v = (j : K) • v}) (fun v m => by
    refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem m)
    rintro v ⟨j, hj⟩
    refine Submodule.subset_span ⟨j - 2, ?_⟩
    have := b v
    rw [LinearMap.neg_apply, LinearMap.neg_apply, hj, map_neg, map_smul, neg_eq_iff_eq_neg] at this
    rw [this]; push_cast; module) fun v j _ x => Submodule.subset_span ⟨j, by simpa using x⟩
  have u := Submodule.exists_fun_fin_finrank_span_eq K {v | ∃ j : ℤ, h.toLin' v = (j : K) • v}
  rw [t, finrank_top, finrank_fin_fun] at u
  obtain ⟨β, m, s, li⟩ := u
  choose w d using m
  obtain ⟨β, rfl⟩ : ∃ γ : Basis (Fin r) K (Fin r → K), ⇑γ = β := ⟨Basis.mk li s.ge, Basis.coe_mk _ _⟩
  refine ⟨w, ?_, fun x => ?_, fun k => ?_, s2_top a b c⟩
  · rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ β, ← Matrix.charpoly_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, d, Matrix.diagonal_apply]
    split_ifs with x
    · simp [x]
    · simp [x]
  · obtain ⟨k, rfl | rfl⟩ := x.eq_nat_or_neg
    · exact s2_sym a b c d k
    · rw [neg_neg]; exact (s2_sym a b c d k).symm
  · rw [← s2_rk a b c d k, ← Matrix.toLin'_pow]; rfl
end ProPGrothendieck.VirtuallySolubleAction
