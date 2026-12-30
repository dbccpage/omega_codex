import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Form

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [Field F] [CharZero F] {g : ℕ} {s : Fin g → Prop}
omit [CharZero F] in
theorem supportedOnHandles_single_one {i : Fin g ⊕ Fin g} (h : s (i.elim id id)) : sps s (Pi.single i (1 : F)) := fun j n => by
  obtain rfl : j = i := by_contra fun e => n (Pi.single_eq_of_ne e _)
  exact h
omit [CharZero F] in
theorem supportedOnHandles_smul_add_smul {u v : Fin g ⊕ Fin g → F} (a : sps s u) (b : sps s v) (c d : F) : sps s (c • u + d • v) := fun i n => by
  by_contra o
  exact n (by simp [not_not.1 (mt (a i) o), not_not.1 (mt (b i) o)])
omit [CharZero F] in
theorem symplecticForm_J_mulVec_single (i) (x : Fin g ⊕ Fin g → F) : spw (J (Fin g) F *ᵥ Pi.single i 1) x = -x i := by rw [spw, J_mulVec_J_mulVec₂]; simp
variable (h1 : ∀ v : Fin g ⊕ Fin g → F, sps s v → IsSymplecticSupportedOnHandles s (tv v)) (h2 : ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ Submodule.span F {A | ∃ v : _ → F, sps s v ∧ A = tv v})
include h1 h2
theorem mem_of_symplecticForm_mulVec_ne_zero (N : Submodule F (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F)) (h : ∀ A : Matrix _ _ F, IsSymplecticSupportedOnHandles s A → ∀ B ∈ N, ⁅A, B⁆ ∈ N) {B} (b : B ∈ N) {v} (u : sps s v)
    (n : spw v (B *ᵥ v) ≠ 0) (M) (m : IsSymplecticSupportedOnHandles s M) : M ∈ N := by
  have k : ∀ B ∈ N, ∀ v, sps s v → spw v (B *ᵥ v) ≠ 0 → tv v ∈ N := fun B b v u n => by
    have := h _ (h1 v u) _ (h _ (h1 v u) _ b)
    rw [show ⁅tv v, ⁅tv v, B⁆⁆ = tv v * tv v * B + B * (tv v * tv v) - (2 : F) • (tv v * B * tv v) by simp only [Ring.lie_def, two_smul]; noncomm_ring, tv_mul_tv, tv_mul_mul_tv, smul_smul] at this
    exact (N.smul_mem_iff (mul_ne_zero two_ne_zero n)).1 (by simpa using this)
  have k2 : ∀ v w, tv v ∈ N → sps s w → spw w v ≠ 0 → tv w ∈ N := fun v w a b c => k _ a w b (by rw [infinitesimalTransvection_mulVec, w_smul_r, symplecticForm_antisymm v]; simpa using c)
  refine Submodule.span_le.2 ?_ (h2 M m)
  rintro _ ⟨w, o, rfl⟩
  obtain rfl | z := eq_or_ne w 0
  · simp [tv]
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨j, c⟩ := Function.ne_iff.1 (show v ≠ 0 by rintro rfl; exact n (w_zero_l _))
  obtain ⟨x, x1, x2, x3⟩ : ∃ x, sps s x ∧ spw x v ≠ 0 ∧ spw x w ≠ 0 := by
    by_cases e : v i = 0
    · by_cases e' : w j = 0
      · exact ⟨_, supportedOnHandles_smul_add_smul (sps_J_mulVec (supportedOnHandles_single_one (o i a))) (sps_J_mulVec (supportedOnHandles_single_one (u j c))) 1 1, by simp only [w_add_l, one_smul, symplecticForm_J_mulVec_single]; simpa [e, e'] using And.intro c a⟩
      exact ⟨_, sps_J_mulVec (supportedOnHandles_single_one (u j c)), by simp only [symplecticForm_J_mulVec_single]; simpa using And.intro c e'⟩
    exact ⟨_, sps_J_mulVec (supportedOnHandles_single_one (o i a)), by simp only [symplecticForm_J_mulVec_single]; simpa using And.intro e a⟩
  exact k2 x w (k2 v x (k B b v u n) x1 x2) o (by rw [symplecticForm_antisymm]; simpa using x3)
omit h1 h2 [CharZero F] in
theorem symplecticForm_mulVec_antisymm_of_self_eq_zero {B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (h : ∀ v, sps s v → spw v (B *ᵥ v) = 0) {u v} (a : sps s u) (b : sps s v) : spw u (B *ᵥ v) = -spw v (B *ᵥ u) := by
  have := h _ (supportedOnHandles_smul_add_smul a b 1 1)
  simp only [one_smul, mulVec_add, w_add_l, w_add_r, h u a, h v b] at this
  linear_combination this
theorem symplectic_mem_of_ne_zero_mem_lie_stable (N : Submodule F (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F)) (h : ∀ A : Matrix _ _ F, IsSymplecticSupportedOnHandles s A → ∀ B ∈ N, ⁅A, B⁆ ∈ N) (B) (b : B ∈ N) (c : IsSymplecticSupportedOnHandles s B) (n : B ≠ 0) :
    ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N := by
  by_cases e : ∃ v, sps s v ∧ spw v (B *ᵥ v) ≠ 0
  · exact let ⟨_, u, w⟩ := e; mem_of_symplecticForm_mulVec_ne_zero h1 h2 N h b u w
  push Not at e
  have y : ∀ u v, spw u (B *ᵥ v) = spw v (B *ᵥ u) := fun u v => by
    have := h2 B c
    clear e n c b
    induction this using Submodule.span_induction with
    | mem _ e => obtain ⟨w, -, rfl⟩ := e; simp only [infinitesimalTransvection_mulVec, w_smul_r]; rw [symplecticForm_antisymm u, symplecticForm_antisymm v]; ring
    | zero => simp [w_zero_r]
    | add _ _ _ _ a b => simp [add_mulVec, w_add_r, a, b]
    | smul _ _ _ a => simp [smul_mulVec, w_smul_r, a]
  refine (n (Matrix.ext fun i k => by_contra fun z => z ?_)).elim
  have := symplecticForm_mulVec_antisymm_of_self_eq_zero e (sps_J_mulVec (supportedOnHandles_single_one (c.2 i k z).1)) (supportedOnHandles_single_one (c.2 i k z).2)
  rw [y (Pi.single k 1), symplecticForm_J_mulVec_single] at this
  simpa [neg_eq_self] using this
theorem exists_even_symplectic_mem_of_not_scalar (h3 : ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ Submodule.span F {A | ∃ B B' : Matrix _ _ F, IsSymplecticSupportedOnHandles s B ∧ IsSymplecticSupportedOnHandles s B' ∧ A = ⁅B, B'⁆}) (N : ℕ → Submodule F (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F))
    (h : ∀ m (A : Matrix _ _ F), IsSymplecticSupportedOnHandles s A → ∀ B ∈ N m, ⁅A, B⁆ ∈ N m) (h' : ∀ m l, ∀ A ∈ N m, ∀ B ∈ N l, ⁅A, B⁆ ∈ N (m + l)) (m) (o : m ≥ 1) (B) (b : B ∈ N m) (c : IsSupportedOnHandles s B)
    (n : ¬ ∃ c : F, ∀ i k, s (i.elim id id) → B i k = scalar _ c i k) : ∃ k ≥ 1, Even k ∧ ∀ l ≥ 1, ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N (k * l) := by
  suffices ∃ k ≥ 1, ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N k by
    obtain ⟨k, k1, k2⟩ := this
    have : ∀ l ≥ 1, ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N (k * l) := fun l r => by
      induction r with
      | refl => simpa using k2
      | step _ i => exact fun M u => Submodule.span_le.2 (by rintro _ ⟨x, y, a, b, rfl⟩; exact h' _ _ _ (i x a) _ (k2 y b)) (h3 M u)
    exact ⟨k * 2, by omega, by simp, fun l r => mul_assoc k 2 l ▸ this _ (by omega)⟩
  by_cases e : ∃ v, sps s v ∧ spw v (B *ᵥ v) ≠ 0
  · exact let ⟨_, u, w⟩ := e; ⟨m, o, mem_of_symplecticForm_mulVec_ne_zero h1 h2 _ (h m) b u w⟩
  push Not at e
  obtain ⟨u, v, a1, a2, a3, a4⟩ : ∃ u v, sps s u ∧ sps s v ∧ spw u v = 0 ∧ spw u (B *ᵥ v) ≠ 0 := by
    by_contra! z
    have z1 : ∀ i k, i ≠ k → B i k = 0 := fun i k r => by_contra fun t => t (by
      simpa [symplecticForm_J_mulVec_single, -mulVec_single, mulVec_single_one B] using z _ _ (sps_J_mulVec (supportedOnHandles_single_one (c i k t).1)) (supportedOnHandles_single_one (c i k t).2) (by rw [symplecticForm_J_mulVec_single]; simp [r]))
    have z2 : ∀ i k, s (i.elim id id) → s (k.elim id id) → B i i = B k k := fun i k x y => (eq_or_ne i k).elim (· ▸ rfl) fun r => by
      have := z _ _ (supportedOnHandles_smul_add_smul (sps_J_mulVec (supportedOnHandles_single_one x)) (sps_J_mulVec (supportedOnHandles_single_one y)) 1 (-1)) (supportedOnHandles_smul_add_smul (supportedOnHandles_single_one x) (supportedOnHandles_single_one y) 1 1) (by simp only [w_add_l, w_smul_l, symplecticForm_J_mulVec_single]; simp [r, r.symm])
      simp only [w_add_l, w_smul_l, symplecticForm_J_mulVec_single] at this
      simp [mulVec_add, z1 i k r, z1 k i r.symm] at this
      linear_combination -this
    by_cases t : ∃ i : Fin g ⊕ Fin g, s (i.elim id id)
    · obtain ⟨j, t⟩ := t
      exact n ⟨B j j, fun i k x => (eq_or_ne i k).elim (fun r => by simp [← r, z2 i j x t]) fun r => by simp [z1 i k r, r]⟩
    exact n ⟨0, fun i k x => (t ⟨i, x⟩).elim⟩
  refine ⟨m + m, by omega, mem_of_symplecticForm_mulVec_ne_zero h1 h2 _ (h _) (h' _ _ _ b _ (h m _ (h1 v a2) _ b)) a1 ?_⟩
  have a5 : spw v u = 0 := by rw [symplecticForm_antisymm, a3, neg_zero]
  simp only [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, mulVec_sub, infinitesimalTransvection_mulVec, mulVec_smul, w_sub_r, w_smul_r, a3, a5, symplecticForm_mulVec_antisymm_of_self_eq_zero e a2 a1]
  intro z
  exact mul_ne_zero two_ne_zero (mul_ne_zero a4 a4) (by linear_combination -z)
end ProPGrothendieck.SurfaceGroupOuterActions.A
