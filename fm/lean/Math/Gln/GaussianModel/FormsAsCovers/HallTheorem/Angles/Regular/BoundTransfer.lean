import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.RealStepGenericMatrix

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing MeasureTheory ZeroObject

variable {r : ℕ} {s : Setting r} {σ τ ρ : Stability s.D} {η : ℚ} {C C' K : ℝ} {t : s.D → ℝ}

def Bound (σ : Stability s.D) (e : ℚ) (φ : ℝ) (t : s.D → ℝ) (A : ℝ) : Prop :=
  ∀ R, ∃ W ≥ 0, ∀ Y, (σ.comap (s.T e)).above (-R) Y → (σ.comap (s.T (-e))).below R Y → |t Y| ≤ A * σ.mass Y +
    W * ((σ.comap (s.T e)).mass ((σ.comap (s.T e)).lo (-φ) Y) + (σ.comap (s.T (-e))).mass ((σ.comap (s.T (-e))).hi φ Y))

def Transfer (σ τ : Stability s.D) (C : ℝ) : Prop := ∀ e φ ψ t, ∀ A ≥ 0, ψ < φ → TriAdditive t → Bound σ e φ t A →
  ∃ u, TriAdditive u ∧ Bound τ e ψ u (C * A) ∧ ∀ M ≥ 0, (∀ X, |u X| ≤ M * τ.mass X) → ∀ X, |t X| ≤ C * M * σ.mass X

theorem Bound.mono {e φ ψ A B} (h : Bound σ e φ t A) (l : ψ ≤ φ) (k : A ≤ B) : Bound σ e ψ t B := fun R => (h R).imp fun _ h => ⟨h.1, fun Y a b =>
  (h.2 Y a b).trans (add_le_add (mul_le_mul_of_nonneg_right k (by simp))
    (mul_le_mul_of_nonneg_left (add_le_add (Stability.monotone_mass_lo _ Y (neg_le_neg l)) (Stability.antitone_mass_hi _ Y l)) h.1))⟩

theorem Transfer.refl (σ : Stability s.D) : Transfer σ σ 1 := fun _ _ _ t _ _ l a b => ⟨t, a, b.mono l.le (by simp), by simp⟩

theorem Transfer.trans (h : Transfer σ τ C) (k : Transfer τ ρ C') (p : 0 ≤ C) (p' : 0 ≤ C') : Transfer σ ρ (C * C') := fun e φ ψ t A A0 l a b => by
  obtain ⟨χ, l, l'⟩ := exists_between l
  obtain ⟨u, a, b, c⟩ := h e φ χ t A A0 l' a b
  obtain ⟨v, a, b, d⟩ := k e χ ψ u _ (by positivity) l a b
  exact ⟨v, a, b.mono le_rfl (by linarith), fun M M0 x X => (c _ (by positivity) (d M M0 x) X).trans (by linarith)⟩

theorem exists_ranks (r : ℕ) (u v : ℝ) (U : Set ℝ) (h : ∀ t ∈ Icc u v, ∃ θ ∈ U, |t - θ| < π / 2) :
    ∃ (Θ : Finset U) (c : ℝ), 0 ≤ c ∧ ∀ {s : Setting r} {σ : Stability s.D} X M, σ.Between u v X → (∀ θ ∈ Θ, σ.rk θ X ≤ M) → σ.mass X ≤ c * M := by
  obtain ⟨Θ, cover⟩ := (isCompact_Icc (a := u) (b := v)).elim_finite_subcover (fun θ : U => {t | 0 < Stability.arch (t - θ)})
    (fun _ => isOpen_lt continuous_const (by fun_prop)) fun t m => let ⟨θ, m, l⟩ := h t m
      mem_iUnion.2 ⟨⟨θ, m⟩, (cos_pos_of_mem_Ioo (abs_lt.1 l)).trans_eq (Stability.arch_of_le l.le).symm⟩
  obtain ⟨c, pos, le⟩ := (isCompact_Icc (a := u) (b := v)).exists_forall_le' (f := fun t => ∑ θ ∈ Θ, Stability.arch (t - θ)) (a := 0) (by fun_prop)
    fun t m => Finset.sum_pos' (by simp) (let ⟨θ, m, p⟩ := mem_iUnion₂.1 (cover m); ⟨θ, m, p⟩)
  refine ⟨Θ, Θ.card / c, by positivity, fun {s σ} X M b l => ?_⟩
  have := σ.mass_mul_le_integral (σ.integrable (by fun_prop) X) ((σ.ae_of_between b).mono le)
  rw [integral_finsetSum _ fun _ _ => σ.integrable (by fun_prop) X] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, ← nsmul_eq_mul]; exact this.trans (Finset.sum_le_card_nsmul _ _ _ l)

theorem additive_pow (h : TriAdditive t) (X) : ∀ n, t (pow X n) = n * t X
  | 0 => by simpa [pow] using h.zero (isZero_zero _)
  | n + 1 => by rw [pow, h.biprod, additive_pow h X n]; push_cast; ring

theorem cuts_pow {θ A X B} (h : σ.Cuts θ A X B) (n) : σ.below θ (pow A n) ∧ σ.above θ (pow B n) := by
  induction n with
  | zero => exact ⟨.zero (isZero_zero _), .zero (isZero_zero _)⟩
  | succ n k => exact ⟨k.1.biprod h.2, k.2.biprod h.3⟩

theorem mass_cut_pow (σ : Stability s.D) (θ X n) : σ.mass (σ.lo θ (pow X n)) ≤ n * σ.mass (σ.lo θ X) ∧ σ.mass (σ.hi θ (pow X n)) ≤ n * σ.mass (σ.hi θ X) := by
  have e (A B) : σ.mass (σ.lo θ (A ⊞ B)) = σ.mass (σ.lo θ A) + σ.mass (σ.lo θ B) := by rw [σ.mass_iso (σ.nonempty_lo_biprod θ A B).some, σ.mass_biprod]
  exact ⟨pow_le (μ := fun X => σ.mass (σ.lo θ X)) (σ.mass_lo_eq_zero.2 (.zero (isZero_zero _))) (fun A B => (e A B).le) X n,
    pow_le (μ := fun X => σ.mass (σ.hi θ X)) (σ.mass_hi_eq_zero.2 (.zero (isZero_zero _))) (fun A B => by
      linarith [e A B, σ.mass_lo_add_hi θ A, σ.mass_lo_add_hi θ B, σ.mass_lo_add_hi θ (A ⊞ B), σ.mass_biprod A B]) X n⟩

theorem RealStep.bound {a b : ℕ} (h : RealStep σ τ η a b) (C0 : 0 ≤ C) (le : ∀ X, σ.mass X ≤ C * τ.mass X) {e φ ψ A} (A0 : 0 ≤ A) (lt : ψ < φ)
    (add : TriAdditive t) (bd : Bound σ e φ t A) : Bound τ e ψ (fun X => b * t ((s.T η).obj X) - a * t X) ((a + 2 * b) * C * A) := fun R => by
  have := two_le_pi
  obtain ⟨W, W0, bd⟩ := bd (R + π)
  obtain ⟨δ, δ0, _, _⟩ : ∃ δ > 0, δ ≤ φ - ψ ∧ δ ≤ 1 := ⟨_, lt_min (sub_pos.2 lt) one_pos, min_le_left .., min_le_right ..⟩
  have h₁ := h.comap e; have h₂ := h.comap (-e)
  have le₁ (X) : (σ.comap (s.T e)).mass X ≤ C * (τ.comap (s.T e)).mass X := by simpa using le _
  have le₂ (X) : (σ.comap (s.T (-e))).mass X ≤ C * (τ.comap (s.T (-e))).mass X := by simpa using le _
  generalize σ.comap (s.T e) = σ₁, σ.comap (s.T (-e)) = σ₂, τ.comap (s.T e) = τ₁, τ.comap (s.T (-e)) = τ₂ at *
  obtain ⟨Θ₁, c₁, p₁, k₁⟩ := exists_ranks r (-(R + π)) (-φ) (Iic (-ψ - π / 2)) fun t ⟨_, _⟩ => ⟨t + δ - π / 2, mem_Iic.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  obtain ⟨Θ₂, c₂, p₂, k₂⟩ := exists_ranks r φ (R + π) (Ici (ψ + π / 2)) fun t ⟨_, _⟩ => ⟨t - δ + π / 2, mem_Ici.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  refine ⟨W * (c₁ + c₂) * ((a + 2 * b) * C), by positivity, fun X u l => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨ε', pos, small⟩ := exists_pos_mul_lt pos (W * (c₁ + c₂))
  obtain ⟨n, n0, x, generic⟩ := exists_generic (μ := fun X => σ₁.mass X + σ₂.mass X) (T := s.T η)
    (F := Sum.elim (fun θ : Θ₁ => σ₁.rankFn (θ + π)) fun θ : Θ₂ => σ₂.rankFn θ)
    ⟨fun t => by linarith [σ₁.isNorm.le_add t, σ₂.isNorm.le_add t], by simp, by simp [add_eq_zero_iff_of_nonneg, Stability.mass_eq_zero]⟩
    (Sum.rec (fun _ => h₁.grows (by simp) _) fun _ => h₂.grows (by simp) _) X a b pos
  obtain ⟨Q, q, T⟩ := IsTri.cone x
  replace u := h₁.above (cuts_pow u.cuts n).2
  replace l : σ₂.below _ (pow X n) := h₂.upper (cuts_pow l.cuts n).1
  have uQ : σ₁.above (-(R + π)) Q := T.isExt.above₃ (cuts_pow u.cuts a).2 (cuts_pow (h₁.turns.above u).cuts b).2.mono
  have lQ : σ₂.below (R + π) Q := T.isExt.below₃ (cuts_pow l.cuts a).1 (cuts_pow (h₂.up l).cuts b).1
  have m₁ := k₁ _ ((a + 2 * b) * (C * (n * (τ₁.mass (τ₁.lo (-ψ) X) + τ₂.mass (τ₂.hi ψ X)))) + n * ε') (uQ.between_lo (-φ)) fun θ m => by
    have := (h₁.cone T (generic (.inl ⟨θ, m⟩))).1
    rw [add_sub_cancel_right] at this
    grw [σ₁.rk_lo_le, this, le₁, (mass_cut_pow ..).1]; gcongr
    exact le_add_of_le_of_nonneg (τ₁.monotone_mass_lo X (by linarith [mem_Iic.1 θ.2])) (by simp)
  have m₂ := k₂ _ ((a + 2 * b) * (C * (n * (τ₁.mass (τ₁.lo (-ψ) X) + τ₂.mass (τ₂.hi ψ X)))) + n * ε') (lQ.between_hi φ) fun θ m => by
    grw [σ₂.rk_hi_le, (h₂.cone T (generic (.inr ⟨θ, m⟩))).2, le₂, (mass_cut_pow ..).2]; gcongr
    exact le_add_of_nonneg_of_le (by simp) (τ₂.antitone_mass_hi X (by linarith [mem_Ici.1 θ.2]))
  have eq : t Q = n * (b * t ((s.T η).obj X) - a * t X) := by
    have := add T.isExt
    simp only [additive_pow add, add.iso (powMap (s.T η) X n)] at this; linarith
  specialize bd Q uQ lQ
  rw [eq, abs_mul, Nat.abs_cast] at bd
  grw [m₁, m₂, σ.isNorm.le₃ T.isExt, norm_pow σ.isNorm _ a, norm_pow σ.isNorm _ b, h.mass, norm_pow σ.isNorm, le] at bd
  exact le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith [mul_le_mul_of_nonneg_left small.le n.cast_nonneg]) (by positivity)

theorem exists_inverse {a b : ℝ} (ne : b ≠ a) (n : ℕ) : ∃ c ≥ 0, ∀ (s : Setting r) (σ : Stability s.D) η, (∀ X, σ.mass ((s.T η).obj X) ≤ 2 * σ.mass X) →
    ∀ t : s.D → ℝ, ∀ M ≥ 0, (fun t X => t ((s.T η).obj X) - t X)^[n] t = 0 → (∀ X, |b * t ((s.T η).obj X) - a * t X| ≤ M * σ.mass X) →
      ∀ X, |t X| ≤ c * M * σ.mass X := by
  induction n with
  | zero => exact ⟨0, le_rfl, by rintro _ _ _ - _ _ - (rfl : _ = _) -; simp⟩
  | succ n ih =>
    obtain ⟨c, c0, ih⟩ := ih
    refine ⟨(1 + 3 * |b| * c) / |b - a|, by positivity, fun s σ η mass t M M0 z l X => ?_⟩
    have k := ih s σ η mass _ (3 * M) (by positivity) z (fun X => by
      have := l ((s.T η).obj X); grw [mass] at this
      exact (le_of_eq (congrArg _ (by ring))).trans (((abs_sub ..).trans (add_le_add this (l X))).trans (by linarith))) X
    rw [mul_assoc _ M, div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 ne)), ← abs_mul,
      show t X * (b - a) = b * t ((s.T η).obj X) - a * t X - b * (t ((s.T η).obj X) - t X) by ring]
    grw [abs_sub, l, abs_mul, k]; linarith

theorem exists_transfer (n : Narrow r K η) {q : ℚ} (ne : q ≠ 0) (lt : η * q < 1) (C0 : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : Setting r) (σ τ : Stability s.D) z,
    Good σ z K → IsStep σ τ η (q : ℝ) → (∀ X, τ.mass X ≤ C * σ.mass X) → (∀ X, σ.mass X ≤ C * τ.mass X) → Transfer σ τ C' := by
  obtain ⟨a, b, a0, b0, eq⟩ : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℝ) = (1 - η * q) * b := by
    have p := Rat.num_pos.2 (sub_pos.2 lt); have e := Rat.mul_den_eq_num (1 - η * q)
    lift (1 - η * q).num to ℕ using p.le with a
    exact ⟨a, _, by omega, (1 - η * q).pos, mod_cast e.symm⟩
  obtain ⟨c, c0, inv⟩ := exists_inverse (r := r) (a := a) (b := b) (by simp [eq, b0.ne', n.1.ne', ne]) (r + 1)
  refine ⟨max ((a + 2 * b) * C) (c * C), by positivity, fun s σ τ z g st ge le e φ ψ t A A0 lt add bd => ?_⟩
  have small := n.mem ⟨n.1.le, le_rfl⟩
  have h : RealStep σ τ η a b := ⟨⟨n.1, a0⟩, ⟨_, speed_nonneg r K, g.speed⟩, g.turns _ small, g.mass_twist small, fun θ X => by
    have x := congrArg Complex.re (st.Z X); have y := congrArg Complex.im (st.Z X)
    simp at x y; simp only [Stability.proj, eq]; linear_combination b * cos θ * x + b * sin θ * y, st.lower, st.upper⟩
  exact ⟨_, ((add.comp (s.T η)).const_mul _).sub (add.const_mul _), (h.bound C0 le A0 lt add bd).mono le_rfl (by grw [← le_max_left]),
    fun M M0 l X => (inv s σ η h.mass t (M * C) (by positivity) (s.dies η add) (fun X => (l X).trans (by grw [ge, mul_assoc])) X).trans
      (by have := σ.mass_nonneg X; grw [← le_max_right]; linarith)⟩

end FormsAsCovers.Hall.Angles.Regular
