import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Density.Cocompact

set_option autoImplicit false

open scoped MatrixGroups commutatorElement Topology
open Matrix Filter

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

namespace Density

variable {q : ℕ} [Fact q.Prime]

noncomputable def ratio (q : ℕ) : ℝ := √(q : ℝ)⁻¹

theorem ratio_pos : 0 < ratio q := by simp [ratio, NeZero.pos q]

theorem ratio_lt_one : ratio q < 1 := by
  rw [ratio, Real.sqrt_lt' one_pos, one_pow]
  exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : q.Prime).one_lt)

def HasDepth (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ_[q]) : Prop :=
  ∀ a b : Fin 2, ‖X a b‖ ≤ ratio q ^ n * (ratio q ^ b.1 / ratio q ^ a.1)

namespace HasDepth

variable {m n : ℕ} {X Y : Matrix (Fin 2) (Fin 2) ℂ_[q]}

theorem zero : HasDepth (q := q) n 0 := fun a b => by
  have := ratio_pos (q := q)
  rw [Matrix.zero_apply, norm_zero]
  positivity

theorem mono (hX : HasDepth n X) (h : m ≤ n) : HasDepth m X := fun a b => by
  have := ratio_pos (q := q)
  exact (hX a b).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one this.le ratio_lt_one.le h)
    (by positivity))

theorem add (hX : HasDepth n X) (hY : HasDepth n Y) : HasDepth n (X + Y) := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX a b) (hY a b))

theorem neg (hX : HasDepth n X) : HasDepth n (-X) := fun a b => (norm_neg _).trans_le (hX a b)

theorem sub (hX : HasDepth n X) (hY : HasDepth n Y) : HasDepth n (X - Y) :=
  sub_eq_add_neg X Y ▸ hX.add hY.neg

theorem mul (hX : HasDepth m X) (hY : HasDepth n Y) : HasDepth (m + n) (X * Y) := fun a b => by
  have := ratio_pos (q := q)
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
  refine (norm_mul_le_of_le (hX a c) (hY c b)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem lie (hX : HasDepth m X) (hY : HasDepth n Y) : HasDepth (m + n) (X * Y - Y * X) :=
  (hX.mul hY).sub (add_comm n m ▸ hY.mul hX)

end HasDepth

section Iwahori

variable {M N : SL(2, ℂ_[q])}

theorem hasDepth_diagonal (hM : IsIwahori M) : HasDepth 0 (diagonal M.1.diag) := fun a b => by
  rcases eq_or_ne a b with rfl | h
  · simpa [ratio_pos.ne'] using hM.1 a a
  · rw [diagonal_apply_ne _ h]
    exact HasDepth.zero a b

theorem hasDepth_sub_diagonal (hM : IsIwahori M) : HasDepth 1 (M.1 - diagonal M.1.diag) := fun a b => by
  have h : ratio q * ratio q = (q : ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
  fin_cases a <;> fin_cases b <;> simp [ratio_pos.le, ratio_pos.ne', h, hM.1, hM.2]

theorem hasDepth_of_isIwahori (hM : IsIwahori M) : HasDepth 0 M.1 := by
  simpa using ((hasDepth_sub_diagonal hM).mono zero_le_one).add (hasDepth_diagonal hM)

theorem hasDepth_lie (hM : IsIwahori M) (hN : IsIwahori N) : HasDepth 1 (M.1 * N.1 - N.1 * M.1) := by
  convert ((hasDepth_sub_diagonal hM).lie (hasDepth_of_isIwahori hN)).add
    ((hasDepth_diagonal hM).lie (hasDepth_sub_diagonal hN)) using 1
  simp only [sub_mul, mul_sub, (commute_diagonal M.1.diag N.1.diag).eq]
  abel

end Iwahori

theorem exists_depth {V : Set SL(2, ℂ_[q])} (hV : V ∈ 𝓝 1) :
    ∃ n, ∀ M : SL(2, ℂ_[q]), HasDepth n (M.1 - 1) → M ∈ V := by
  by_contra! h
  choose M hM hMV using h
  have h : Tendsto M atTop (𝓝 1) :=
    tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b =>
      tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm (fun n => hM n a b) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos (q := q)).le
          ratio_lt_one).mul_const (ratio q ^ b.1 / ratio q ^ a.1)
  obtain ⟨n, hn⟩ := (h.eventually_mem hV).exists
  exact hMV n hn

theorem hasDepth_of_mem_commutator {G : Type} [Group G] (ψ : G →* SL(2, ℂ_[q])) {H : Subgroup G} {n : ℕ}
    (hH : ∀ x ∈ H, IsIwahori (ψ x))
    (h : ∀ x ∈ H, ∀ y ∈ H, HasDepth n ((ψ x).1 * (ψ y).1 - (ψ y).1 * (ψ x).1)) {x : G}
    (hx : x ∈ ⁅H, H⁆) : HasDepth n ((ψ x).1 - 1) := by
  have key {x y z : G} (h : HasDepth n ((ψ x).1 - (ψ y).1)) (hz : z ∈ H) :
      HasDepth n ((ψ (x * z)).1 - (ψ (y * z)).1) := by
    simpa [sub_mul] using h.mul (hasDepth_of_isIwahori (hH z hz))
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have h' := key (key (x := a * b) (y := b * a) (by simpa using h a ha b hb) (inv_mem ha)) (inv_mem hb)
    rwa [mul_inv_cancel_right, mul_inv_cancel, map_one] at h'
  | one => simpa using HasDepth.zero
  | mul x y _ hy ihx ihy =>
    simpa using (key (x := x) (y := 1) (by simpa using ihx) (H.commutator_le_self hy)).add ihy
  | inv x hx ih =>
    simpa using (key (x := x) (y := 1) (by simpa using ih) (inv_mem (H.commutator_le_self hx))).neg

theorem exists_subgroup {l : ℕ} [Fact l.Prime] {G : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q]))}
    (hG : IsIharaLattice G) (n : ℕ) :
    ∃ H ≤ G, IsNonelementary (MonoidHom.fst _ _) H ∧ ∀ x ∈ H, HasDepth (n + 1) (x.2.1 - 1) := by
  induction n with
  | zero =>
    exact ⟨⁅G, G⁆, G.commutator_le_self, (isNonelementary hG).commutator, fun _ =>
      hasDepth_of_mem_commutator (MonoidHom.snd _ _) hG.iwahori fun x hx y hy =>
        hasDepth_lie (hG.iwahori x hx) (hG.iwahori y hy)⟩
  | succ n ih =>
    obtain ⟨H, hHG, hH, h⟩ := ih
    refine ⟨⁅H, H⁆, H.commutator_le_self.trans hHG, hH.commutator, fun _ =>
      hasDepth_of_mem_commutator (MonoidHom.snd _ _) (fun x hx => hG.iwahori x (hHG hx))
        fun x hx y hy => ?_⟩
    convert (h x hx).lie ((h y hy).mono (Nat.le_add_left 1 n)) using 1
    simp only [MonoidHom.coe_snd]
    noncomm_ring

end Density

theorem densityStep : DensityStep := by
  intro l q _ _ G hG V hV
  obtain ⟨n, hn⟩ := Density.exists_depth hV
  obtain ⟨H, hHG, hH, h⟩ := Density.exists_subgroup hG n
  exact ⟨H, hHG, fun x hx => hn _ ((h x hx).mono n.le_succ), hH.notVirtuallySolvable _ fun _ _ => .inl,
    hH.notVirtuallySolvable _ fun x hx => hG.faithful x (hHG hx)⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds
