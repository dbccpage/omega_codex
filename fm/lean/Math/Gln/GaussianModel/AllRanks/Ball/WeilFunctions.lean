import Gln.GaussianModel.AllRanks.Ball.PositivePotentials
import Gln.GaussianModel.AllRanks.Ball.ChainOfBalls

noncomputable section
namespace Grand.Ball
open Filter Topology Set CompactlySupportedFunctions
open Space (A L)

variable {X : Type*} [Space X] {ω σ : Meas X} {φ : CompactlySupportedFunctions (Space.n X)} {K : Set (V X)} {b : A X} {W : ℕ → C(X, ℝ)} {e : Idem X}

structure Pole (Z : Set X) (W : ℕ → C(X, ℝ)) : Prop where
  deg : ∃ C, ∀ i, Deg (W i) C
  mono : Monotone W
  stable {U} : U ∈ 𝓝ˢ Z → ∃ i, ∀ k ≥ i, ∀ x ∉ U, W k x = W i x

def cell (b : A X) (K : Set (V X)) : Set X := (tor · + pt b) '' K

theorem isCompact_cell (b : A X) (c : IsCompact K) : IsCompact (cell b K) := c.image (by fun_prop)
theorem Pole.mem {Z} (p : Pole Z W) (i) : W i ∈ D X := (p.deg.choose_spec i).1

theorem exists_poles (b : A X) (m : K ∈ 𝓝 0) {ε} (e : 0 < ε) : ∃ W W', Pole (cell 0 K) W ∧ Pole (cell b K) W' ∧
    ∀ h ∈ D X, ∀ s t, (∀ u ∈ K, s ≤ h (tor u)) → (∀ u ∈ K, h (tor u + pt b) ≤ t) → ∀ᶠ i in atTop, s - t - ε * ‖h‖ ≤ Δ h (W i - W' i) := by
  obtain ⟨W, W', p, p', k⟩ := L.poles b m ε e
  have of {Z : Set X} {W} (p : IsPole L.D L.Δ Z W) : Pole Z W :=
    ⟨p.bound.imp fun C l i => ⟨(isPot_laplacian_of_mem_domain (p.mem i)).mem, (isPot_laplacian_of_mem_domain (p.mem i)).eq ▸ l i⟩, p.mono, p.stable⟩
  simp only [shift_eq, zero_eq, add_zero, add_comm b, pt_add, pt_tor] at p p' k
  refine ⟨W, W', by simpa [cell] using of p, of p', fun h d s t a c => ?_⟩
  obtain rfl | n := eq_or_ne h 0
  · exact .of_forall fun _ => by simpa using (a 0 (mem_of_mem_nhds m)).trans (c 0 (mem_of_mem_nhds m))
  have pos := norm_pos_iff.2 n
  filter_upwards [k (‖h‖⁻¹ • h) (norm_smul_inv_norm (𝕜 := ℝ) n).le (‖h‖⁻¹ * s) (‖h‖⁻¹ * t) (fun u i => mul_le_mul_of_nonneg_left (a u i) (by positivity))
    fun u i => mul_le_mul_of_nonneg_left (c u i) (by positivity)] with i l
  rw [map_smul, isPot d _ (sub_mem (p.mem i) (p'.mem i)), smul_eq_mul, le_inv_mul_iff₀ pos] at l
  exact le_of_eq_of_le (by field_simp) l

theorem exists_cell (c : IsCompact K) {U : Set X} (m : U ∈ 𝓝 far) : ∃ b, ∀ u ∈ K, tor u + pt b ∈ U :=
  denseRange_pt.mem_nhds <| c.eventually_forall_of_forall_eventually (x₀ := (far : X)) (P := fun x u => tor u + x ∈ U) fun u _ =>
    (continuous_tor_add continuous_snd continuous_fst).tendsto' (far, u) far (add_far _) m

theorem cell_subset (n : e ≠ ⊥) : cell b K ⊆ (range (e.1 + ·))ᶜ := by
  rintro _ ⟨u, -, rfl⟩ ⟨x, k⟩; exact Idem.add_ne_pt n x (L.tor u + b) (k.trans (pt_add ..).symm)

theorem Pole.ball (p : Pole (cell b K) W) (n : e ≠ ⊥) : ∃ w ∈ D X, ∀ᶠ i in atTop, T e.1 (W i) = w :=
  let ⟨i, k⟩ := p.stable ((isClosed_range_add e.1).isOpen_compl.mem_nhdsSet.2 (cell_subset n))
  ⟨T e.1 (W i), T_mem _ (p.mem i), eventually_atTop.2 ⟨i, fun j l => ContinuousMap.ext fun x => k j l _ fun h => h ⟨x, rfl⟩⟩⟩

def Tame (ω : Meas X) : Prop := ∀ ⦃φ K b W⦄, Nonneg φ → IsCompact K → Pole (cell b K) W → ∃ C, ∀ᶠ i in atTop, ‖conv (avg φ ⊚ ω) (W i)‖ ≤ C

theorem tame_ball (n : e ≠ ⊥) : Tame (dirac e.1) := fun φ _ _ _ _ _ p =>
  let ⟨w, _, k⟩ := p.ball n; ⟨‖conv (avg φ) w‖, k.mono fun i k => by simp [conv_mul, k]⟩

theorem Tame.len_le (k : Tame ω) (p : φ.Nonneg) (z : φ 0 ≠ 0) (m : K ∈ 𝓝 0) (b : A X) (t : ℝ) :
    ∃ C, ∀ ρ, ‖ρ‖ ≤ 2 → Good (ω ⊚ ρ) → (∀ u ∈ K, P (ω ⊚ ρ) φ (tor u + pt b) ≤ t) → len (ω ⊚ ρ) ≤ C := by
  obtain ⟨c, pos, lo⟩ := exists_len_le p z
  obtain ⟨C, pos', hi⟩ := exists_le_len φ
  obtain ⟨K', m, s, cK⟩ := local_compact_nhds (inter_mem m lo)
  obtain ⟨W, W', w, w', l⟩ := exists_poles b m (ε := c / 2 / C) (by positivity)
  obtain ⟨B, a⟩ := k p cK w
  obtain ⟨B', a'⟩ := k p cK w'
  refine ⟨(t + 2 * (B + B')) / (c / 2), fun ρ n g small => ?_⟩
  obtain ⟨i, l, a, a'⟩ := ((l _ (potential_mem_domain (g.linked φ)) _ t (fun u i => (s i).2 _ g) fun u i => small u (s i).1).and (a.and a')).exists
  rw [laplacian_potential (g.linked φ), ← P_def, ← mul_mul, mul_apply, conv_swap, map_sub (conv _)] at l
  have := le_of_abs_le (ρ.le_of_opNorm_le_of_le n (norm_sub_le_of_le a a'))
  have h := mul_le_mul_of_nonneg_left (hi _ g) (a := c / 2 / C) (by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ pos'.ne'] at h
  rw [le_div_iff₀ (half_pos pos)]; linarith

theorem exists_polar (r : σ ∈ Ran X) {Z U : Set X} (k : ∀ ε > 0, ∃ g ∈ (L (X := X)).D, ‖L.Δ g‖ ≤ ε ∧ (∀ x ∈ Z, 1 ≤ g x) ∧ ∀ x ∉ U, g x ≤ 0) {ε} (e : 0 < ε) :
    ∃ g : C(X, ℝ), σ g < ε ∧ (∀ x, g x ∈ Icc 0 1) ∧ (∀ x ∈ Z, g x = 1) ∧ ∀ x ∉ U, g x = 0 := by
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt e (4 * ‖pot σ‖)
  obtain ⟨g, d, l, o, z⟩ := k δ pos
  rw [← (isPot_laplacian_of_mem_domain d).eq] at l
  have a := deg_cut (isPot_laplacian_of_mem_domain d).mem 0
  have b := deg_cut (isPot_laplacian_of_mem_domain d).mem 1
  have c : Deg ((g - (0 : ℝ) • 1) ⊔ 0 - (g - (1 : ℝ) • 1) ⊔ 0) (4 * δ) := ⟨sub_mem a.1 b.1, by rw [map_sub]; exact (norm_sub_le ..).trans (by linarith [a.2, b.2])⟩
  refine ⟨_, (laplacian_apply_potential r c.1).symm.trans_lt ((le_of_abs_le (c.bound _)).trans_lt (by linarith)), fun x => ?_, fun x i => ?_, fun x i => ?_⟩
  · simp; grind
  · have := o x i; simp; grind
  · have := z x i; simp; grind

theorem eq_far_of_linked (q : Pos ω) (o : ω 1 = 1) (k : dirac far - ω ∈ Linked X) : ω = dirac far := by
  have key {h : C(X, ℝ)} (big : 0 < h far) : 0 ≤ ω h := conv_zero ω h ▸ nonneg_of_avg fun φ p => le_of_forall_pos_le_add fun ε e => by
    obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt e ‖h‖
    obtain ⟨g, l, i, a, z⟩ := exists_polar (k φ) (Z := {far}) (U := {x | 0 ≤ h x})
      (fun ε e => by simpa [far] using L.polar_inf ((h.continuous.tendsto far).eventually_const_le big) ε e) pos
    have := (p.avg.mul q).mono (g := ‖h‖ • (g - 1)) (h := h) fun x => (em (0 ≤ h x)).elim
      (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg h) (sub_nonpos.2 (i x).2)).trans fun n => by simpa [z x n] using (abs_le.1 (abs_le_norm h x)).1
    simp [T_far, a far rfl, o] at l this; nlinarith [norm_nonneg h]
  have le (h : C(X, ℝ)) : h far ≤ ω h := le_of_forall_lt_imp_le_of_dense fun t l => by simpa [o] using key (h := h - t • 1) (by simpa)
  ext h; exact le_antisymm (by simpa using le (-h)) (le h)

theorem not_linked_zero : ∃ χ : C(X, ℝ), χ far = 0 ∧ ∀ ω, Pos ω → ω χ < 1 → dirac 0 - ω ∉ Linked X := by
  obtain ⟨K, m, K', c, k⟩ := (L (X := X)).polar_tor
  simp only [shift_eq, zero_eq, add_zero, pt_tor] at k
  obtain ⟨φ, p, -, one, s⟩ := exists_small m
  obtain ⟨h, -, i, z, o⟩ := exists_bump (c.image continuous_tor).isClosed (isClosed_singleton (x := (far : X)))
    (disjoint_singleton_right.2 fun ⟨u, _, e⟩ => Idem.add_pt_ne (e := ⊥) bot_ne_top (L.tor u) ((zero_add _).trans e))
  refine ⟨conv (avg φ) (1 - h), by rw [conv_far]; simp [o far rfl], fun ω q lt r => ?_⟩
  obtain ⟨g, l, j, a, b⟩ := exists_polar (r φ) (Z := tor '' K) (U := {x | h x = 0}) (fun ε e => by simpa using k _ z ε e) (sub_pos.2 lt)
  have le := (p.avg.mul q).mono (g := g) (h := 1 - h) fun x => (em (h x = 0)).elim (fun e => by simpa [e] using (j x).2) fun e => by simpa [b x e] using (i x).2
  have := avg_eq_zero (φ := φ) (h := g - 1) fun u z => by simp [a _ ⟨u, s u z, rfl⟩]
  rw [conv_swap] at l
  simp [avg_one, one] at l le this; linarith

end Grand.Ball
