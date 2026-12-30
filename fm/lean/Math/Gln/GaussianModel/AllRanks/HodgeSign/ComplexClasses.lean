import Gln.GaussianModel.AllRanks.HodgeSign.BoundedCombinations

namespace Grand.HodgeSignConclusion

open Limit Pointwise Filter ComplexConjugate

variable {n k : ℕ} {P : Type} [Classes n P] {H H' D D' : P → ℝ} {y : Class P}

def gen (H : P → ℝ) : Set (Class P) := cls '' {u | Dominates H u}

theorem gen_mono (h : IsConvex fun p => H' p - H p) : gen H ⊆ gen H' := Set.image_mono fun _ d => Dominates.mono d h

theorem gen_pow_mono (h : IsConvex fun p => H' p - H p) (k : ℕ) : gen H ^ k ⊆ gen H' ^ k := Set.pow_subset_pow_left (gen_mono h)

theorem exists_of_mem_gen_pow (h : y ∈ gen H ^ k) : ∃ v : Fin k → P → ℝ, (∀ j, Dominates H (v j)) ∧ y = ∏ j, cls (v j) := by
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 h
  choose v a b using hf
  exact ⟨v, a, by simp only [b]⟩

theorem star_of_mem_gen_pow (h : y ∈ gen H ^ k) : star y = y := by
  obtain ⟨v, -, rfl⟩ := exists_of_mem_gen_pow h
  simp only [star_prod, star_cl]

noncomputable def deg (H D : P → ℝ) : ℝ := (num (cls D * cls H ^ (2 * n - 1))).re

theorem deg_smul (h : Tame D) (c : ℝ) : deg H (fun p => c * D p) = c * deg H D := by
  rw [deg, cl_smul h, smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul, deg]

theorem deg_mono (h : Dominates H D) (h' : Dominates H' D') (l : ∀ p, D p ≤ D' p) : deg H D ≤ deg H D' := by
  have t := tame_of_dominates (h'.sub h)
  have := Classes.nonneg (H := fun _ : Fin (2 * n - 1) => H) t (fun p => sub_nonneg.2 (l p)) fun _ => h.convex
  rwa [← cl_eq t, ← cl_eq (tame_of_dominates h.convex.dominates), cl_sub (tame_of_dominates h') (tame_of_dominates h), Fin.prod_const, sub_mul,
    map_sub, Complex.sub_re, sub_nonneg] at this

def terms (H : P → ℝ) (γ : ℝ) : Set (Class P) :=
  {x | ∃ (α : ℝ) (D : P → ℝ), ∃ y ∈ gen H ^ n, |α| ≤ 1 ∧ (∀ p, 0 ≤ D p) ∧ Dominates H D ∧ α ^ 2 * deg H D ≤ γ ∧ x = (α : ℂ) • (cls D * y)}

noncomputable def part (l : ℂ) : Class P →+ Class P := .mk' (fun x => (l / 2) • x + (conj l / 2) • star x) fun x y => by rw [star_add]; module

theorem part_smul (l β : ℂ) (h : star y = y) : part l (β • y) = ((l * β).re : ℂ) • y := by
  rw [part, AddMonoidHom.mk'_apply, star_smul, h, Complex.re_eq_add_conj, map_mul, Complex.star_def]
  module

theorem norm_part_le {l : ℂ} (h : ‖l‖ = 1) (x : Class P) : ‖part l x‖ ≤ 2 * ‖x‖ := by
  have key {c : ℂ} (hc : ‖c‖ ≤ 1) (x : Class P) : ‖c • x‖ ≤ ‖x‖ :=
    (Classes.norm_smul_le c x).trans (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (norm_nonneg _) hc (by positivity)))
  exact (norm_add_le_of_le (key (by norm_num [h]) _) (key (by norm_num [h]) _)).trans (by rw [norm_star, two_mul])

theorem part_sq (x : Class P) : part 1 x ^ 2 + part Complex.I x ^ 2 = x * star x := by
  simp only [part, AddMonoidHom.mk'_apply, sq, add_mul, mul_add, smul_mul_smul_comm, mul_comm (star x) x, map_one, Complex.conj_I]
  have := Complex.I_mul_I
  match_scalars <;> grind

variable (P) in
theorem sign_comb : ∃ c : ℕ, ∀ (H : P → ℝ) (x y : Class P) (N M γ : ℝ), 2 ≤ N → N ≤ M → M⁻¹ ≤ γ → IsConvex H → SizeLE H M →
    Comb N (gen H ^ n) x → Comb N (terms H γ) y → M ^ c * ‖cls H * x - y‖ ≤ 1 → -(N ^ c * γ) ≤ (-1) ^ n * (num (x * star x)).re := by
  obtain ⟨c, hc⟩ := Classes.sign P
  refine ⟨c + 3, ?_⟩
  rintro H x y N M γ hN hM hγ hH sH ⟨B, _, β, x', cB, hβ, hx, ex⟩ ⟨A, _, β', y', cA, hβ', hy, ey⟩ small
  choose α D y'' hy hα hD dD cost ey' using hy
  choose v dv ev using fun b => exists_of_mem_gen_pow (hx b)
  choose u du eu using fun a => exists_of_mem_gen_pow (hy a)
  have M0 : 0 < M := by linarith
  have γ0 : 0 < γ := (inv_pos.2 M0).trans_le hγ
  have e {u : P → ℝ} (h : Dominates H u) := (cl_eq (tame_of_dominates h)).symm
  have key (l : ℂ) (hl : ‖l‖ = 1) : -(N ^ c * (N ^ 2 * γ)) ≤ (-1) ^ n * (num (part l x ^ 2)).re := by
    have re {b : ℂ} (h : ‖b‖ ≤ N) : |(l * b).re| ≤ N := (Complex.abs_re_le_norm _).trans (by simpa [hl])
    refine hc A B H (fun a => (l * β' a).re * α a) D u (fun b => (l * β b).re) v _ N M _ hN cA cB hM
      (hγ.trans (le_mul_of_one_le_left γ0.le (by nlinarith))) hH sH (fun a => ?_) (fun b => (re (hβ b)).trans hM) hD dD du dv (fun a => ?_) ?_ ?_
    · grw [abs_mul, hα a, re (hβ' a)]; linarith
    · rw [e (dD a), e hH.dominates, mul_pow, mul_assoc, ← deg]
      grw [cost a, ← sq_abs, re (hβ' a)]
    · simp only [ex, map_sum, part_smul _ _ (star_of_mem_gen_pow (hx _)), e (dv _ _), ← ev]
    · have s (a) : star (y' a) = y' a := by rw [ey', star_smul, star_mul', star_cl, star_of_mem_gen_pow (hy a), Complex.star_def, Complex.conj_ofReal]
      convert (norm_part_le hl (cls H * x - y)).trans (c := (M ^ c)⁻¹) ?_ using 2
      · simp only [map_sub, ey, map_sum, part_smul _ _ (s _), e (du _ _), e (dD _), e hH.dominates, ← eu, Complex.ofReal_mul, mul_smul, ← ey']
        simp only [part, AddMonoidHom.mk'_apply, star_mul', star_cl, mul_add, mul_smul_comm]
      · rw [← one_div, le_div_iff₀' (by positivity), ← mul_assoc]
        grw [← small, pow_add, ← le_self_pow₀ (n := 3) (by linarith) (by simp)]
        gcongr; linarith
  rw [← part_sq, map_add, Complex.add_re]
  have : 0 ≤ N ^ c * (N ^ 2 * γ) * (N - 2) := mul_nonneg (by positivity) (by linarith)
  linear_combination key 1 (by simp) + key Complex.I (by simp) + this

abbrev nat (i : ℕ) : ℝ := i

theorem eventually_small {E : Type} [SeminormedAddCommGroup E] {f : ℕ → E} {b : ℕ → ℝ} (h : Negligible nat f) (hb : Bounded nat b) :
    ∀ᶠ i in atTop, b i * ‖f i‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := h.exists_mul_le (Bounded.self.big.mul hb)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with i hi
  nlinarith [hM i, le_big (nat i), big_pos (nat i)]

variable (P) in
theorem sign_within : ∃ c : ℕ, ∀ {H : ℕ → P → ℝ} {X : ℕ → Class P} {N γ : ℕ → ℝ}, (∀ i, IsConvex (H i)) → Sized nat H → Bounded nat X →
    Bounded nat N → (∀ i, 2 ≤ N i) → (Bounded nat fun i => (γ i)⁻¹) → (∀ i, 0 < γ i) → Within nat N (fun i => gen (H i) ^ n) X →
    (Within nat N (fun i => terms (H i) (γ i)) fun i => cls (H i) * X i) → ∀ᶠ i in atTop, -((N i ^ c + 1) * γ i) ≤ (-1) ^ n * (num (X i * star (X i))).re := by
  refine (sign_comb P).imp fun c hc H X N γ hH sH bX bN hN bγ hγ ⟨X', hX, eX⟩ ⟨Y, hY, eY⟩ => ?_
  obtain ⟨M, bM, hM⟩ := thin_majorant_iff.1 sH
  have bH := (Std.reg (𝓢 := thin nat all fun _ => majorant) ⟨hH, sH, sH⟩).mild.bounded
  have e1 : Negligible nat fun i => cls (H i) * X' i - Y i := (eY.sub (bH.mul_negligible eX)).congr fun i => by ring
  have e2 : Negligible nat fun i => X i * star (X i) - X' i * star (X' i) :=
    ((eX.mul_bounded (g := fun i => star (X i)) (bX.mono (by simp))).add
      ((bX.sub eX.bounded).mul_negligible (eX.mono fun i => (norm_star _).le))).congr fun i => by rw [star_sub]; ring
  filter_upwards [eventually_small e1 ((bM.max (bN.max bγ)).pow c), eventually_small (negligible_num e2) bγ] with i a b
  have h1 := hc (H i) _ _ (N i) (max (M i) (max (N i) (γ i)⁻¹)) (γ i) (hN i) (by simp) (inv_le_of_inv_le₀ (hγ i) (by simp)) (hH i)
    ((hM i).mono (by simp)) (hX i) (hY i) a
  rw [inv_mul_le_one₀ (hγ i)] at b
  have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans b)
  rw [map_sub, Complex.sub_re] at h2
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at h1 ⊢ <;> linarith [h2.1, h2.2]

end Grand.HodgeSignConclusion
