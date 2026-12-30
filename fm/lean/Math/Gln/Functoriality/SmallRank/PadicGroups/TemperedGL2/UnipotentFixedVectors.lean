import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
section
open Matrix
noncomputable section
namespace GT
namespace Loc
variable {k : Type} [NormedField k]
def lo (z : k) : G2 k :=
  ⟨!![1, 0; z, 1], !![1, 0; -z, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem lo_cont : Continuous (lo : k → G2 k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lo] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lo] <;> fun_prop
theorem g2_ext {g h : G2 k} (a : g.val 0 0 = h.val 0 0) (b : g.val 0 1 = h.val 0 1)
    (c : g.val 1 0 = h.val 1 0) (d : g.val 1 1 = h.val 1 1) : g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> assumption
@[simp] theorem n_val (x : k) : (n x).val = !![1, x; 0, 1] := rfl
@[simp] theorem lo_val (x : k) : (lo x).val = !![1, 0; x, 1] := rfl
@[simp] theorem diag_val (a d : kˣ) : (diag a d).val = !![(a : k), 0; 0, (d : k)] := rfl
theorem lo_mem (S : Subgroup (G2 k)) (hS : IsOpen (S : Set (G2 k))) (hn : ∀ x, n x ∈ S) (ϖ : kˣ)
    (h1 : ‖(ϖ : k)‖ < 1) (c : k) : lo c ∈ S := by
  have o := hS.preimage (lo_cont (k := k))
  have h0 : (0 : k) ∈ (lo : k → G2 k) ⁻¹' S := by
    have : lo (0 : k) = 1 := g2_ext (by simp) (by simp) (by simp) (by simp)
    simp [this, S.one_mem]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 o 0 h0
  have small : ∀ z : k, ‖z‖ < ε → lo z ∈ S := fun z hz => hb (by simpa using hz)
  have p0 : 0 < ‖(ϖ : k)‖ := norm_pos_iff.2 ϖ.ne_zero
  let w : kˣ → G2 k := fun z => n (-(↑z⁻¹ : k)) * lo (z : k) * n (-(↑z⁻¹ : k))
  have hw : ∀ z : kˣ, ‖(z : k)‖ < ε → w z ∈ S := fun z hz =>
    S.mul_mem (S.mul_mem (hn _) (small _ hz)) (hn _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h1
  have hm' : ‖((ϖ ^ m : kˣ) : k)‖ < ε := by simpa using hm
  have hm2 : ‖((ϖ ^ m * ϖ : kˣ) : k)‖ < ε := by
    rw [Units.val_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h1.le) hm'
  have ha : diag ϖ⁻¹ ϖ ∈ S := by
    have e : w (ϖ ^ m * ϖ) = diag ϖ⁻¹ ϖ * w (ϖ ^ m) := by
      refine g2_ext ?_ ?_ ?_ ?_ <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] <;> field_simp <;> ring
    rw [eq_mul_inv_of_mul_eq e.symm]
    exact S.mul_mem (hw _ hm2) (S.inv_mem (hw _ hm'))
  have ind : ∀ (j : ℕ) (c : k), ‖c‖ * (‖(ϖ : k)‖ ^ 2) ^ j < ε → lo c ∈ S := fun j => by
    induction j with
    | zero => intro c h; exact small c (by simpa using h)
    | succ j ih =>
      intro c h
      have e : diag ϖ⁻¹ ϖ * lo c = lo (c * (ϖ : k) ^ 2) * diag ϖ⁻¹ ϖ := by
        refine g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      have := ih (c * (ϖ : k) ^ 2) (by rw [norm_mul, norm_pow, mul_assoc, ← pow_succ']; exact h)
      rw [eq_inv_mul_of_mul_eq e]
      exact S.mul_mem (S.inv_mem ha) (S.mul_mem this ha)
  have r1 : ‖(ϖ : k)‖ ^ 2 < 1 := pow_lt_one₀ p0.le h1 two_ne_zero
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < ‖c‖ + 1)) r1
  refine ind j c ?_
  rw [lt_div_iff₀ (by positivity)] at hj
  have : 0 ≤ (‖(ϖ : k)‖ ^ 2) ^ j := by positivity
  nlinarith
theorem sl_mem (S : Subgroup (G2 k)) (hS : IsOpen (S : Set (G2 k))) (hn : ∀ x, n x ∈ S) (ϖ : kˣ)
    (h1 : ‖(ϖ : k)‖ < 1) (g : G2 k) (hg : g.val.det = 1) : g ∈ S := by
  have hl := lo_mem S hS hn ϖ h1
  have big : ∀ g : G2 k, g.val.det = 1 → g.val 1 0 ≠ 0 → g ∈ S := fun g hg c => by
    rw [det_fin_two] at hg
    have e : g = n ((g.val 0 0 - 1) / g.val 1 0) * lo (g.val 1 0) * n ((g.val 1 1 - 1) / g.val 1 0) := by
      refine g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | linear_combination hg | linear_combination -hg | ring1
    rw [e]
    exact S.mul_mem (S.mul_mem (hn _) (hl _)) (hn _)
  by_cases c : g.val 1 0 = 0
  · have hd : (lo (1 : k) * g).val.det = 1 := by
      rw [Units.val_mul, det_mul, hg, mul_one]; simp [det_fin_two]
    have hne : (lo (1 : k) * g).val 1 0 ≠ 0 := by
      rw [det_fin_two, c] at hg
      have : g.val 0 0 ≠ 0 := fun h => by simp [h] at hg
      simpa [Matrix.mul_apply, Fin.sum_univ_two, c] using this
    have := S.mul_mem (S.inv_mem (hl 1)) (big _ hd hne)
    simpa using this
  · exact big g hg c
open AutomorphicComparison (Rp)
variable {ρ : Rp (G2 k)}
theorem fix_sl (hs : SymplecticTransfer.Smooth ρ.π) (hi : SymplecticTransfer.Irred ρ.π) (ϖ : kˣ) (h1 : ‖(ϖ : k)‖ < 1) (hf : ¬ NoFix ρ)
    (x : k) (y : ρ.Y) : ρ.π (n x) y = y := by
  let W : Submodule ℂ ρ.Y :=
    { carrier := {y | ∀ g : G2 k, g.val.det = 1 → ρ.π g y = y}
      add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c y h g hg => by rw [map_smul, h g hg] }
  have inv : ∀ h : G2 k, ∀ y ∈ W, ρ.π h y ∈ W := fun h y hy g hg => by
    have e : ρ.π g (ρ.π h y) = ρ.π h (ρ.π (h⁻¹ * g * h) y) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    rw [e, hy _ (by
      rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hg, mul_one, ← det_mul, ← Units.val_mul]; simp)]
  obtain ⟨y₀, h₀, ne⟩ : ∃ y₀, (∀ x, ρ.π (n x) y₀ = y₀) ∧ y₀ ≠ 0 := by
    unfold NoFix at hf; push Not at hf; exact hf
  have mem : y₀ ∈ W := fun g hg => by
    let S : Subgroup (G2 k) :=
      { carrier := {g | ρ.π g y₀ = y₀}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show ρ.π (a * b) y₀ = y₀
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          show ρ.π a⁻¹ y₀ = y₀
          conv_lhs => rw [← show ρ.π a y₀ = y₀ from ha]
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    exact sl_mem S (hs y₀) h₀ ϖ h1 g hg
  rcases hi.2 W inv with h | h
  · exact absurd ((Submodule.eq_bot_iff _).1 h _ mem) ne
  · have : y ∈ W := h ▸ Submodule.mem_top
    exact this _ (by simp [det_fin_two])
theorem fix_of_eig {ϖ : kˣ} (h1 : ‖(ϖ : k)‖ < 1) {T : G2 k} (hT : ∀ x : k, T * n x = n (x / (ϖ : k)) * T) {c : ℂ}
    (hc : c ≠ 0) {y : ρ.Y} (hy : NFix ρ y) (he : ρ.π T y = c • y) (x : k) : ρ.π (n x) y = y := by
  have step : ∀ x, ρ.π (n x) y = y → ρ.π (n (x / (ϖ : k))) y = y := fun x h => by
    have : c • ρ.π (n (x / (ϖ : k))) y = c • y := by
      rw [← map_smul, ← he, ← Module.End.mul_apply, ← map_mul, ← hT, map_mul, Module.End.mul_apply, h]
    exact smul_right_injective _ hc this
  have ind : ∀ (j : ℕ) (x : k), ‖x‖ * ‖(ϖ : k)‖ ^ j ≤ 1 → ρ.π (n x) y = y := fun j => by
    induction j with
    | zero => intro x h; exact hy x (by simpa using h)
    | succ j ih =>
      intro x h
      have := step (x * ϖ) (ih _ (by rw [norm_mul, mul_assoc, ← pow_succ']; exact h))
      rwa [mul_div_cancel_right₀ _ ϖ.ne_zero] at this
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (‖x‖ + 1)) h1
  refine ind j x ?_
  rw [lt_div_iff₀ (by positivity)] at hj
  have : 0 ≤ ‖(ϖ : k)‖ ^ j := by positivity
  nlinarith
end Loc
end GT
end
end
section
open Matrix
noncomputable section
namespace GT
namespace Loc
open AutomorphicComparison (Rp)
open scoped ComplexConjugate
variable {k : Type} [NormedField k] {ρ : Rp (G2 k)} {ι : Type} [Fintype ι]
theorem card_ne {b : ι → k} (hb : Reps b) : (Fintype.card ι : ℂ) ≠ 0 := by
  obtain ⟨i, -⟩ := (hb.2 0 (by simp)).exists
  have : Nonempty ι := ⟨i⟩
  exact_mod_cast Fintype.card_ne_zero
theorem diag_n (ϖ : kˣ) (x : k) : n x * diag ϖ 1 = diag ϖ 1 * n (x / (ϖ : k)) := by
  refine g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
theorem diag_n' (ϖ : kˣ) (x : k) : diag 1 ϖ * n x = n (x / (ϖ : k)) * diag 1 ϖ := by
  refine g2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem strict' {b : ι → k} {ϖ : kˣ} {a : ℂ} (hU : Uni ρ) (hN : NoFix ρ) (hb : Reps b) (hϖ : Unif ϖ)
    (hE : UEig ρ ϖ b a) : ‖a‖ < Fintype.card ι := by
  obtain ⟨B, inv, herm, pos⟩ := hU
  obtain ⟨y, y0, yf, ye⟩ := hE
  by_contra hge
  rw [not_lt] at hge
  have q0 := card_ne hb
  set q : ℂ := ((Fintype.card ι : ℕ) : ℂ) with hq
  set A := diag ϖ (1 : kˣ) with hA
  have e1 : a * B y y = q * B (ρ.π A y) y := by
    have : B (UOp ρ ϖ b y) y = q * B (ρ.π A y) y := by
      unfold UOp
      rw [map_sum, LinearMap.sum_apply]
      have : ∀ i, B (ρ.π (n (b i) * A) y) y = B (ρ.π A y) y := fun i => by
        rw [map_mul, Module.End.mul_apply]
        calc B (ρ.π (n (b i)) (ρ.π A y)) y = B (ρ.π (n (b i)) (ρ.π A y)) (ρ.π (n (b i)) y) := by
              rw [yf _ (hb.1 i)]
          _ = _ := inv _ _ _
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← this, ye, map_smul, LinearMap.smul_apply, smul_eq_mul]
  set c : ℂ := a / q with hc
  have c1 : 1 ≤ ‖c‖ := by
    rw [hc, norm_div, hq, Complex.norm_natCast, one_le_div (by
      have : (0 : ℝ) < ‖q‖ := norm_pos_iff.2 q0
      rwa [hq, Complex.norm_natCast] at this)]
    exact hge
  have c0 : c ≠ 0 := norm_pos_iff.1 (by linarith)
  have e2 : B (ρ.π A y) y = c * B y y := by rw [hc]; field_simp; linear_combination -e1
  set z := ρ.π A y - c • y with hz
  have hz1 : B z y = 0 := by
    rw [hz, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, e2, smul_eq_mul, sub_self]
  have hz2 : B y z = 0 := by rw [herm, hz1, map_zero]
  have e4 : B y y = B z z + c * conj c * B y y := by
    have d : ρ.π A y = z + c • y := by rw [hz]; abel
    have := inv A y y
    rw [d] at this
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ, hz1, hz2, smul_eq_mul] at this
    linear_combination -this
  have hz0 : z = 0 := by
    by_contra h
    have p1 := pos z h
    have p2 := pos y y0
    have e5 := congrArg Complex.re e4
    rw [Complex.add_re, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq] at e5
    nlinarith [mul_le_mul c1 c1 zero_le_one (norm_nonneg c)]
  have hAy : ρ.π A y = c • y := sub_eq_zero.1 hz0
  have hAi : ρ.π A⁻¹ y = c⁻¹ • y := by
    have : ρ.π A⁻¹ (ρ.π A y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [hAy, map_smul] at this
    rw [eq_inv_smul_iff₀ c0]
    exact this
  refine y0 (hN y (fix_of_eig hϖ.1 (T := A⁻¹) (fun x => ?_) (inv_ne_zero c0) yf hAi))
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← diag_n, mul_inv_cancel_right]
theorem hecke_eigenvalue_norm_le_two_sqrt {b : ι → k} {ϖ : kˣ} {a ω : ℂ} {y : ρ.Y} (hN : NoFix ρ) (hL : LocB ρ) (hb : Reps b) (hϖ : Unif ϖ)
    (y0 : y ≠ 0) (hy : NFix ρ y) (hω : ρ.π (diag ϖ ϖ) = ω • 1)
    (he : UOp ρ ϖ b y + ρ.π (diag 1 ϖ) y = a • y) : ‖a‖ ≤ 2 * √(Fintype.card ι) := by
  have q0 := card_ne hb
  have ω0 : ω ≠ 0 := by
    rintro rfl
    have : ρ.π (diag ϖ ϖ)⁻¹ (ρ.π (diag ϖ ϖ) y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [hω] at this
    simp at this
    exact y0 this.symm
  set q : ℂ := ((Fintype.card ι : ℕ) : ℂ) with hq
  set D := diag (1 : kˣ) ϖ with hD
  set y' := ρ.π D y with hy'
  have f' : NFix ρ y' := fun x hx => by
    have e : n x * D = D * n (x * ϖ) := by
      rw [hD, diag_n', mul_div_cancel_right₀ _ ϖ.ne_zero]
    rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hy]
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hϖ.1.le
  have hUy' : UOp ρ ϖ b y' = (q * ω) • y := by
    unfold UOp
    have : ∀ i, ρ.π (n (b i) * diag ϖ 1) y' = ω • y := fun i => by
      have e : n (b i) * diag ϖ 1 * D = n (b i) * diag ϖ ϖ := by
        rw [mul_assoc]; congr 1
        refine g2_ext ?_ ?_ ?_ ?_ <;> simp [hD, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hω]
      rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, hy _ (hb.1 i)]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, hq, mul_smul, Nat.cast_smul_eq_nsmul]
  have hlin : ∀ β : ℂ, UOp ρ ϖ b (β • y - y') = β • UOp ρ ϖ b y - UOp ρ ϖ b y' := fun β => by
    simp [UOp, Finset.sum_sub_distrib, Finset.smul_sum]
  have hUy : UOp ρ ϖ b y = a • y - y' := eq_sub_of_add_eq he
  have eig : ∀ β β' : ℂ, β + β' = a → β * β' = q * ω → ‖β‖ ≤ √(Fintype.card ι) := fun β β' h1 h2 => by
    refine hL ι b ϖ β hb hϖ ⟨β • y - y', fun h => ?_, fun x hx => ?_, ?_⟩
    · have hβ : β ≠ 0 := by
        rintro rfl
        exact mul_ne_zero q0 ω0 (by rw [← h2, zero_mul])
      exact y0 (hN y (fix_of_eig hϖ.1 (diag_n' ϖ) hβ hy (sub_eq_zero.1 h).symm))
    · rw [map_sub, map_smul, hy x hx, f' x hx]
    · rw [hlin, hUy, hUy', ← h1, ← h2]; module
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * (q * ω)) (n := 2) two_pos
  have b1 := eig ((a + s) / 2) ((a - s) / 2) (by ring) (by linear_combination -hs / 4)
  have b2 := eig ((a - s) / 2) ((a + s) / 2) (by ring) (by linear_combination -hs / 4)
  have : a = (a + s) / 2 + (a - s) / 2 := by ring
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)
end Loc
end GT
end
end
