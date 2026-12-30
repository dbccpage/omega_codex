import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Iwahori
import Mathlib.Analysis.SpecificLimits.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι}

theorem Root.pairing_lt {α β : C.Root} (ne : (2 : ℤ) • α.wt ≠ (α.wt ⬝ᵥ β.co) • β.wt) : α.wt ⬝ᵥ β.co * β.wt ⬝ᵥ α.co < 4 := by
  let B (μ ν : ι → ℤ) := ∑ γ : C.Root, μ ⬝ᵥ γ.co * ν ⬝ᵥ γ.co
  have pos {μ} (ne : μ ≠ 0) : 0 < B μ μ := have ⟨i, h⟩ := Function.ne_iff.1 ne
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨C.simple i, by simpa using h⟩
  have lin (a b : ℤ) (μ ν κ) : B (a • μ - b • ν) κ = a * B μ κ - b * B ν κ := by simp [B, sub_mul, Finset.mul_sum, mul_assoc]
  have comm (μ ν) : B μ ν = B ν μ := by simp [B, mul_comm]
  have refl (μ) (α : C.Root) : 2 * B μ α.wt = μ ⬝ᵥ α.co * B α.wt α.wt := by
    have : B (α.refl.wt μ) α.wt = -B μ α.wt := .trans (Fintype.sum_bijective _ (MulAction.bijective α.refl) _ _ (by simp [Weyl.dot_co, show α.refl.wt α.wt = -α.wt by simp [Root.refl_wt, two_smul]])) (Finset.sum_neg_distrib _)
    have e := lin 1 (μ ⬝ᵥ α.co) μ α.wt α.wt
    rw [one_smul, ← Root.refl_wt] at e; omega
  have := pos (sub_ne_zero.2 ne)
  rw [lin, comm α.wt, comm β.wt, lin, lin, refl α.wt β, sub_self] at this
  exact lt_of_mul_lt_mul_right (by linear_combination this - α.wt ⬝ᵥ β.co * refl β.wt α) (pos α.wt_ne_zero).le

theorem Root.ne_two_smul (α β : C.Root) : α.wt ≠ (2 : ℤ) • β.wt := fun e => by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  replace e : C.A i = (2 : ℤ) • (w⁻¹ • β).wt := by simpa using congr(w⁻¹.wt $e)
  obtain ⟨c, -, f⟩ := Root.Pos.mem_cone (α := w⁻¹ • β) (by simpa [e, Root.Pos] using C.A_reg_pos i)
  have := congr_fun (eq_zero_of_vecMul_eq_zero C.finite.det_pos.ne' (v := Pi.single i 1 - (2 : ℤ) • c)
    (by rw [sub_vecMul, smul_vecMul, ← f, ← e, single_one_vecMul]; exact sub_self _)) i
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this; omega

theorem Node.pairing_lt (h : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) {s s' : C.Node} (ne : s ≠ s') : s.aff.root.wt ⬝ᵥ s'.aff.root.co * s'.aff.root.wt ⬝ᵥ s.aff.root.co < 4 := by
  have key {θ β : C.Root} (h : θ.IsHighest) (p : β.Pos) (ne : β ≠ θ) : β.wt ⬝ᵥ θ.co * θ.wt ⬝ᵥ β.co < 4 := by
    obtain e | e : β.wt ⬝ᵥ θ.co = 0 ∨ β.wt ⬝ᵥ θ.co = 1 := by have := h.nonneg p; have := h.le_one ne; omega
    exacts [by simp [e], Root.pairing_lt (by simpa [e] using (θ.ne_two_smul β).symm)]
  have simple (i) {θ : C.Root} (t : θ.IsHighest) := key t (C.simple_pos i) <| by
    rintro rfl
    obtain ⟨j, ne, z⟩ := h i
    exact z ((C.finite.zero_comm i j).2 ((C.finite.offDiag_nonpos j i ne).antisymm (by simpa using t.nonneg (C.simple_pos j))))
  obtain i | ⟨θ, p⟩ := s <;> obtain j | ⟨η, q⟩ := s'
  · refine Root.pairing_lt fun e => ?_
    have : 2 * C.A i ⬝ᵥ C.reg = C.A i j * C.A j ⬝ᵥ C.reg := by simpa [aff] using congr($e ⬝ᵥ C.reg)
    nlinarith [C.A_reg_pos i, C.A_reg_pos j, C.finite.offDiag_nonpos i j (by simpa using ne)]
  · simpa [aff] using simple i q
  · simpa [aff, mul_comm] using simple j p
  · simpa [aff] using key q p.pos (by simpa using ne)

theorem Node.exists_facet (h : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) (s s' : C.Node) :
    ∃ y, s.aff.eval y = 0 ∧ s'.aff.eval y = 0 ∧ ∀ a : C.AffRoot, a.Pos → 0 ≤ a.eval y := by
  let P (y) := ∀ a : C.AffRoot, a.Pos → 0 ≤ a.eval y
  have start : P s.point := fun a p => (eq_or_ne a s.aff).elim (· ▸ s.eval_point.ge) fun ne => (s.eval_pos.2 ⟨p, ne⟩).le
  obtain rfl | ne := eq_or_ne s s'
  · exact ⟨_, s.eval_point, s.eval_point, start⟩
  have lt := Int.cast_strictMono (R := ℝ) (pairing_lt h ne)
  let m (a : C.AffRoot) (s : C.Node) : ℝ := (a.root.wt ⬝ᵥ s.aff.root.co : ℤ)
  let y (b c : ℝ) := s.point + b • Cartan.point s.aff.root.co + c • Cartan.point s'.aff.root.co
  have val (a : C.AffRoot) (b c) : a.eval (y b c) = a.eval s.point - b * m a s - c * m a s' := by simp [y, m, AffRoot.eval]; ring
  have two (s : C.Node) : m s.aff s = 2 := by simp [m]
  have proj (s : C.Node) {x z} (p : P x) (e : ∀ a : C.AffRoot, a.eval z = a.eval x - m a s * s.aff.eval x / 2) : P z := fun a q => by
    obtain rfl | ne := eq_or_ne a s.aff
    · simp [e, two]
    have : (s.refl • a).eval x = a.eval x - m a s * s.aff.eval x := by rw [AffRoot.eval, AffRoot.refl_level]; simp [AffRoot.eval, m, Root.refl_wt]; simp only [zsmul_eq_mul]; ring
    linarith [e a, p a q, p _ (s.smul_pos a q ne)]
  set r := m s.aff s' * m s'.aff s / 4
  have r₁ : r < 1 := by push_cast at lt; simp only [r, m]; linarith
  have r₀ : 0 ≤ r := div_nonneg (by
    simp only [m]; norm_cast
    have := Root.pairing_pos (α := s.aff.root) (β := s'.aff.root); have := Root.pairing_pos (α := s'.aff.root) (β := s.aff.root)
    exact mul_nonneg_iff.2 (by omega)) zero_le_four
  obtain ⟨c, e⟩ : ∃ c, s'.aff.eval s.point = 2 * (1 - r) * c := (mul_ne_zero two_ne_zero (sub_pos.2 r₁).ne').isUnit.dvd
  let z (x : ℝ) := y (-(m s.aff s' / 2 * (c * (1 - x)))) (c * (1 - x))
  have all (n : ℕ) : P (z (r ^ n)) := by
    induction n with
    | zero => simpa [z, y]
    | succ n ih =>
      refine proj s (proj s' (z := y (-(m s.aff s' / 2 * (c * (1 - r ^ n)))) (c * (1 - r ^ n * r))) ih fun a => ?_) fun a => ?_ <;>
        simp only [z, val, two, e, s.eval_point, pow_succ] <;> generalize r ^ n = x <;> simp only [r] <;> ring
  refine ⟨z 0, by simp only [z, val, two, s.eval_point]; ring, by simp only [z, val, two, e, r]; ring, fun a p => ?_⟩
  exact ge_of_tendsto' (((show Continuous fun x => a.eval (z x) by simp only [z, val]; fun_prop).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one r₀ r₁)) (all · a p)

end ArthurParameters.Cartan
