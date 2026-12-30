import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

open Classical in
def rotateClusterAbout {I : Type} (A : Set I) (a : I → ℂ) (w : ℂ) (θ : ℝ) : I → ℂ :=
  fun i => if i ∈ A then w + Complex.exp (θ * Complex.I) * (a i - w) else a i

theorem rotateClusterAbout_injective {I : Type} {A : Set I} (a : PlaneConfiguration I) {w : ℂ} (h : ∀ i ∈ A, ∀ j ∉ A, ‖a.1 i - w‖ < ‖a.1 j - w‖)
    (θ : ℝ) : Function.Injective (rotateClusterAbout A a.1 w θ) := by
  have k : ∀ i ∈ A, ∀ j ∉ A, w + Complex.exp (θ * Complex.I) * (a.1 i - w) ≠ a.1 j := fun i hi j hj e => by
    have := h i hi j hj
    rw [← e] at this
    simp at this
  intro i j e
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [rotateClusterAbout, hi, hj, if_true, if_false] at e
  · exact a.2 (by simpa using e)
  · exact (k i hi j hj e).elim
  · exact (k j hj i hi e.symm).elim
  · exact a.2 e

theorem lx_lt_lx_iff_re_lt {z w : ℂ} (a : z.im = 0) (b : w.im = 0) : lx z < lx w ↔ z.re < w.re := by
  simp [lx, Prod.Lex.toLex_lt_toLex, a, b]

theorem br_halfRotation_eq_braidOfConfPair (braidSecondLemma : BrS) {I : Type} {n : ℕ} (e : I ≃ Fin (n + 1)) (A : Set I) (x : ℝ) {c c' : PlaneConfiguration I}
    (δ : Path c c') (hc : ∀ i, (c.1 i).im = 0)
    (h : ∀ i ∈ A, ∀ j ∉ A, ((c.1 i).re - x) ^ 2 < ((c.1 j).re - x) ^ 2)
    (hδ : ∀ s, (δ s).1 = rotateClusterAbout A c.1 x (Real.pi * s)) : br e (discretePathClass δ) = braidOfConfPair e c c' := by
  refine braidSecondLemma I n e c c' δ fun s i j hl => ?_
  rw [lx_lt_lx_iff_re_lt (hc i) (hc j)] at hl
  rw [hδ]
  have s0 : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le s.2.1) (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
  generalize Real.pi * s = θ at s0
  have s1 := Real.sin_sq_add_cos_sq θ
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp only [rotateClusterAbout, hi, hj, if_true, if_false, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hc,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> intro k
  · have : Real.cos θ * ((c.1 j).re - (c.1 i).re) = 0 := by linarith
    have c0 := (mul_eq_zero.1 this).resolve_right (sub_pos.2 hl).ne'
    have : Real.sin θ = 1 := by rw [c0] at s1; nlinarith
    rw [this]; linarith
  · have := h i hi j hj
    rw [← k] at this
    nlinarith [mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg ((c.1 i).re - x))]
  · have := h j hj i hi
    rw [k] at this
    nlinarith [mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg ((c.1 j).re - x))]
  · exact (hl.ne k).elim

theorem braidSixthLemma_of_premises (braidSecondLemma : BrS) (hPosV : PosV) (_ : BraidGroupFact2) (_ : Hol) (hRk : BraidGroupFact1) (_ : Pos) (_ : BraidPermutationStatement)
    (_ : HomotopyStatement) : BrT := by
  rintro I n k d e a γ hk ha ⟨z, r, h1, h2, h3⟩
  set A : Set I := {i | k ≤ (rk e a i).1 ∧ (rk e a i).1 ≤ k + d} with hA
  have nq : ∀ (w : ℂ) i j, ‖a.1 i - w‖ < ‖a.1 j - w‖ ↔
      ((a.1 i).re - w.re) ^ 2 < ((a.1 j).re - w.re) ^ 2 := fun w i j => by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, ha, sq]
  have hv := fun i hi j hj => (nq z i j).1 ((h1 i hi).trans (h2 j hj))
  let w : ℝ → ℂ := fun t => z - (t * z.im : ℝ) * Complex.I
  have w1 : w 1 = z.re := Complex.ext (by simp [w]) (by simp [w])
  let F : C(ℝ × ℝ, PlaneConfiguration I) := ⟨fun p => ⟨rotateClusterAbout A a.1 (w p.1) p.2, rotateClusterAbout_injective a (fun i hi j hj =>
    (nq _ i j).2 (by simpa [w] using hv i hi j hj)) _⟩, Continuous.subtype_mk (continuous_pi fun i => by
      by_cases hi : i ∈ A <;> simp only [rotateClusterAbout, hi, if_true, if_false, w] <;> fun_prop) _⟩
  have F0 : ∀ t, F (t, 0) = a := fun t => Subtype.ext (funext fun i => by simp [F, rotateClusterAbout])
  have F2 : ∀ t, F (t, 2 * Real.pi) = a := fun t => Subtype.ext (funext fun i => by simp [F, rotateClusterAbout])
  let b := F (1, Real.pi)
  have hb : ∀ i, b.1 i = if i ∈ A then 2 * z.re - a.1 i else a.1 i := fun i => by
    by_cases hi : i ∈ A <;> simp [b, F, rotateClusterAbout, hi, w1]; ring
  have bi : ∀ i, (b.1 i).im = 0 := fun i => by rw [hb]; split_ifs <;> simp [ha]
  let p : Path a b := ⟨⟨fun s => F (1, Real.pi * s), by fun_prop⟩, by simp [F0], by simp [b]⟩
  let q : Path b a := ⟨⟨fun s => F (1, Real.pi + Real.pi * s), by fun_prop⟩, by simp [b],
    by simp [← two_mul, F2]⟩
  have e1 : discretePathClass q * discretePathClass p = discretePathClass γ := by
    let γ' : Path a a := ⟨⟨fun s => F (1, 2 * Real.pi * s), by fun_prop⟩, by simp [F0], by simp [F2]⟩
    have s1 := discretePathClass_square_comm₂ (F.comp ⟨fun v => (v.1, 2 * Real.pi * v.2), by fun_prop⟩) γ (Path.refl a)
      (Path.refl a) γ' fun s => ⟨Subtype.ext (funext fun i => by
        by_cases hi : i ∈ A
        · rw [(h3 s).1 i hi]; simp [F, rotateClusterAbout, hi, w, mul_right_comm]
        · rw [(h3 s).2 i hi]; simp [F, rotateClusterAbout, hi]), by simp [F2], by simp [F0], rfl⟩
    have s2 := discretePathClass_square_comm₂ (F.comp ⟨fun v => (1, Real.pi * v.1 + Real.pi * v.1 * v.2), by fun_prop⟩)
      (Path.refl a) γ' p q fun s => ⟨by simp [F0], by simp [γ', two_mul, add_mul], by simp [p], by simp [q]⟩
    simp only [discretePathClass_refl₄, mul_one, one_mul] at s1 s2
    rw [s2, s1]
  let u0 : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : k ≤ i.1 ∧ i.1 ≤ k + d then ⟨2 * k + d - i.1, by omega⟩ else i
  have uv : ∀ i, (u0 i).1 = if k ≤ i.1 ∧ i.1 ≤ k + d then 2 * k + d - i.1 else i.1 := fun i => by
    simp only [u0]; split_ifs <;> rfl
  have inv : Function.Involutive u0 := fun i => Fin.ext (by simp only [uv]; split_ifs <;> omega)
  have ra : ∀ i j, (rk e a i).1 < (rk e a j).1 ↔ (a.1 i).re < (a.1 j).re := fun i j =>
    ((hRk I _ e a).1 i j).trans (lx_lt_lx_iff_re_lt (ha i) (ha j))
  have rb : (rk e a).trans inv.toPerm = rk e b := (hRk I _ e b).2 _ fun i j => by
    rw [lx_lt_lx_iff_re_lt (bi i) (bi j), hb, hb]
    show (u0 _).1 < (u0 _).1 ↔ _
    rw [uv, uv]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [if_pos hi, if_pos hj, if_pos (show _ ∧ _ from hi), if_pos (show _ ∧ _ from hj)]
      have := hi.2; have := hj.2
      refine Iff.trans (by omega) ((ra j i).trans (by simp))
    · rw [if_pos hi, if_neg hj, if_pos (show _ ∧ _ from hi), if_neg (show ¬ (_ ∧ _) from hj)]
      have := hi.1; have := hi.2; have := not_and_or.1 hj; have := hv i hi j hj
      refine Iff.trans (by omega) ((ra i j).trans ?_)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat]
      constructor <;> intro <;> nlinarith
    · rw [if_neg hi, if_pos hj, if_neg (show ¬ (_ ∧ _) from hi), if_pos (show _ ∧ _ from hj)]
      have := hj.1; have := hj.2; have := not_and_or.1 hi; have := hv j hj i hi
      refine Iff.trans (by omega) ((ra i j).trans ?_)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat]
      constructor <;> intro <;> nlinarith
    · rw [if_neg hi, if_neg hj, if_neg (show ¬ (_ ∧ _) from hi), if_neg (show ¬ (_ ∧ _) from hj)]; exact ra i j
  rw [← e1, map_mul, br_halfRotation_eq_braidOfConfPair braidSecondLemma e A z.re p ha hv fun s => by rw [← w1]; rfl,
    br_halfRotation_eq_braidOfConfPair braidSecondLemma e A z.re q bi (fun i hi j hj => by
      have := hv i hi j hj
      rw [hb, hb, if_pos hi, if_neg hj]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat]
      nlinarith) fun s => funext fun i => ?_, braidOfConfPair, braidOfConfPair,
    show mo e a b = inv.toPerm by ext i; simp [mo, ← rb],
    show mo e b a = inv.toPerm by ext i; simp [mo, ← rb]]
  · exact (hPosV n k d _ hk fun i h => Fin.ext ((uv i).trans (if_neg (by omega)))).1 fun i h h' => by
      show (u0 i).1 + _ = _
      rw [uv, if_pos ⟨h, h'⟩]; omega
  · show rotateClusterAbout A a.1 (w 1) (Real.pi + Real.pi * s) i = _
    by_cases hi : i ∈ A <;> simp only [rotateClusterAbout, hb, hi, if_true, if_false, w1]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring

end PadicSections.GrothendieckTeichmullerTheory.T
