import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.GramSchmidt
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

section diag
variable {n : ℕ}

def i1 (hn : 1 ≤ n) : Fin (2 * n + 1) := ⟨1, by omega⟩
def i2 (n : ℕ) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

def dd (hn : 1 ≤ n) (t : ℂ) : Fin (2 * n + 1) → ℂ :=
  fun i => (if i = i1 hn then t else 1) * (if i = i2 n then conj t else 1)

theorem i12 (hn : 1 ≤ n) : i1 hn ≠ i2 n := by
  intro h; have := congrArg Fin.val h; simp [i1, i2] at this; omega

theorem torusDiagonalEntry_apply (hn : 1 ≤ n) (t : ℂ) (i : Fin (2 * n + 1)) : dd hn t i =
    if i = i1 hn then t else if i = i2 n then conj t else 1 := by
  have hne : i1 hn ≠ i2 n := i12 hn
  have hne' : i2 n ≠ i1 hn := (i12 hn).symm
  unfold dd
  by_cases h1 : i = i1 hn
  · have : i ≠ i2 n := h1 ▸ i12 hn
    simp [hne, hne', h1, this]
  · by_cases h2 : i = i2 n <;> simp [hne, hne', h1, h2]

theorem conj_dd_mul_dd (hn : 1 ≤ n) (t : ℂ) (ht : ‖t‖ = 1) (i : Fin (2 * n + 1)) : conj (dd hn t i) * dd hn t i = 1 := by
  have h1 : conj t * t = 1 := by rw [Complex.conj_mul', ht]; simp
  have h2 : t * conj t = 1 := by rw [mul_comm]; exact h1
  rw [torusDiagonalEntry_apply hn]
  split_ifs
  · exact h1
  · rw [Complex.conj_conj]; exact h2
  · simp

theorem diagonal_dd_mem_UN (hn : 1 ≤ n) (t : ℂ) (ht : ‖t‖ = 1) : diagonal (dd hn t) ∈ OddUnitaryGroup n := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1; funext i
  exact conj_dd_mul_dd hn t ht i

theorem det_diagonal_torusDiagonalEntry (hn : 1 ≤ n) (t : ℂ) (ht : ‖t‖ = 1) : (diagonal (dd hn t)).det = 1 := by
  rw [det_diagonal]
  unfold dd
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (i1 hn) (fun _ => t),
    Finset.prod_ite_eq' Finset.univ (i2 n) (fun _ => conj t)]
  simp only [Finset.mem_univ, if_true]
  rw [mul_comm, Complex.conj_mul', ht]; simp

theorem torusDiagonalEntry_mul_pair_eq_one (hn : 1 ≤ n) (t : ℂ) (ht : ‖t‖ = 1) (i j : Fin (2 * n + 1)) (h : i.val + j.val = 2 * n + 1) :
    dd hn t i * dd hn t j = 1 := by
  have hne : i1 hn ≠ i2 n := i12 hn
  have hne' : i2 n ≠ i1 hn := (i12 hn).symm
  have h1 : conj t * t = 1 := by rw [Complex.conj_mul', ht]; simp
  have h2 : t * conj t = 1 := by rw [mul_comm]; exact h1
  rw [torusDiagonalEntry_apply hn, torusDiagonalEntry_apply hn]
  have hi1 : i = i1 hn ↔ j = i2 n := by
    simp only [i1, i2, Fin.ext_iff]; omega
  have hi2 : i = i2 n ↔ j = i1 hn := by
    simp only [i1, i2, Fin.ext_iff]; omega
  by_cases a1 : i = i1 hn
  · have b2 : j = i2 n := hi1.1 a1
    have b1 : j ≠ i1 hn := fun h' => i12 hn (h'.symm.trans b2)
    simp [hne, hne', a1, b1, b2, h2]
  · by_cases a2 : i = i2 n
    · have b1 : j = i1 hn := hi2.1 a2
      simp [hne, hne', a1, a2, b1, h1]
    · have b2 : j ≠ i2 n := fun h' => a1 (hi1.2 h')
      have b1 : j ≠ i1 hn := fun h' => a2 (hi2.2 h')
      simp [hne, hne', a1, a2, b1, b2]

theorem torusDiagonalEntry_zero (hn : 1 ≤ n) (t : ℂ) : dd hn t 0 = 1 := by
  have a1 : (0 : Fin (2 * n + 1)) ≠ i1 hn := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have a2 : (0 : Fin (2 * n + 1)) ≠ i2 n := by
    intro h; have := congrArg Fin.val h; simp [i2] at this; omega
  rw [torusDiagonalEntry_apply hn, if_neg a1, if_neg a2]

theorem diagonal_dd_mem_grp (hn : 1 ≤ n) (sp : Prop) (t : ℂ) (ht : ‖t‖ = 1) :
    (⟨diagonal (dd hn t), diagonal_dd_mem_UN hn t ht⟩ : OddUnitaryGroup n) ∈ grp n sp := by
  show (if sp then _ else _)
  by_cases hsp : sp
  · rw [if_pos hsp]; exact det_diagonal_torusDiagonalEntry hn t ht
  · rw [if_neg hsp]
    refine ⟨?_, ?_⟩
    · show (diagonal (dd hn t))ᵀ * DegenerateAlternatingMatrix n * diagonal (dd hn t) = DegenerateAlternatingMatrix n
      rw [diagonal_transpose]
      ext i j
      rw [mul_diagonal, diagonal_mul]
      simp only [DegenerateAlternatingMatrix, of_apply]
      by_cases h : i.val + j.val = 2 * n + 1
      · simp only [h, if_true]
        have := torusDiagonalEntry_mul_pair_eq_one hn t ht i j h
        calc dd hn t i * (if i < j then (1:ℂ) else -1) * dd hn t j
            = (dd hn t i * dd hn t j) * (if i < j then (1:ℂ) else -1) := by ring
          _ = _ := by rw [this, one_mul]
      · simp [h]
    · show diagonal (dd hn t) *ᵥ Pi.single 0 1 = Pi.single 0 1
      funext i
      rw [mulVec_diagonal]
      by_cases hi : i = 0
      · subst hi; simp [torusDiagonalEntry_zero]
      · simp [hi]

def gd (hn : 1 ≤ n) (sp : Prop) (t : ℂ) (ht : ‖t‖ = 1) : grp n sp := ⟨⟨diagonal (dd hn t), diagonal_dd_mem_UN hn t ht⟩, diagonal_dd_mem_grp hn sp t ht⟩

theorem trace_diagonal_dd (hn : 1 ≤ n) (t : ℂ) : (diagonal (dd hn t)).trace = t + conj t + (2 * n - 1 : ℕ) := by
  have hne : i1 hn ≠ i2 n := i12 hn
  have hne' : i2 n ≠ i1 hn := (i12 hn).symm
  rw [trace_diagonal]
  have : dd hn t = fun i => 1 + ((if i = i1 hn then t - 1 else 0) + (if i = i2 n then conj t - 1 else 0)) := by
    funext i; rw [torusDiagonalEntry_apply hn]
    by_cases a1 : i = i1 hn
    · have : i ≠ i2 n := a1 ▸ i12 hn
      simp [hne, hne', a1, this]
    · by_cases a2 : i = i2 n <;> simp [hne, hne', a1, a2]
  rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : ((2 * n - 1 : ℕ) : ℂ) = (2 * n + 1 : ℕ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2]; push_cast; ring

end diag

theorem range_inf {n : ℕ} (hn : 1 ≤ n) (sp : Prop) (ζ : ℂ) (hζ : ζ ≠ 0) :
    (Set.range (LocalSideVariable n sp ζ ⟨false, fun h => absurd h (by decide)⟩ 1)).Infinite := by
  let θ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hθ : ∀ k, θ k ∈ Set.Icc 0 Real.pi := by
    intro k
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one h1]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact ⟨by positivity, le_trans h2 (by linarith [Real.pi_gt_three])⟩
  let t : ℕ → ℂ := fun k => exp ((θ k : ℂ) * I)
  have ht : ∀ k, ‖t k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hsum : ∀ k, t k + conj (t k) = (2 * Real.cos (θ k) : ℝ) := by
    intro k
    simp only [t]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [Complex.cos]
    ring_nf
  let f : ℕ → ℂ := fun k => LocalSideVariable n sp ζ ⟨false, fun h => absurd h (by decide)⟩ 1 (gd hn sp (t k) (ht k))
  have hf : ∀ k, f k = (if sp then ζ else 1) * ((2 * Real.cos (θ k) : ℝ) + (2 * n - 1 : ℕ)) -
      (if sp then 0 else 1) := by
    intro k
    simp only [f, LocalSideVariable, gd, PNat.one_coe, pow_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one]
    by_cases hsp : sp
    · simp only [hsp, if_true, Bool.false_eq_true, if_false, not_true_eq_false, false_and, sub_zero]
      rw [Matrix.trace_smul, trace_diagonal_dd, ← hsum, smul_eq_mul]
    · simp only [hsp, if_false, not_false_eq_true, true_and, odd_one, if_true, one_mul]
      rw [trace_diagonal_dd, ← hsum]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ (fun k => ⟨_, rfl⟩)
  intro k k' hkk
  rw [hf, hf] at hkk
  have hc : (if sp then ζ else (1:ℂ)) ≠ 0 := by split_ifs <;> simp [hζ]
  have h1 := add_right_cancel (mul_left_cancel₀ hc (sub_left_inj.1 hkk))
  have h2 : Real.cos (θ k) = Real.cos (θ k') := by
    have := Complex.ofReal_injective h1
    linarith
  have h3 := Real.injOn_cos (hθ k) (hθ k') h2
  simp only [θ] at h3
  have h4 : (k : ℝ) + 1 = (k' : ℝ) + 1 := by
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hk' : (0:ℝ) < (k':ℝ) + 1 := by positivity
    field_simp at h3; linarith
  exact_mod_cast (by linarith : (k : ℝ) = k')

end ArtinGaloisProofs.a12_l7n_triv7
