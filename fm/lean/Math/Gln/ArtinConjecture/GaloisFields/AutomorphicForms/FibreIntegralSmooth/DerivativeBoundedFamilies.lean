import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.Equivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness

section bd
variable {E F G α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Bd (U : Set E) (x₀ : E) (S : Set α) (W ρ : α → ℝ) (f : α → E → F) : Prop :=
  (∀ y ∈ S, ContDiffOn ℝ ∞ (f y) U) ∧ ∀ k : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in 𝓝 x₀, ∀ y ∈ S,
    ‖iteratedFDeriv ℝ k (f y) x‖ ≤ C * W y * ρ y ^ L

variable {U : Set E} {x₀ : E} {S : Set α} {W W' ρ : α → ℝ}

theorem le_mul_mul_of_le_of_le {a C C' w p p' : ℝ} (h : a ≤ C * w * p) (hC : C ≤ C') (hC' : 0 ≤ C') (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hpp : p ≤ p') : a ≤ C' * w * p' :=
  h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hw) hp).trans
    (mul_le_mul_of_nonneg_left hpp (mul_nonneg hC' hw)))

theorem Bd.unif (hW : ∀ y ∈ S, 0 ≤ W y) (hρ : ∀ y ∈ S, 1 ≤ ρ y) {f : α → E → F} (h : Bd U x₀ S W ρ f) (n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ∀ y ∈ S, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (f y) x‖ ≤ C * W y * ρ y ^ L := by
  induction n with
  | zero =>
    obtain ⟨C, L, hC⟩ := h.2 0
    refine ⟨max C 0, L, le_max_right _ _, hC.mono fun x hx y hy i hi => ?_⟩
    rw [Nat.le_zero.mp hi]
    exact le_mul_mul_of_le_of_le (hx y hy) (le_max_left _ _) (le_max_right _ _) (hW y hy) (pow_nonneg (zero_le_one.trans (hρ y hy)) _)
      le_rfl
  | succ n ih =>
    obtain ⟨C1, L1, hC1, h1⟩ := ih
    obtain ⟨C2, L2, h2⟩ := h.2 (n + 1)
    refine ⟨max C1 (max C2 0), L1 + L2, le_max_of_le_left hC1, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 y hy i hi
    have hρ0 : 0 ≤ ρ y := zero_le_one.trans (hρ y hy)
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · exact le_mul_mul_of_le_of_le (hx1 y hy i (by omega)) (le_max_left _ _) (le_max_of_le_left hC1) (hW y hy) (pow_nonneg hρ0 _)
        (pow_le_pow_right₀ (hρ y hy) (Nat.le_add_right _ _))
    · rw [show i = n + 1 by omega]
      exact le_mul_mul_of_le_of_le (hx2 y hy) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left hC1) (hW y hy)
        (pow_nonneg hρ0 _) (pow_le_pow_right₀ (hρ y hy) (Nat.le_add_left _ _))

theorem Bd.of_eq {f : α → E → F} (h : Bd U x₀ S W ρ f) (hWW : ∀ y ∈ S, W y = W' y) : Bd U x₀ S W' ρ f := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨C, L, hC⟩ := h.2 k
  exact ⟨C, L, hC.mono fun x hx y hy => by rw [← hWW y hy]; exact hx y hy⟩

theorem Bd.const (c : α → F) (C0 : ℝ) (hc : ∀ y ∈ S, ‖c y‖ ≤ C0 * W y) (hW : ∀ y ∈ S, 0 ≤ W y) :
    Bd U x₀ S W ρ (fun y _ => c y) := by
  refine ⟨fun y _ => contDiffOn_const, fun k => ⟨max C0 0, 0, Eventually.of_forall fun x y hy => ?_⟩⟩
  rw [pow_zero, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
    exact (hc y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW y hy))
  · rw [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) (hW y hy)

theorem Bd.clm (hU : IsOpen U) (hx₀ : x₀ ∈ U) (Lm : F →L[ℝ] G) {f : α → E → F} (h : Bd U x₀ S W ρ f) :
    Bd U x₀ S W ρ (fun y x => Lm (f y x)) := by
  refine ⟨fun y hy => Lm.contDiff.comp_contDiffOn (h.1 y hy), fun k => ?_⟩
  obtain ⟨C, L, hC⟩ := h.2 k
  refine ⟨‖Lm‖ * C, L, ?_⟩
  filter_upwards [hC, hU.mem_nhds hx₀] with x hx hxU y hy
  have := Lm.norm_iteratedFDeriv_comp_left (f := f y) (x := x) (N := ∞) (n := k)
    ((h.1 y hy).contDiffAt (hU.mem_nhds hxU)) (by exact_mod_cast le_top)
  exact this.trans ((mul_le_mul_of_nonneg_left (hx y hy) (norm_nonneg _)).trans_eq (by ring))

theorem Bd.add (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hW : ∀ y ∈ S, 0 ≤ W y) (hρ : ∀ y ∈ S, 1 ≤ ρ y) {f g : α → E → F}
    (hf : Bd U x₀ S W ρ f) (hg : Bd U x₀ S W ρ g) : Bd U x₀ S W ρ (fun y x => f y x + g y x) := by
  refine ⟨fun y hy => (hf.1 y hy).add (hg.1 y hy), fun k => ?_⟩
  obtain ⟨C1, L1, hC1, h1⟩ := hf.unif hW hρ k
  obtain ⟨C2, L2, hC2, h2⟩ := hg.unif hW hρ k
  refine ⟨C1 + C2, L1 + L2, ?_⟩
  filter_upwards [h1, h2, hU.mem_nhds hx₀] with x hx1 hx2 hxU y hy
  have hρ0 : 0 ≤ ρ y := zero_le_one.trans (hρ y hy)
  have hfa : ContDiffAt ℝ k (f y) x := ((hf.1 y hy).contDiffAt (hU.mem_nhds hxU)).of_le (by exact_mod_cast le_top)
  have hga : ContDiffAt ℝ k (g y) x := ((hg.1 y hy).contDiffAt (hU.mem_nhds hxU)).of_le (by exact_mod_cast le_top)
  rw [fun_iteratedFDeriv_add_apply hfa hga]
  refine (norm_add_le _ _).trans ?_
  have a1 := le_mul_mul_of_le_of_le (hx1 y hy k le_rfl) le_rfl hC1 (hW y hy) (pow_nonneg hρ0 _)
    (pow_le_pow_right₀ (hρ y hy) (Nat.le_add_right L1 L2))
  have a2 := le_mul_mul_of_le_of_le (hx2 y hy k le_rfl) le_rfl hC2 (hW y hy) (pow_nonneg hρ0 _)
    (pow_le_pow_right₀ (hρ y hy) (Nat.le_add_left L2 L1))
  linarith

theorem Bd.zero (hW : ∀ y ∈ S, 0 ≤ W y) : Bd U x₀ S W ρ (fun (_ : α) (_ : E) => (0 : F)) :=
  Bd.const (fun _ => (0 : F)) 0 (fun y hy => by simp) hW

theorem Bd.sum {ι : Type} (s : Finset ι) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hW : ∀ y ∈ S, 0 ≤ W y)
    (hρ : ∀ y ∈ S, 1 ≤ ρ y) {f : ι → α → E → F} (hf : ∀ j ∈ s, Bd U x₀ S W ρ (f j)) :
    Bd U x₀ S W ρ (fun y x => ∑ j ∈ s, f j y x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero (F := F) hW
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact Bd.add hU hx₀ hW hρ (hf j (Finset.mem_insert_self j s)) (ih fun j' h' => hf j' (Finset.mem_insert_of_mem h'))

theorem Bd.mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hW : ∀ y ∈ S, 0 ≤ W y) (hW' : ∀ y ∈ S, 0 ≤ W' y) (hρ : ∀ y ∈ S, 1 ≤ ρ y) {f g : α → E → A}
    (hf : Bd U x₀ S W ρ f) (hg : Bd U x₀ S W' ρ g) : Bd U x₀ S (fun y => W y * W' y) ρ (fun y x => f y x * g y x) := by
  refine ⟨fun y hy => (hf.1 y hy).mul (hg.1 y hy), fun n => ?_⟩
  obtain ⟨C1, L1, hC1, h1⟩ := hf.unif hW hρ n
  obtain ⟨C2, L2, hC2, h2⟩ := hg.unif hW' hρ n
  refine ⟨2 ^ n * (C1 * C2), L1 + L2, ?_⟩
  filter_upwards [h1, h2, hU.mem_nhds hx₀] with x hx1 hx2 hxU y hy
  have key := norm_iteratedFDerivWithin_mul_le (hf.1 y hy) (hg.1 y hy) hU.uniqueDiffOn hxU (n := n)
    (by exact_mod_cast le_top)
  have hE : ∀ (i : ℕ) (φ : E → A), iteratedFDerivWithin ℝ i φ U x = iteratedFDeriv ℝ i φ x :=
    fun i φ => iteratedFDerivWithin_of_isOpen i hU hxU
  simp only [hE] at key
  have hρ0 : 0 ≤ ρ y := zero_le_one.trans (hρ y hy)
  have p1 : 0 ≤ C1 * W y * ρ y ^ L1 := mul_nonneg (mul_nonneg hC1 (hW y hy)) (pow_nonneg hρ0 _)
  refine key.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f y) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (g y) x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C1 * W y * ρ y ^ L1) * (C2 * W' y * ρ y ^ L2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have a1 := hx1 y hy i (Finset.mem_range_succ_iff.mp hi)
        have a2 := hx2 y hy (n - i) (Nat.sub_le n i)
        exact mul_le_mul (mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg _)) a2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) p1)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (C1 * C2) * (W y * W' y) * (ρ y ^ L1 * ρ y ^ L2) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = 2 ^ n * (C1 * C2) * (W y * W' y) * ρ y ^ (L1 + L2) := by
        rw [pow_add]
        congr 3
        exact_mod_cast Nat.sum_range_choose n

theorem Bd.derivBounded_prod {ι : Type} (s : Finset ι) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hρ : ∀ y ∈ S, 1 ≤ ρ y)
    {f : ι → α → E → ℂ} (hf : ∀ j ∈ s, Bd U x₀ S (fun _ => 1) ρ (f j)) :
    Bd U x₀ S (fun _ => 1) ρ (fun y x => ∏ j ∈ s, f j y x) := by
  induction s using Finset.induction_on with
  | empty =>
    have := Bd.const (U := U) (x₀ := x₀) (S := S) (W := fun _ => (1 : ℝ)) (ρ := ρ) (fun _ : α => (1 : ℂ)) 1
      (fun y _ => by simp) (fun y _ => zero_le_one)
    simpa using this
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (Bd.mul hU hx₀ (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hρ (hf j (Finset.mem_insert_self j s))
      (ih fun j' h' => hf j' (Finset.mem_insert_of_mem h'))).of_eq fun y _ => mul_one 1
end bd
end ArtinGaloisProofs.FiberIntegralSmoothness
