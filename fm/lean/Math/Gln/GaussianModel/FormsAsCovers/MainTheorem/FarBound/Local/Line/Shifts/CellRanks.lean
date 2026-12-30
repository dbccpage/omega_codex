import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Transport Toeplitz Filter Topology Set

variable {ι K F : Type} [OpField K] [OpField F] {T : ℕ} {i : ι} {l h l' h' : ℝ} {A B : Set (ι → ℚ)} {μ : Set (ι → ℚ) → ℝ}

theorem frobenius (a b c : F) : ‖a * b‖ + ‖b * c‖ ≤ ‖b‖ + ‖a * b * c‖ := by
  simpa [Mx.rk_unit, Matrix.mul_apply] using Model.rk_frobenius (.of fun _ _ : Unit => a) (.of fun _ _ : Unit => b) (.of fun _ _ : Unit => c)

def periodicSlab (T : ℕ) (i : ι) (l h : ℝ) : Set (ι → ℚ) := {a | ∃ m : ℤ, (a i + m * T : ℝ) ∈ Ico l h}

theorem periodicSlab_mono (a : l' ≤ l) (b : h ≤ h') : periodicSlab T i l h ⊆ periodicSlab T i l' h' := fun _ => .imp fun _ => (Ico_subset_Ico a b ·)

theorem turn_unique {x : ℝ} {m n : ℤ} (a : x + m * T ∈ Ico l (l + T)) (b : x + n * T ∈ Ico l (l + T)) : m = n :=
  (existsUnique_add_zsmul_mem_Ico (a := (T : ℝ)) (by linarith [a.1, a.2]) x l).unique (by simpa using a) (by simpa using b)

theorem band_eq_univ (p : 0 < T) (le : l + T ≤ h) : periodicSlab T i l h = univ := eq_univ_of_forall fun a => periodicSlab_mono le_rfl le <| by
  simpa [periodicSlab] using (existsUnique_add_zsmul_mem_Ico (a := (T : ℝ)) (mod_cast p) (a i) l).exists

theorem disjoint_band_of_le (a : h ≤ l') (b : h' ≤ l + T) : Disjoint (periodicSlab T i l h) (periodicSlab T i l' h') := disjoint_left.2 fun v ⟨m, x, y⟩ ⟨n, z, w⟩ => by
  obtain rfl : m = n := turn_unique (x := v i) (T := T) ⟨x, by linarith⟩ ⟨by linarith, by linarith⟩
  linarith

structure IsMean (μ : Set (ι → ℚ) → ℝ) : Prop where
  nonneg (A : Set (ι → ℚ)) : 0 ≤ μ A
  add {A B : Set (ι → ℚ)} : Disjoint A B → μ (A ∪ B) = μ A + μ B
  shift (w : ι → ℚ) (A : Set (ι → ℚ)) : μ ((w + ·) ⁻¹' A) = μ A

namespace IsMean
variable (m : IsMean μ)
include m

theorem mono (s : A ⊆ B) : μ A ≤ μ B := by rw [← union_sdiff_cancel s, m.add disjoint_sdiff_right]; simp [m.nonneg]

theorem measure_inter_periodicSlab (p : 0 < T) (inv : ∀ v w : ι → ℚ, (∀ j ≠ i, v j = w j) → (v ∈ B ↔ w ∈ B)) (w : h - l ∈ Icc (0 : ℝ) T) : μ (B ∩ periodicSlab T i l h) = (h - l) / T * μ B := by
  classical
  have z : (0 : ℝ) < T := mod_cast p
  let g (x : ℝ) := μ (B ∩ Line.periodicSlab T i l (l + x * T))
  have mono : Monotone g := fun _ _ _ => m.mono (inter_subset_inter_right _ (periodicSlab_mono le_rfl (by gcongr)))
  have add {x y : ℚ} (a : (0 : ℝ) ≤ x) (b : (0 : ℝ) ≤ y) (c : (x + y : ℝ) ≤ 1) : g (x + y) = g x + g y := by
    simp only [g]
    rw [← m.shift (Pi.single i (-x * T)) (B ∩ Line.periodicSlab T i l (l + y * T)), 
      show (Pi.single i (-x * T) + ·) ⁻¹' (B ∩ Line.periodicSlab T i l (l + y * T)) = B ∩ Line.periodicSlab T i (l + x * T) (l + (x + y) * T) from ext fun v =>
      and_congr (inv _ _ fun _ n => by simp [n]) (exists_congr fun _ => by simp; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith),
      ← m.add ((disjoint_band_of_le le_rfl (by nlinarith)).mono inter_subset_right inter_subset_right), ← inter_union_distrib_left]
    congr 2; ext v
    simp only [Line.periodicSlab, mem_union, mem_ofPred_eq, ← exists_or]
    simp only [← mem_union, Ico_union_Ico_eq_Ico (a := l) (b := l + x * T) (c := l + (x + y) * T) (by nlinarith) (by nlinarith)]
  have steps (n j : ℕ) (le : j ≤ n + 1) : g (j / (n + 1)) = j * g (1 / (n + 1)) := by
    induction j with
    | zero => simpa using add (x := 0) (y := 0)
    | succ j ih =>
      have := add (x := j / (n + 1)) (y := 1 / (n + 1)) (by positivity) (by positivity) (by push_cast; rw [← add_div, div_le_one (by positivity)]; exact mod_cast le)
      push_cast at this ⊢; rw [add_div, this, ih (by omega)]; ring
  have exact (n j : ℕ) (le : j ≤ n + 1) : g (j / (n + 1)) = j / (n + 1) * μ B := by
    have := steps n _ le_rfl
    rw [Nat.cast_succ, div_self n.cast_add_one_ne_zero, show g 1 = μ B by simp [g, band_eq_univ p]] at this
    rw [steps n j le, this]; field_simp
  obtain ⟨x, e⟩ : ∃ x, (h - l) / T = x := ⟨_, rfl⟩
  obtain ⟨a, b⟩ : 0 ≤ x ∧ x ≤ 1 := e ▸ ⟨div_nonneg w.1 z.le, (div_le_one z).2 w.2⟩
  rw [e, show h = l + x * T by rw [← e]; field_simp; ring]
  have top (n : ℕ) : ⌈x * (n + 1)⌉₊ ≤ n + 1 := Nat.ceil_le.2 (by grw [b]; simp)
  have t := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  exact le_antisymm (ge_of_tendsto' (((tendsto_nat_ceil_mul_div_atTop a).comp t).mul_const _) fun n =>
      (mono ((le_div_iff₀ n.cast_add_one_pos).2 (Nat.le_ceil _))).trans (exact n _ (top n)).le)
    (le_of_tendsto' (((tendsto_nat_floor_mul_div_atTop a).comp t).mul_const _) fun n =>
      (exact n _ ((Nat.floor_le_ceil _).trans (top n))).ge.trans (mono ((div_le_iff₀ n.cast_add_one_pos).2 (Nat.floor_le (by positivity)))))

theorem cell (p : 0 < T) {l h : ι → ℝ} (J : Finset ι) (w : ∀ i ∈ J, h i - l i ∈ Icc (0 : ℝ) T) :
    μ (⋂ i ∈ J, Line.periodicSlab T i (l i) (h i)) = (∏ i ∈ J, (h i - l i) / T) * μ univ := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert i J n ih =>
    rw [Finset.set_biInter_insert, inter_comm, m.measure_inter_periodicSlab p _ (w i (by simp)), ih fun j k => w j (by simp [k]), Finset.prod_insert n, mul_assoc]
    intro v w e
    simp only [mem_iInter]
    exact forall₂_congr fun j k => by simp only [Line.periodicSlab, mem_ofPred_eq, e j (ne_of_mem_of_not_mem k n)]

end IsMean

theorem isMean_norm {C : Type} [CommRing C] (δ : ((ι → ℚ) → C) →+* F) (t : AddChar (ι → ℚ) F) (shift : ∀ w a, δ a * t w = t w * δ fun v => a (w + v)) :
    IsMean (‖δ <| indicator · 1‖) := by
  refine ⟨by simp, fun {A B} k => le_antisymm (by rw [indicator_union_of_disjoint k]; exact (congrArg _ (map_add δ ..)).trans_le (norm_add_le ..)) ?_, fun w A => ?_⟩
  · simpa [← map_mul, ← inter_indicator_one, inter_eq_left.2 subset_union_left, union_inter_cancel_right, k.inter_eq, ← Pi.zero_def]
      using frobenius (δ (A.indicator 1)) (δ ((A ∪ B).indicator 1)) (δ (B.indicator 1))
  · rw [← rank_mul_unit (t.val_isUnit w) (δ (A.indicator 1)), shift, rank_unit_mul (t.val_isUnit w)]; rfl

section
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (κ : Matrix Φ Φ ℚ →+* F)

theorem along_const (c : F) : along' κ (fun _ => c) = c := by rw [along', ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one, one_mul]

theorem along_mul (u v u' v' : Φ → Subring.center F) (m : Matrix Φ Φ ℚ) (e : ∀ i j, m i j ≠ 0 → u i * v j = u' i * v' j) :
    along' κ (u ·) * κ m * along' κ (v ·) = along' κ (u' ·) * κ m * along' κ (v' ·) := by
  have this (u v : Φ → Subring.center F) := along'_mul κ (u := (u ·)) (v := (v ·)) (f := 1) (fun _ i => Subring.mem_center_iff.1 (u i).2 _)
    (fun _ i => Subring.mem_center_iff.1 (v i).2 _) (by simp) m
  simp only [one_mul, mul_one, ← Subring.coe_mul] at this
  rw [this, this]; congr! 2 with i _ j
  by_cases z : m i j = 0
  exacts [by simp [z], by rw [e i j z]]

def diagonal : (Φ → Subring.center F) →+* F := .mk' ⟨⟨fun u => along' κ (u ·), along_const κ 1⟩, fun u v => by
  simpa [along_const] using along_mul κ (u * v) 1 u v 1 fun i j n => by obtain rfl : i = j := not_not.1 (mt Matrix.one_apply_ne n); simp⟩
  (by simp [along', mul_add, Finset.sum_add_distrib])

end

variable {E : Type} [AddCommGroup E] [DecidableEq E] [Module ℚ E] [Countable E] [Algebra ℚ K] [Consts K F] (Z : Shifts K E)

variable (F) in
def spread : (E → Subring.center F) →+* UltraPower F late := (UltraPower.mk late).comp <| .pi fun j =>
  (diagonal ((od.comp (emb K F).toRingHom).comp (Z.κ j))).comp (.pi fun a => Pi.evalRingHom _ a.1)

variable (F) in
def slides : AddChar E (UltraPower F late) := (od.comp (emb _ (UltraPower F late)).toRingHom).toMonoidHom.compAddChar Z.char

theorem spread_const (c : Subring.center F) : spread F Z (fun _ => c) = UltraPower.diag late c.1 :=
  congrArg (UltraPower.mk late) (funext fun j => along_const ((od.comp (emb K F).toRingHom).comp (Z.κ j)) c.1)

theorem spread_shift (w a) : spread F Z a * slides F Z w = slides F Z w * spread F Z fun v => a (w + v) := by
  rw [show slides F Z w = .mk late fun j => od (emb K F (Z.κ j (slide _ w))) from (congrArg od (emb_mk _)).trans (oddEmbedding_mk _)]
  refine (map_mul (UltraPower.mk late) ..).symm.trans (.trans (congrArg _ (funext fun j => ?_)) (map_mul ..))
  simpa [along_const] using! along_mul ((od.comp (emb K F).toRingHom).comp (Z.κ j)) (a ·) 1 1 (fun v => a (w + v)) (slide _ w) fun i j n => by
    simp_all [slide]

theorem commute_spread (x : UltraPower F late) (a) : Commute (ev x) (spread F Z a) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x
  rw [ev_mk]
  exact Commute.map (.pi fun j => .sum_right _ _ _ fun v _ => (commute_evenEmbedding_oddEmbedding ..).mul_right (Subring.mem_center_iff.1 (a v.1).2 _)) _

end FormsAsCovers.Summit.Far.Line
