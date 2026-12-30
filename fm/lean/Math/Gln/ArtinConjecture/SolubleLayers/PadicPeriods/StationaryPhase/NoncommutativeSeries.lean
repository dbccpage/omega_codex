import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NeumannSeries

open Filter Topology
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.ConjugationScalar
noncomputable section
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {C : Type} [NormedField C] [IsUltrametricDist C] {ν : Type} [Fintype ν] [DecidableEq ν] {A : Type}

def EntriesNormLe₅ (G : Matrix ν ν C) (r : ℝ) : Prop := ∀ i j, ‖G i j‖ ≤ r

variable {G H : Matrix ν ν C} {r s : ℝ}
theorem EntriesNormLe₅.mono (h : EntriesNormLe₅ G r) (l : r ≤ s) : EntriesNormLe₅ G s := fun i j => (h i j).trans l
theorem EntriesNormLe₅.add (h : EntriesNormLe₅ G r) (k : EntriesNormLe₅ H r) : EntriesNormLe₅ (G + H) r := fun i j => norm_add_le_of_le_ultrametric₄ (h i j) (k i j)
theorem EntriesNormLe₅.sub (h : EntriesNormLe₅ G r) (k : EntriesNormLe₅ H r) : EntriesNormLe₅ (G - H) r := fun i j => norm_sub_le_of_le_ultrametric₂ (h i j) (k i j)
theorem EntriesNormLe₅.mul (h : EntriesNormLe₅ G r) (k : EntriesNormLe₅ H s) : EntriesNormLe₅ (G * H) (r * s) := fun i j =>
  norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (norm_mul_le_of_le (h i j) (k i j))) fun l _ => norm_mul_le_of_le (h i l) (k l j)
theorem EntriesNormLe₅.smul {c : C} (h : ‖c‖ ≤ r) (k : EntriesNormLe₅ H s) : EntriesNormLe₅ (c • H) (r * s) := fun i j => norm_mul_le_of_le h (k i j)
theorem EntriesNormLe₅.one : EntriesNormLe₅ (1 : Matrix ν ν C) 1 := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp

def deg (k : A → ℕ) (w : List A) : ℕ := (w.map fun l => k l + 1).sum

theorem deg_cons (k : A → ℕ) (l w) : deg k (l :: w) = k l + 1 + deg k w := rfl

theorem tendsto_deg {k : A → ℕ} (h : ∀ n, {l | k l ≤ n}.Finite) : Tendsto (deg k) cofinite atTop := by
  refine tendsto_atTop.2 fun n => eventually_cofinite.2 ?_
  induction n with
  | zero => simp
  | succ n ih =>
    refine (((h n).image2 List.cons ih).insert []).subset ?_
    rintro (_ | ⟨l, w⟩) H
    · simp
    · have H : ¬ n + 1 ≤ k l + 1 + deg k w := H
      exact .inr ⟨l, show k l ≤ n by omega, w, show ¬ n ≤ deg k w by omega, rfl⟩

theorem EntriesNormLe₅.word {k : A → ℕ} {G : A → Matrix ν ν C} (h : ∀ l, EntriesNormLe₅ (G l) (r ^ (k l + 1))) (w : List A) :
    EntriesNormLe₅ (w.map G).prod (r ^ deg k w) := by
  induction w with
  | nil => exact .one
  | cons l w ih => rw [deg_cons, pow_add]; exact (h l).mul ih

variable (R A) in
abbrev Ser : Type := lp (fun _ : List A => R) ⊤

theorem le_norm (x : Ser R A) (w) : ‖x w‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x w

instance : IsUltrametricDist (Ser R A) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => lp.norm_le_of_forall_le (by positivity) fun w =>
    norm_add_le_of_le_ultrametric₄ (le_max_of_le_left (le_norm x w)) (le_max_of_le_right (le_norm y w))

theorem extend_le (l : A) (x : Ser R A) (w) : ‖(List.cons l).extend x 0 w‖ ≤ ‖x‖ := by
  classical
  rw [Function.extend_def]; split_ifs
  · exact le_norm _ _
  · simp

def shift (l : A) (x : Ser R A) : Ser R A :=
  ⟨(List.cons l).extend x 0, memℓp_infty ⟨‖x‖, Set.forall_mem_range.2 (extend_le l x)⟩⟩

theorem norm_shift (l : A) (x : Ser R A) : ‖shift l x‖ ≤ ‖x‖ := lp.norm_le_of_forall_le (norm_nonneg _) (extend_le l x)

def val (G : A → Matrix ν ν C) (c : List A → C) : Matrix ν ν C := .of fun i j => ∑' w : List A, (w.map G).prod i j * c w

variable [CompleteSpace C] [DecidableEq A]

theorem exists_val (φ : R →+* C) {e : ℝ} (e0 : 0 < e) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖ ^ e) {k : A → ℕ} (hk : Tendsto (deg k) cofinite atTop)
    {G : A → Matrix ν ν C} (r0 : 0 ≤ r) (r1 : r < 1) (h : ∀ l, EntriesNormLe₅ (G l) (r ^ (k l + 1))) (X : Matrix ν ν C) :
    ∃ Ψ : ν → ν → Ser R A →SL[φ] C, (∀ i j x, Ψ i j x = (val G (fun w => φ (x w)) * X) i j) ∧
      (∀ i j, Ψ i j (lp.single ⊤ [] 1) = X i j) ∧ ∀ l i j x, Ψ i j (shift l x) = ∑ i', G l i i' * Ψ i' j x := by
  have le (x : Ser R A) (i j) (w : List A) : ‖(w.map G).prod i j * φ (x w)‖ ≤ r ^ deg k w * ‖x‖ ^ e :=
    norm_mul_le_of_le (EntriesNormLe₅.word h w i j) ((hφ _).trans (by gcongr; exact le_norm x w))
  have su (x : Ser R A) (i j) := summable_of_le
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).comp hk).mul_const (‖x‖ ^ e)) (le x i j)
  let v (i j) : Ser R A →ₛₗ[φ] C :=
    { toFun x := val G (fun w => φ (x w)) i j
      map_add' x y := Eq.trans (tsum_congr fun w => by rw [← mul_add, ← map_add]; rfl) ((su x i j).tsum_add (su y i j))
      map_smul' c x := by simp [val, ← tsum_mul_left, mul_left_comm] }
  let V (i j) : Ser R A →SL[φ] C := ⟨v i j, LT.cont_of_le (v i j).toAddMonoidHom (M := 1) e0 fun x =>
    IsUltrametricDist.norm_tsum_le_of_forall_le fun w => (le x i j w).trans (by gcongr; exact pow_le_one₀ r0 r1.le)⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ν → ν → Ser R A →SL[φ] C, ∀ i j x, Ψ i j x = (val G (fun w => φ (x w)) * X) i j :=
    ⟨fun i j => ∑ l, X l j • V i l, fun i j x => by simp [V, v, Matrix.mul_apply, mul_comm]; rfl⟩
  refine ⟨Ψ, hΨ, fun i j => ?_, fun l i j x => ?_⟩
  · simp [hΨ, val, Pi.single_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [hΨ]
  rw [← Matrix.mul_apply, ← mul_assoc]
  refine congrArg (fun M : Matrix ν ν C => (M * X) i j) ?_
  ext i j
  simp only [val, Matrix.mul_apply, Matrix.of_apply, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => (su _ _ _).mul_left _, ← (List.cons_injective (a := l)).tsum_eq]
  · simp [shift, List.cons_injective.extend_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  · exact Function.support_subset_iff'.2 fun w hw => by simp [shift, Function.extend_apply' _ _ _ hw]

theorem val_smul (k : A → ℕ) (u : C) (G : A → Matrix ν ν C) (c : List A → C) :
    val (fun l => u ^ (k l + 1) • G l) c = val G fun w => u ^ deg k w * c w := by
  have (w : List A) : (w.map fun l => u ^ (k l + 1) • G l).prod = u ^ deg k w • (w.map G).prod := by
    induction w with
    | nil => simp [deg]
    | cons l w ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, deg_cons, ← pow_add]
  ext i j
  exact tsum_congr fun w => by rw [this, Matrix.smul_apply, smul_eq_mul]; ring

end
end ArtinSoluble.P.Phase.ConjugationScalar
