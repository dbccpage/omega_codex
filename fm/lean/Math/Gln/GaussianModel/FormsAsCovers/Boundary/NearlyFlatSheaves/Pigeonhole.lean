import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.KernelFiltration

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower Finset
open RamanujanBound.Descent (cone ext_cone)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z K Y : Form 𝒜} {Z : Set (Form 𝒜)} {θ ε κ : ℝ} {M N X : 𝔸.Mod R}
  {t : 𝔸.Mod R → ℝ} {m n : ℕ}

theorem sum_gap_le {f : ℕ → ℝ} (a : Antitone f) (p : ∀ j, 0 ≤ f j) (k n : ℕ) : ∑ j ∈ range n, (f j - f (j + k)) ≤ k * f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := sum_range_sub' (fun j => f (j + k)) n
    simp only [sum_sub_distrib, add_right_comm _ 1 k, ← add_assoc] at *
    push_cast; linarith [p (n + k), a (0 + k).zero_le]

theorem IsFlat.mass_res (f : IsFlat σ y.g) (X) : σ.mass (res z (res y X)) ≤ 2 * σ.mass (res z X) := by
  rw [σ.mass_iso (A := res z (res y X)) (B := res y (res z X)) (ObjectProperty.isoMk _ (timesComm ..))]
  linarith [σ.isNorm.le₃ (ext_res y (res z X)), f.mass (res z X)]

theorem Image.mass_res (h : Image σ y θ M N) (f : IsFlat σ z.g) : σ.mass (res z N) ≤ 9 * σ.mass (res z M) := by
  have := f.isCone.mass_le (θ := θ - π) (κ := π / 2) (by positivity) le_rfl ((h.flat.isCone.above h.src.1).lo _) (σ.cuts ..)
  rw [sin_pi_div_two, show θ - π + π / 2 = θ - π / 2 by ring] at this
  grw [σ.rk_le_mass, σ.rk_le_mass, h.flat.mass_res] at this
  linarith [σ.isNorm.le_add (f.isCone.ext h.ker.choose_spec.isExt)]

variable (y t) in
def Adds : Prop := ∀ ⦃A X C : 𝔸.Mod R⦄, IsExt A X C → Nil y A.obj → Nil y C.obj → t X = t A + t C

theorem Adds.zero (h : Adds y t) (o : IsZero X) : t X = 0 :=
  have k := (nilClass y).zero (FinPart.isZero_iff.1 o); by simpa using h (.id_zero X o) k k

variable (σ y z K Z t ε m) in
def BoundedOnLadders : Prop := ∀ θ ∈ Set.Ico 0 π, ∀ A : Ladder y σ.toSlicing (θ - π / 2), σ.Between θ (θ + π / 2) (A.Q 0) → (∀ k, Within K Z (A.Q k)) →
  |t (A.Q 0)| ≤ ε * σ.mass (A.Q 0) + m * (∑ k ∈ range m, σ.mass (cone (A.e k)) + σ.mass (res z (A.Q 0)))

variable (fy : IsFlat σ y.g) (fz : IsFlat σ z.g) (resp : Respects σ K Z) (add : Adds Y t)
  (lies : ∀ {n} {X : 𝔸.Large R}, Avoids K X → Kills (y ^ n) (𝟙 X) → Nil Y X) (on : BoundedOnLadders σ y z K Z ε t m) (pos : 0 ≤ ε) (p : 0 < κ) (l : κ ≤ π / 4)
include fy fz resp add lies on pos p l

theorem abs_le_thin (mem : θ ∈ Set.Ico 0 π) (b : σ.Between θ (θ + κ) M) (w : Within K Z M) (kill : Kills (y ^ n) (𝟙 M.obj)) :
    |t M| ≤ (2 * ε + 2 * m ^ 3 * κ) * σ.mass M + m ^ 3 * σ.mass (res y M) + m * (n * (10 * 9 ^ n)) * σ.mass (res z M) := by
  obtain ⟨N, rfl, ⟨h⟩⟩ : ∃ N : ℕ → 𝔸.Mod R, N 0 = M ∧ Nonempty (∀ k, Image σ y θ (N k) (N (k + 1))) := by
    choose F h using fun M : {M // σ.Between θ (θ + π / 4) M} => exists_image fy M.2
    let N (k : ℕ) : {M // σ.Between θ (θ + π / 4) M} := k.rec ⟨M, b.1, b.2.mono⟩ fun _ M => ⟨_, (h M).some.tgt⟩
    exact ⟨(N · |>.1), rfl, ⟨fun k => (h (N k)).some⟩⟩
  have w (j) : Within K Z (N j) := j.rec w fun j => (h j).within resp
  have kill (j) : ∀ k, j + k = n → Kills (y ^ k) (𝟙 (N j).obj) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      refine fun k e => (h j).kills (fun θ X _ a => Slicing.above.mono (a := θ) ?_) (pow_succ' y k ▸ ih _ (by omega))
      clear e; induction k with
      | zero => exact a.of_iso (twZero X (by rw [pow_zero]; rfl)).symm
      | succ k ih => exact (fy.above ih).of_iso (twAdd _ (by simp [add_smul]))
  have nil (j) (l : j ≤ n) := lies (w j).1 (kill j (n - j) (by omega))
  have zero : IsZero (N n) := FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills (pow_zero y ▸ kill n 0 rfl)))
  let Q (j k) := fib (power (N := fun k => N (j + k)) (fun k => h (j + k)) k)
  have class_Q (φ j k) : σ.proj φ (Q j k) = σ.proj φ (N j) - σ.proj φ (N (j + (k + 1))) := eq_sub_of_add_eq (σ.proj_additive φ (tri_fib _).isExt).symm
  let re j := σ.proj θ (N j)
  let im j := σ.proj (θ + π / 2) (N j)
  have bQ (j k) : σ.Between θ (θ + π / 2) (Q j k) := between_power ..
  have pim (j) : 0 ≤ im j := σ.proj_nonneg ⟨(h j).src.1.mono, (h j).src.2.mono⟩
  have anti : Antitone im := antitone_nat_of_succ_le fun j => sub_nonneg.1 (class_Q _ j 0 ▸ σ.proj_nonneg ⟨(bQ j 0).1.mono, (bQ j 0).2.mono⟩)
  choose A eQ eI using fun j => exists_ladder (N := fun k => N (j + k)) fun k => h (j + k)
  have defect (j k) : re (j + 1) - re (j + 1 + (k + 1)) ≤ re j - re (j + (k + 1)) ∧ σ.mass (cone ((A j).e k)) ≤
      re j - re (j + (k + 1)) - (re (j + 1) - re (j + 1 + (k + 1))) + (im (j + 1) - im (j + 1 + (k + 1))) + (im j - im (j + (k + 1))) := by
    have x := mass_coker_le (θ := θ) (ext_cone ((A j).e k)) (by rw [eI]; exact between_power ..) (by rw [eQ]; exact ⟨fy.above (bQ j k).1, fy.below (bQ j k).2⟩) ((A j).above_e k)
    have a (φ) : σ.proj φ ((A j).Q k) = _ := (congrArg _ (congrFun (eQ j) k)).trans (class_Q φ j k)
    have b (φ) : σ.proj φ ((A j).I k) = σ.proj φ (N (j + 1)) - σ.proj φ (N (j + 1 + (k + 1))) := by
      rw [eI, add_right_comm]; exact eq_sub_of_add_eq (σ.proj_additive φ (tri_fib _).isExt).symm
    simpa only [fy.proj, a, b] using x
  have first (k : ℕ) : re 0 - re k ≤ k * σ.mass (res y (N 0)) := by
    have one : re 0 - re 1 ≤ _ := (class_Q θ 0 0).ge.trans (((σ.proj_le ..).trans (σ.norm_Z_le _)).trans (h 0).mass_layer)
    induction k with
    | zero => simp
    | succ k ih =>
      obtain _ | k := k
      · simpa using one
      have := (defect 0 k).1
      simp only [zero_add, add_comm 1] at this; push_cast at *; linarith
  have thin : im 0 ≤ κ * σ.mass (N 0) := by
    refine (σ.proj_eq_integral ..).trans_le ((MeasureTheory.integral_mono_ae (σ.integrable (by fun_prop) _) (MeasureTheory.integrable_const κ)
      ((σ.ae_of_between b).mono fun x m => ?_)).trans_eq (by simp [mul_comm]))
    dsimp only; rw [← sub_sub, cos_sub_pi_div_two]; exact (sin_le (sub_nonneg.2 m.1)).trans (by linarith [m.2])
  have total (k) (lt : k ∈ range m) : ∑ j ∈ range n, σ.mass (cone ((A j).e k)) ≤ m * (σ.mass (res y (N 0)) + 2 * im 0) := by
    grw [sum_le_sum fun j _ => (defect j k).2, sum_add_distrib, sum_add_distrib, sum_range_sub' fun j => re j - re (j + (k + 1)), sum_gap_le anti pim]
    have a := sum_gap_le (f := fun j => im (j + 1)) (fun _ _ _ => anti (by omega)) (fun _ => pim _) (k + 1) n
    have c : 0 ≤ re n - re (n + (k + 1)) := class_Q θ n k ▸ σ.proj_nonneg ⟨(bQ n k).1.mono, (bQ n k).2⟩
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.2 (mem_range.1 lt)) (add_nonneg (σ.mass_nonneg (res y (N 0))) (mul_nonneg zero_le_two (pim 0)))
    simp only [add_right_comm _ (k + 1) 1, zero_add, Nat.succ_eq_add_one] at a d ⊢
    grw [anti zero_le_one] at a
    linarith [first (k + 1)]
  have leg (j) : σ.mass (res z (N j)) ≤ 9 ^ j * σ.mass (res z (N 0)) := by
    induction j with
    | zero => simp
    | succ j ih => grw [(h j).mass_res fz, ih, pow_succ', mul_assoc]
  have each (j) (lt : j ∈ range n) : |t (N j) - t (N (j + 1))| ≤ ε * (re j + im j - (re (j + 1) + im (j + 1))) +
      m * (∑ k ∈ range m, σ.mass (cone ((A j).e k)) + 10 * 9 ^ n * σ.mass (res z (N 0))) := by
    rw [mem_range] at lt
    have e : (A j).Q 0 = Q j 0 := congrFun (eQ j) 0
    have ext : IsExt (Q j 0) (N j) (N (j + 1)) := (tri_fib _).isExt
    have le := on θ mem (A j) (e ▸ bQ j 0) fun k => by
      rw [eQ]
      exact ⟨(avoidsClass K).ext₁ (FinPart.isExt_iff.1 (tri_fib _).isExt) (w _).1 (w _).1,
        fun z m => kills_sub (tri_fib _) (bQ j k).2 (resp.slight z m (w _).1 (h _).src.1) (Kills.tgt ((w _).2 z m))⟩
    rw [e] at le
    rw [add ext ((nilClass Y).ext₁ (FinPart.isExt_iff.1 ext) (nil j lt.le) (nil _ lt)) (nil _ lt), add_sub_cancel_right]
    refine le.trans ?_
    gcongr
    · have := mass_le_rk (θ := θ) ⟨(bQ j 0).1.mono, (bQ j 0).2⟩
      rw [σ.rk_eq_proj ⟨(bQ j 0).1.mono, (bQ j 0).2.mono⟩, class_Q, class_Q] at this; linarith
    · have := σ.mass_nonneg (res z (N 0))
      grw [σ.isNorm.le₁ (fz.isCone.ext ext), (h j).mass_res fz, leg j, pow_le_pow_right₀ (by simp) lt.le]; linarith
  have := (abs_sum_le_sum_abs ..).trans (sum_le_sum each)
  rw [sum_range_sub' (t <| N ·), add.zero zero, sub_zero, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub' fun j => re j + im j, sum_add_distrib, sum_comm] at this
  have le (φ) := (σ.proj_le φ (N 0)).trans (σ.norm_Z_le _)
  grw [this, sum_le_sum total, show re 0 + im 0 - (re n + im n) ≤ 2 * σ.mass (N 0) by
    linarith [le θ, le (θ + π / 2), pim n, σ.proj_nonneg (θ := θ) ⟨(h n).src.1.mono, (h n).src.2.mono⟩], thin]
  simp only [sum_const, card_range, nsmul_eq_mul]; linarith

open ZeroObject in
theorem abs_le_of_ladders (w : Within K Z X) (kill : Kills (y ^ n) (𝟙 X.obj)) (slight : Slight σ K (y ^ n).g) : |t X| ≤ (2 * ε + 2 * m ^ 3 * κ) * σ.mass X +
    8 * π / (κ * sin κ) * (m ^ 3 * σ.mass (res y X) + m * (n * (10 * 9 ^ n)) * σ.mass (res z X)) := by
  let Q (X : 𝔸.Mod R) := Within K Z X ∧ Kills (y ^ n) (𝟙 X.obj)
  have nil {X} (q : Q X) := lies q.1.1 q.2
  refine abs_le_of_slices (Q := Q) fy.isCone fz.isCone p (by linarith) (by positivity) (by positivity) (fun c q => ?_) (fun _ => add.zero) (fun θ N b q => ?_) ⟨w, kill⟩
  · have a := resp.within c q.1
    have b := resp.kills c slight q.1.1 q.2
    exact ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩, add c.1 (nil ⟨a.1, b.1⟩) (nil ⟨a.2, b.2⟩)⟩
  have shift (k : ℤ) : Q (N⟦k⟧) := have kills {z} (h : Kills z (𝟙 N.obj)) := kills_iso (FinPart.shiftIso N k).symm ((kills_shift k).2 h)
    ⟨⟨(avoidsClass K).iso (FinPart.shiftIso N k).symm ((avoidsClass K).shift k q.1.1), fun z m => kills (q.1.2 z m)⟩, kills q.2⟩
  have const {f : 𝔸.Mod R → ℝ} (h : ∀ {A C}, IsExt A 0 C → Nil Y A.obj → Nil Y C.obj → f A = f C) (k : ℤ) : f (N⟦k⟧) = f N := by
    have step (k : ℤ) : f (N⟦k⟧) = f (N⟦k + 1⟧) :=
      h ((IsExt.id_zero _ (isZero_zero _)).rot.iso₃ ((shiftFunctorAdd _ k 1).app N).symm) (nil (shift _)) (nil (shift _))
    rw [h (IsExt.id_zero N (isZero_zero _)).rot (nil q) (nil (shift 1))]
    induction k using Int.inductionOn' (b := 1) with
    | zero => rfl
    | succ k _ ih => rw [← step, ih]
    | pred k _ ih => rw [step, sub_add_cancel, ih]
  have cn {z} (f : IsFlat σ (Form.g z)) := const (f := fun X => σ.mass (res z X)) fun e _ _ => by
    linarith [σ.isNorm.le₁ (f.isCone.ext e), σ.isNorm.le₃ (f.isCone.ext e), σ.isNorm.le₃ (ext_res z (0 : 𝔸.Mod R)), f.mass 0, σ.mass_zero (isZero_zero (𝔸.Mod R))]
  obtain ⟨k, mem, -⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos θ 0
  rw [zero_add, zsmul_eq_mul] at mem
  have := abs_le_thin fy fz resp add lies on pos p l mem (b.shift k) (shift k).1 (shift k).2
  rwa [cn fy, cn fz, σ.isNorm.shift, const (f := (|t ·|)) fun e a c => abs_eq_abs.2 (.inr (by linarith [add e a c, add.zero (isZero_zero _)]))] at this

end FormsAsCovers.Boundary.Flat
