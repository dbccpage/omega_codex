import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K

namespace Word
abbrev P (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}
def Y (x : P n → K) (r : Fin (n + 1)) (m : ℕ) : K :=
  if h : r.val < m ∧ m < n + 1 then x ⟨(r, ⟨m, h.2⟩), h.1⟩ else if r.val = m then 1 else 0
def PartialWordProduct (b k : ℕ) (x : P n → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun r c =>
  if c.val < b then Y x r (n - c.val) else if c.val < k then (if r.val + b = c.val then 1 else 0)
  else if c.val = k then (if k ≤ r.val + b then Y x r (n - b) else 0) else if r.val + b + 1 = c.val then 1 else 0
def S (n b k : ℕ) : Finset (P n) := Finset.univ.filter fun p => p.1.2.val + b < n ∨ p.1.2.val + b = n ∧ p.1.1.val + b < k
def E (n : ℕ) (z : ℝ) (b k : ℕ) (c : Fin (n + 1)) : ℝ :=
  z * (n / 2 - if c.val < b then (c.val : ℝ) else if c.val < k then (n + b - c.val : ℝ) else if c.val = k then (b : ℝ) else (n + b + 1 - c.val : ℝ))
variable (τ d) in
def Q (z : ℝ) (f : 𝔾 → ℝ≥0∞) (b k : ℕ) (F : 𝔾 → ℝ≥0∞) : Prop := IsBorelEquivariant d n (E n z b k) F ∧ ∀ (g u : 𝔾) (x : P n → K), u.val = PartialWordProduct b k x →
  F (g * u) = (∫⋯∫⁻_S n b k, (fun x => f (g * gl n (um n x) * w0 n)) ∂fun _ => τ) x

theorem Y_update (x : P n → K) (p : P n) (t : K) (r : Fin (n + 1)) (m : ℕ) :
    Y (Function.update x p t) r m = if r.val = p.1.1.val ∧ m = p.1.2.val then t else Y x r m := by
  obtain ⟨⟨a, c⟩, hp⟩ := p
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    obtain rfl : r = a := Fin.ext h1
    rw [Y, dif_pos ⟨hp, c.2⟩]; exact Function.update_self ..
  · unfold Y
    split_ifs with h1 h2
    · refine Function.update_of_ne (fun h3 => h ?_) _ _
      simpa [Fin.ext_iff] using h3
    · rfl
    · rfl
theorem St_a {b k : ℕ} (x : P n → K) (r : Fin (n + 1)) {c : Fin (n + 1)} (h : c.val < b) : PartialWordProduct b k x r c = Y x r (n - c.val) := if_pos h
theorem St_b {b k : ℕ} (x : P n → K) (r : Fin (n + 1)) {c : Fin (n + 1)} (h : b ≤ c.val) (h' : c.val < k) :
    PartialWordProduct b k x r c = if r.val + b = c.val then 1 else 0 := (if_neg (by omega)).trans (if_pos h')
theorem St_c {b k : ℕ} (x : P n → K) (r : Fin (n + 1)) {c : Fin (n + 1)} (h : b ≤ c.val) (h' : c.val = k) :
    PartialWordProduct b k x r c = if k ≤ r.val + b then Y x r (n - b) else 0 := (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h'))
theorem St_d {b k : ℕ} (x : P n → K) (r : Fin (n + 1)) {c : Fin (n + 1)} (h : b ≤ c.val) (h' : k < c.val) :
    PartialWordProduct b k x r c = if r.val + b + 1 = c.val then 1 else 0 := (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))
theorem St_step (b : ℕ) (i : Fin n) (hb : b ≤ i.val) (x : P n → K) (p : P n) (h1 : p.1.1.val + b = i.val) (h2 : p.1.2.val + b = n) (t : K) :
    PartialWordProduct b (i.val + 1) x * (transvection i.castSucc i.succ t * (Equiv.swap i.castSucc i.succ).permMatrix K) = PartialWordProduct b i.val (Function.update x p t) := by
  ext r c
  have := i.2
  have := c.2
  have e1 : i.castSucc.val = i.val := rfl
  have e2 : i.succ.val = i.val + 1 := rfl
  rw [← Matrix.mul_assoc, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, Equiv.symm_swap]
  by_cases hp : c = i.castSucc
  · rw [hp, Equiv.swap_apply_left, mul_transvection_apply_same, St_c x r (by omega) e2, St_b x r (by omega) (by omega), St_c _ r (by omega) e1, Y_update]
    split_ifs <;> first | omega | simp
  · by_cases hq : c = i.succ
    · rw [hq, Equiv.swap_apply_right, mul_transvection_apply_of_ne _ _ _ _ i.castSucc_lt_succ.ne, St_b x r (by omega) (by omega), St_d _ r (by omega) (by omega)]
      exact if_congr (by omega) rfl rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq, mul_transvection_apply_of_ne _ _ _ _ hq]
      rw [Fin.ext_iff] at hp hq
      rcases lt_or_ge c.val b with h | h
      · rw [St_a _ r h, St_a _ r h, Y_update, if_neg (by omega)]
      · rcases lt_or_ge c.val i.val with h' | h'
        · rw [St_b _ r h h', St_b _ r h (by omega)]
        · rw [St_d _ r h (by omega), St_d _ r h (by omega)]
theorem Y_low (x : P n → K) (r : Fin (n + 1)) {m : ℕ} (h : m ≤ r.val) : Y x r m = if r.val = m then 1 else 0 := by
  rw [Y, dif_neg (by omega)]
theorem St_n (b : ℕ) (hb : b ≤ n) (x : P n → K) (r c : Fin (n + 1)) :
    PartialWordProduct b n x r c = if c.val < b then Y x r (n - c.val) else if r.val + b = c.val then 1 else 0 := by
  have := c.2
  simp only [PartialWordProduct, of_apply]
  by_cases h : n ≤ r.val + b
  · rw [Y_low x r (m := n - b) (by omega)]
    split_ifs <;> first | omega | rfl
  · split_ifs <;> first | omega | rfl
theorem St_switch (b : ℕ) (hb : b < n) (x : P n → K) : PartialWordProduct b b x = PartialWordProduct (b + 1) n x := by
  ext r c
  rw [St_n _ hb]
  rcases lt_trichotomy c.val b with h | h | h
  · rw [St_a _ r h, if_pos (by omega)]
  · rw [St_c _ r h.ge h, if_pos (by omega), if_pos (by omega), h]
  · rw [St_d _ r h.le h, if_neg (show ¬ c.val < b + 1 by omega)]; rfl
theorem St_zero (x : P n → K) : (1 : 𝔾).val = PartialWordProduct 0 n x := by
  ext r c
  rw [St_n _ n.zero_le]; simp [one_apply, Fin.ext_iff]
theorem St_top (x : P n → K) : PartialWordProduct n n x = (gl n (um n x) * w0 n).val := by
  ext r c
  have := c.2
  have h : Y x r (n - c.val) = um n x r c.rev := by
    have e : n - c.val = c.rev.val := by rw [Fin.val_rev]; omega
    rw [e, um_apply_eq_dite, Y]
    simp only [Fin.is_lt, and_true, Fin.ext_iff, Fin.lt_def]
  rw [Units.val_mul, val_gl_upperUnitriangular, w0, gl_perm, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, Fin.revPerm_symm, Fin.revPerm_apply, ← h]
  simp only [PartialWordProduct, of_apply]
  split_ifs with h1 h2 <;> first | omega | rfl | rw [h2]

variable {z : ℝ} {f F : GL (Fin (n + 1)) K → ℝ≥0∞}
theorem base (hf : IsBorelEquivariant d n (z • rho n) f) : Q τ d z f n n f := by
  have e : E n z n n = z • rho n := by
    funext c
    have := c.2
    simp only [E, rho, Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 h2 <;> first | omega | rfl | rw [h2]
  have s : S n n n = ∅ := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
  refine ⟨e ▸ hf, fun g u x hu => ?_⟩
  rw [s, lmarginal_empty, Units.ext (hu.trans (St_top x)), mul_assoc]
theorem switch {b : ℕ} (hb : b < n) (h : Q τ d z f (b + 1) n F) : Q τ d z f b b F := by
  have e : E n z (b + 1) n = E n z b b := by
    funext c
    have := c.2
    simp only [E]
    congr 2
    by_cases h1 : c.val = b
    · simp [h1]
    · by_cases h2 : c.val = n
      · rw [h2]; split_ifs <;> first | omega | (push_cast; ring)
      · split_ifs <;> first | omega | rfl | (push_cast; ring)
  have s : S n (b + 1) n = S n b b := by
    ext p
    have : p.1.1.val < p.1.2.val := p.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  exact ⟨e ▸ h.1, fun g u x hu => s ▸ h.2 g u x (hu.trans (St_switch b hb x))⟩
theorem step (L : LF τ d Kp) (hr : St_root τ d n) (hf : Measurable f) {b : ℕ} (i : Fin n) (hb : b ≤ i.val) (h : Q τ d z f b i.val F) :
    Q τ d z f b (i.val + 1) (R τ d n i (z * ((n : ℝ) - i.val)) F) := by
  have hi := i.2
  have := sig L
  have e1 : E n z b i.val i.castSucc - E n z b i.val i.succ = z * ((n : ℝ) - i.val) := by
    simp only [E, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | (push_cast; ring)
  have e2 : E n z b i.val ∘ Equiv.swap i.castSucc i.succ = E n z b (i.val + 1) := by
    funext c
    rw [Function.comp_apply]
    by_cases hp : c = i.castSucc
    · rw [hp, Equiv.swap_apply_left]
      simp only [E, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | (push_cast; ring)
    · by_cases hq : c = i.succ
      · rw [hq, Equiv.swap_apply_right]
        simp only [E, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | omega | rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
        simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hp hq
        simp only [E]
        split_ifs <;> first | omega | rfl
  obtain ⟨h1, h2⟩ := hr i _ F h.1
  rw [e1] at h1 h2
  refine ⟨e2 ▸ h1, fun g u x hu => ?_⟩
  obtain ⟨p, hp1, hp2⟩ : ∃ p : P n, p.1.1.val + b = i.val ∧ p.1.2.val + b = n :=
    ⟨⟨(⟨i.val - b, by omega⟩, ⟨n - b, by omega⟩), by rw [Fin.lt_def]; simp only []; omega⟩, by simp only []; omega, by simp only []; omega⟩
  have s : S n b (i.val + 1) = insert p (S n b i.val) := by
    ext q
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]; omega
  have hn : p ∉ S n b i.val := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h2, s, lmarginal_insert (fun x => f (g * gl n (um n x) * w0 n)) (hf.comp ((meas_y.const_mul g).mul_const _)) hn]
  refine lintegral_congr fun t => ?_
  rw [mul_assoc]
  refine h.2 g _ _ ?_
  have hM : gl n (transvection i.castSucc i.succ t * (Equiv.swap i.castSucc i.succ).permMatrix K) =
      gl n (transvection i.castSucc i.succ t) * gl n ((Equiv.swap i.castSucc i.succ).permMatrix K) :=
    gl_eq (by rw [Units.val_mul, val_gl_transvection i.castSucc_lt_succ.ne, gl_perm])
  rw [hM, Units.val_mul, Units.val_mul, val_gl_transvection i.castSucc_lt_succ.ne, gl_perm, hu, St_step b i hb x p hp1 hp2]
theorem bracket (L : LF τ d Kp) (hr : St_root τ d n) (hf : Measurable f) {b : ℕ} (j : ℕ) : ∀ k F, b ≤ k → k + j = n → Q τ d z f b k F →
    Q τ d z f b n (((List.finRange n).drop k).reverse.foldr (fun i => R τ d n i (z * ((n : ℝ) - i.val))) F) := by
  induction j with
  | zero =>
    intro k F _ hk h
    obtain rfl : k = n := hk
    rw [List.drop_of_length_le (by simp)]; exact h
  | succ j ih =>
    intro k F hb hk h
    have hk' : k < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hk'), List.reverse_cons, List.foldr_append]
    refine ih (k + 1) _ (by omega) (by omega) ?_
    have : (List.finRange n)[k]'(by simpa using hk') = ⟨k, hk'⟩ := by simp
    rw [this]
    exact step L hr hf ⟨k, hk'⟩ hb h
theorem whole (L : LF τ d Kp) (hr : St_root τ d n) (hf : IsBorelEquivariant d n (z • rho n) f) (j : ℕ) : ∀ b, b + j = n →
    Q τ d z f b n ((((List.range n).drop b).flatMap fun b => ((List.finRange n).drop b).reverse).foldr (fun i => R τ d n i (z * ((n : ℝ) - i.val))) f) := by
  induction j with
  | zero =>
    intro b hb
    obtain rfl : b = n := hb
    rw [List.drop_of_length_le (by simp)]; exact base hf
  | succ j ih =>
    intro b hb
    have hb' : b < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hb'), List.flatMap_cons, List.foldr_append, List.getElem_range]
    exact bracket L hr hf.1 (j + 1) b _ le_rfl hb (switch hb' (ih (b + 1) (by omega)))
end Word

open Word in
theorem word_factorisation_of_root_factorisation (L : LF τ d Kp) (h : St_root τ d n) : St_word τ d n := by
  intro z f hf g
  have := sig L
  have h1 := (whole L h hf n 0 (zero_add n)).2 g 1 0 (St_zero 0)
  have s : S n 0 n = Finset.univ := by
    ext p
    have : p.1.1.val < p.1.2.val := p.2
    have := p.1.2.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [mul_one, s, ← lintegral_eq_lmarginal_univ] at h1
  rw [lintegral_upperUnipotentMeasure (f := fun y => f (g * y * w0 n)) (hf.1.comp ((measurable_const_mul g).mul_const _))]
  exact h1.symm
end GeneralLinearForms.KunzeStein
