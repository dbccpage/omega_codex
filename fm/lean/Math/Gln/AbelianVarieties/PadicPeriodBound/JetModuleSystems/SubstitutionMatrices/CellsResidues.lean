import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07

open Filter Matrix Fintype
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices JetTheory Classical FiniteVariables
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}
theorem bin_le (t : ℝ) : Real.binEntropy t ≤ 1 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
theorem H_le [Fintype Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) : H Z ≤ 1 + Real.log (card Γ) :=
  (H_le_fano h (Z (Classical.arbitrary _))).trans (add_le_add (bin_le _) (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (eventProb_le_one _)))
theorem H_div {u : NameSampleSpace → ℕ} (h : Loc u) {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (l : a ≤ M * b) {P : NameSampleSpace → Γ} (f : FunOf P (pair (u · / a) (u · / b))) :
    √(H P - H (u · / a)) ≤ 1 + M := by
  have k : ∀ y, y / b - a * (y / a) / b < M + 1 := fun y => by
    have := Nat.div_le_div_right (c := b) (show y ≤ a * (y / a) + M * b by linarith [Nat.lt_mul_div_succ y ha])
    rw [Nat.add_mul_div_right _ _ hb] at this; omega
  have r := h.comp fun y => (⟨_, k y⟩ : Fin (M + 1))
  have := (H_mono ((h.comp (· / a)).pair r) (Z' := P) fun ω ω' e => f _ _ (Prod.ext (congrArg Prod.fst e :) (by
    have e₁ : u ω / a = u ω' / a := congrArg Prod.fst e
    have e₂ := congrArg (·.2.1) e
    have z := fun y => Nat.div_le_div_right (c := b) (Nat.mul_div_le y a)
    have := z (u ω); have := z (u ω')
    simp only [Function.comp, e₁] at *; omega))).trans ((H_pair_le (h.comp _) r).trans (add_le_add_right (H_le r) _))
  have z := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M + 1 by positivity)
  rw [Fintype.card_fin, Nat.cast_succ] at this
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [show H ((· / a) ∘ u) = H (u · / a) from rfl, sq_nonneg (M : ℝ), Nat.cast_nonneg (α := ℝ) M]⟩
theorem fz_div {u : NameSampleSpace → ℕ} (h : Loc u) {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (l : a ≤ M * b) (l' : b ≤ M * a) :
    dist (FZ W (u · / a)) (FZ W (u · / b)) ≤ 2 + 2 * M := by
  linarith [dist_varFiltration_le (W := W) (Z := (u · / a)) (Z' := (u · / b)) (h.comp (· / a)) (h.comp (· / b)), H_div h ha hb l (funOf_refl _),
    H_div h hb ha l' (P := pair (u · / a) (u · / b)) fun _ _ e => congrArg Prod.swap e]
theorem fz_near [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Loc E) (h' : Loc E') (f : Γ → Θ) (f' : Δ → Θ) {N : ℕ} (c : card Γ ≤ N) (c' : card Δ ≤ N)
    {m : ℝ} (p : pr (fun ω => f (E ω) ≠ f' (E' ω)) ≤ m) (l : m * Real.log N ≤ 1) : dist (FZ W (f ∘ E)) (FZ W (f' ∘ E')) ≤ 4 := by
  have r : ∀ {Γ : Type} [Fintype Γ] (E : NameSampleSpace → Γ) (f : Γ → Θ), card Γ ≤ N → (Set.range (f ∘ E)).ncard ≤ N := fun E f c =>
    (Set.ncard_le_ncard (Set.range_comp_subset_range E f) (Set.finite_range f)).trans ((Finite.card_range_le f).trans (Nat.card_eq_fintype_card.trans_le c))
  have l := (mul_le_mul_of_nonneg_right p (Real.log_natCast_nonneg N)).trans l
  have a := (condEntropy_le_fano (h.comp f) (h'.comp f') (r E f c)).trans (add_le_add (bin_le _) l)
  have a' := (condEntropy_le_fano (h'.comp f') (h.comp f) (r E' f' c')).trans (add_le_add (bin_le _) (le_of_eq_of_le (congrArg (· * _) (prob_congr₂ fun _ => ne_comm)) l))
  have s := H_mono ((h'.comp f').pair (h.comp f)) (Z' := pair (f ∘ E) (f' ∘ E')) fun _ _ e => congrArg Prod.swap e
  have k : ∀ y : ℝ, y ≤ 4 → √y ≤ 2 := fun y l => Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
  exact (dist_varFiltration_le (h.comp f) (h'.comp f')).trans ((add_le_add (k _ (by linarith)) (k _ (by linarith))).trans (by norm_num))
theorem cell_iff {q N μ k : ℕ} [NeZero N] (e : N = μ * k) {u : ZMod N} (hu : q * u = 1) (q0 : 0 < q) (y y' : ZMod N) :
    q * (u * y).val / μ = q * (u * y').val / μ ↔ (y.val % q, y.val / μ) = (y'.val % q, y'.val / μ) := by
  have μ0 : 0 < μ := Nat.pos_of_mul_pos_right (e ▸ NeZero.pos N)
  have a : ∀ y : ZMod N, ∃ A < q, q * (u * y).val / μ = y.val / μ + k * A ∧ y.val / μ < k ∧ N * A + y.val ≡ 0 [MOD q] := fun y => by
    have z : N * (q * (u * y).val / N) + y.val = q * (u * y).val := by
      refine Eq.trans (congrArg _ ?_) (Nat.div_add_mod _ N)
      rw [← ZMod.val_natCast]; simp [← mul_assoc, hu]
    refine ⟨_, Nat.div_lt_of_lt_mul ((mul_comm _ _).trans_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) q0)), ?_, Nat.div_lt_of_lt_mul (e ▸ y.val_lt),
      z ▸ Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)⟩
    rw [← Nat.add_mul_div_left _ _ μ0, ← mul_assoc, ← e, add_comm, z]
  obtain ⟨A, l, a₁, a₂, a₃⟩ := a y
  obtain ⟨A', l', b₁, b₂, b₃⟩ := a y'
  rw [a₁, b₁, Prod.mk.injEq]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := congrArg (· % k) z
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a₂, Nat.mod_eq_of_lt b₂] at this
    obtain rfl : A = A' := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a₂) (by omega)
    exact ⟨Nat.ModEq.add_left_cancel' _ (a₃.trans b₃.symm), this⟩
  · rw [z.2, ((Nat.ModEq.add_right_cancel z.1 (a₃.trans b₃.symm)).cancel_left_of_coprime
      ((ZMod.isUnit_iff_coprime _ _).1 (.of_mul_eq_one _ hu))).eq_of_lt_of_lt l l']
theorem cell {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (a b : ℝ) {N μ μ' d M : ℕ} [NeZero N] {Z : NameSampleSpace → ZMod N}
    (uZ : JetTheory.Unif Z) {u : ZMod N} (hu : (p ^ d : ℕ) * u = 1) (hd : d ≤ w) (hb : 2 * b ≤ p) (dv : μ' ∣ N) (lo : p ^ w ≤ μ') (l : μ' ≤ M * (p ^ d * μ))
    (l' : p ^ d * μ ≤ M * μ') {m : ℝ} (hm : μ' / N + (p ^ w : ℕ) / μ' ≤ m) (hN : m * Real.log N ≤ 1) : ∃ E : NameSampleSpace → ZMod (p ^ w), JetTheory.Unif E ∧
      pr (fun ω => E ω ≠ JetTheory.rs _ (iv Z) ω) ≤ m ∧ dist (z1 𝒥 a b d E ⊞₂ FZ W fun ω => (Z ω).val / μ') (FZ W fun ω => (u * Z ω).val / μ) ≤
        √(1 + d * (Real.log p - om a b)) + (10 + 2 * M) := by
  have p0 := pow_pos (NeZero.pos p) d
  have μ0 : NeZero μ' := ⟨((NeZero.pos _).trans_le lo).ne'⟩
  obtain ⟨R, Y, uR, -, e₁⟩ := exists_split (Nat.le_of_dvd (NeZero.pos N) dv) uZ (Vars.indep_const uZ.1)
  obtain ⟨uR, uY, i⟩ := unif_pair_iff.1 uR
  obtain ⟨E₀, u₀, i₀, e₀⟩ := Vars.exists_res lo uR i
  obtain ⟨uE, iE⟩ := ShiftOrder.shift u₀ i₀ fun y => (μ' * y : ℕ)
  set E := fun ω => E₀ ω + (μ' * Y ω : ℕ)
  have g : ∀ P : NameSampleSpace → Prop, (∀ ω, E ω = (Z ω).val → Y ω = (Z ω).val / μ' → P ω) → pr (¬P ·) ≤ m := fun P h =>
    (Vars.prob_le_add₃ fun ω x y => by
      have x : (Z ω).val = (R ω).val + μ' * Y ω := by have := not_not.1 x; simp only [iv] at this; exact_mod_cast this
      exact not_not.2 (h ω (by rw [x, Nat.cast_add, ← not_not.1 y]) (by rw [x, Nat.add_mul_div_left _ _ μ0.pos, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]))).trans
      ((add_le_add e₁ e₀).trans hm)
  have c := (ZMod.card N).le
  have d₁ : dist (z1 𝒥 a b d E) (FZ W fun ω => (E ω).val % p ^ d) ≤ √(1 + d * (Real.log p - om a b)) := Real.le_sqrt_of_sq_le (by
    have n := (depthJetSum_laws 𝒥 (a := a) (b := b)).gram (fun _ : Unit => d) (fun _ => d) (fun _ => E) a b (unif_inst (unif_unit uE)) (fun _ => ⟨hd, hd⟩) hb
    have r := uE.1.comp fun y => (y.val : ZMod (p ^ d))
    have h := (H_mono r (Z' := fun ω => (E ω).val % p ^ d) fun _ _ e => (ZMod.natCast_eq_natCast_iff' _ _ _).1 e).trans (H_le r)
    rw [ZMod.card, Nat.cast_pow, Real.log_pow] at h
    rw [dist_sq_eq, inner_singleJetSum_mod_pow_eq 𝒥 uE hd hb, norm_sq_varFiltration (uE.1.funOf (funOf_comp E (·.val % p ^ d))), ← coneInner_self, z1, n]
    simp only [Finset.univ_unique, Finset.sum_singleton, min_self, max_self]
    linarith)
  have d₂ := fz_near (W := W) uY.1 uZ.1 Fin.val (·.val / μ') ((Fintype.card_fin _).trans_le (Nat.div_le_self _ _)) c (g _ fun _ _ => id) hN
  have d₃ := fz_near (W := W) (uE.1.pair uY.1) uZ.1 (fun y => (y.1.val % p ^ d, y.2.1)) (fun y => (y.val % p ^ d, y.val / μ')) (by
    rw [card_prod, ZMod.card, Fintype.card_fin]; exact (Nat.mul_le_mul_right _ lo).trans (Nat.mul_div_le _ _)) c
    (g _ fun ω x y => Prod.ext (by simp only [x, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hd)]) y) hN
  have d₄ := fz_div (W := W) (uZ.1.comp fun y => p ^ d * (u * y).val) μ0.pos (Nat.pos_of_mul_pos_left (μ0.pos.trans_le l)) l l'
  have e := (varFiltration_pair (W := W) (iE.mono (funOf_comp E (·.val % p ^ d)) (funOf_comp Y Fin.val))).1
  obtain ⟨k, dv⟩ := dv
  simp only [Function.comp_def, Nat.mul_div_mul_left _ _ p0] at d₂ d₃ d₄
  rw [varFiltration_congr (fun ω ω' => (cell_iff dv hu p0 (Z ω) (Z ω')).2) fun ω ω' => (cell_iff dv hu p0 _ _).1] at d₄
  have d₅ := (dist_box _ _ _ _).trans (add_le_add d₁ ((dist_comm _ _).trans_le d₂))
  rw [← e] at d₅
  have := (dist_triangle4 _ _ _ _).trans (add_le_add_three d₅ d₃ d₄)
  exact ⟨E, uE, g _ fun ω x _ => by simp [x, JetTheory.rs, iv], by linarith⟩

end JetModuleSystems.U
