import Gln.GaussianModel.Arakelov.Places.OperatorExponents
import Gln.GaussianModel.Arakelov.Places.Remainders

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology GaussianVarieties Setting Ground RankTwoForms.Planes Polynomial
open GaussianVarieties.Pascal hiding HasValue
open Maass.Reduction.ValuationRanks.Valuations (pol pol_neutral)

theorem comp_modByMonic {a b ρ ρ' : Qbar} (ne : a ≠ 0) (e : a * ρ + b = ρ') (f : Qbar[X]) (d : ℕ) :
    f.comp (C a * X + C b) %ₘ (X - C ρ) ^ d = (f %ₘ (X - C ρ') ^ d).comp (C a * X + C b) := by
  have monic (ρ : Qbar) := (monic_X_sub_C ρ).pow d
  refine (div_modByMonic_unique (C a ^ d * (f /ₘ (X - C ρ') ^ d).comp (C a * X + C b)) _ (monic ρ) ⟨?_, ?_⟩).2
  · conv_rhs => rw [← modByMonic_add_div f ((X - C ρ') ^ d)]
    rw [add_comp, mul_comp, pow_comp, ← mul_assoc, ← mul_pow]; congr 3; simp [← e]; ring
  obtain z | z := eq_or_ne (f %ₘ (X - C ρ') ^ d) 0
  · simp [z]
  exact degree_lt_degree (by simpa [natDegree_comp, ne] using natDegree_lt_natDegree z (degree_modByMonic_lt f (monic ρ')))

variable [Ground] {M : Width τ} [M.Linear] {f : τ → Qbar[X]} {k d : τ → ℕ} {c δ : ℝ} {ρ : Qbar}

variable (M) in
def bits (c : ℝ) : L.Div := (c * (M.scale * Real.log 2)) • matrices.infty

omit [M.Linear] in
theorem size_bits {c c' x y} (h : matrices.Size (bits M c) x) (k : matrices.Size (bits M c') y) : matrices.Size (bits M (c + c')) fun i => x i * y i := by
  simpa only [bits, add_mul, add_smul] using h.mul k

theorem coeffs_pow {b : ℤ} (unit : |b| = 1) (l : ∀ᶠ i in τ.𝒰, k i ≤ M i) : Coeffs (matrices.Size (bits M 1)) fun i => (X + C (b : Qbar)) ^ k i := fun n => by
  simp only [coeff_X_add_C_pow]
  have := (matrices.size_int_le b).trans_eq (by rw [← Int.cast_abs, unit, Int.cast_one, Real.log_one, zero_smul])
  simpa [bits, sup_eq_right.2 this] using (Maass.AllFields.SizeOn.pow_le (W := matrices) (Z := .univ) b M.ratio_scale (k := fun i => k i - n i) (l.mono (by omega))).mul
    (.choose M.ratio_scale l n)

theorem coeffs_rem (h : Coeffs (matrices.Size (bits M c)) f) (l : ∀ᶠ i in τ.𝒰, (f i).natDegree ≤ M i) (d : τ → ℕ) :
    Coeffs (matrices.Size (bits M (c + 1 + 1))) fun i => f i %ₘ (X - C 1) ^ d i := by
  have shift {c f} (b : ℤ) (unit : |b| = 1) (h : Coeffs (matrices.Size (bits M c)) f) (l : ∀ᶠ i in τ.𝒰, (f i).natDegree ≤ M i) :
      Coeffs (matrices.Size (bits M (c + 1))) fun i => (f i).comp (X + C (b : Qbar)) :=
    (Coeffs.sum (f := fun i j => C ((f i).coeff j) * (X + C (b : Qbar)) ^ j) (k := M) Width.Linear.short fun j l n => by
      simpa only [coeff_C_mul] using size_bits (h j) (coeffs_pow unit l n)).congr (l.mono fun i l => (eval₂_eq_sum_range' _ (Nat.lt_succ_of_le l) _).symm)
  refine (shift (-1) rfl ((shift 1 rfl h l).cut d) (l.mono fun i l => natDegree_modByMonic_le_left.trans (by rwa [natDegree_comp, natDegree_X_add_C, mul_one]))).congr (.of_forall fun i => ?_)
  have := comp_modByMonic (a := 1) (b := 1) (ρ := 0) (ρ' := 1) one_ne_zero (by simp) (f i) (d i)
  simp at this; simp [this, comp_assoc]

theorem exists_inverse (fit : ∀ i, 2 * d i ≤ M i) : ∃ b : τ → ℕ → Qbar[X], (∀ k : τ → ℕ, Coeffs (matrices.Size (bits M 4)) fun i => b i (k i)) ∧
    ∀ i k, (b i k).degree < M i ∧ (X ^ (M i - d i) ∣ b i k ∧ (b i k ≠ 0 → k < d i)) ∧ b i k %ₘ (X - C 1) ^ d i = if k < d i then X ^ k else 0 := by
  let g i : Qbar[X] := ∑ j ∈ .range (d i + 1), X ^ (d i - j) * (C ((M i).choose j * (-1) ^ j : Qbar) * (X + C ((-1 : ℤ) : Qbar)) ^ j)
  have size : Coeffs (matrices.Size (bits M (1 + 1))) g := .sum ((Width.Linear.short (Q := M)).mono (.of_forall (by grind))) fun j l => .X_pow_mul (fun n => by
    simp only [coeff_C_mul]
    have := Maass.AllFields.SizeOn.choose (W := matrices) (Z := .univ) M.ratio_scale (.of_forall fun _ => le_rfl) j
    refine size_bits ?_ (coeffs_pow rfl (l.mono (by grind)) n)
    simp only [neg_one_pow_eq_ite, mul_ite, mul_one, mul_neg, bits, one_mul]
    exact SumClosed.ite (P := matrices.Size _) (fun _ => this) fun _ => SumClosed.neg this) _
  refine ⟨fun i k => if k < d i then X ^ (M i - d i) * (X ^ k * g i %ₘ (X - C 1) ^ d i) else 0, fun k n => ?_, fun i k => ?_⟩
  · simp only [show ∀ (p : Prop) [Decidable p] (f : Qbar[X]) n, (if p then f else 0).coeff n = if p then f.coeff n else 0 by intros; split <;> rfl]
    refine SumClosed.ite (P := matrices.Size _) (p := fun i => k i < d i) (fun l => ?_) fun _ => SumClosed.zero
    convert (coeffs_rem (size.X_pow_mul k) (l.mono fun i l => ?_) d).X_pow_mul (fun i => M i - d i) n; norm_num
    have : (g i).natDegree ≤ d i := natDegree_sum_le_of_forall_le _ _ fun j m => by
      grw [natDegree_mul_le, natDegree_C_mul_le, natDegree_X_pow, natDegree_pow_X_add_C]; grind
    grw [natDegree_mul_le, natDegree_X_pow, this, ← fit]; omega
  have monic := (monic_X_sub_C (1 : Qbar)).pow (d i)
  specialize fit i; dsimp only; split_ifs with l; swap; simp
  refine ⟨?_, ⟨dvd_mul_right .., fun _ => l⟩, .trans (modByMonic_eq_of_dvd_sub monic ?_) ((modByMonic_eq_self_iff monic).2 (by simpa [-map_one]))⟩
  · rw [degree_mul, degree_X_pow]
    exact (WithBot.add_lt_add_left (by simp) (degree_modByMonic_lt _ monic)).trans_eq (by simp [-map_one]; norm_cast; omega)
  obtain ⟨q, e⟩ : (X - C 1) ^ d i ∣ 1 - X ^ (M i - d i) * g i := by
    have := add_pow (-(X - C 1) : Qbar[X]) X (M i)
    rw [show (-(X - C 1) + X : Qbar[X]) = 1 by simp, one_pow, ← Finset.sum_range_add_sum_Ico _ (show d i + 1 ≤ _ by omega)] at this
    rw [show X ^ (M i - d i) * g i = ∑ j ∈ .range (d i + 1), (-(X - C 1)) ^ j * X ^ (M i - j) * ((M i).choose j : Qbar[X]) from (Finset.mul_sum ..).trans
      (Finset.sum_congr rfl fun j m => by rw [show M i - j = M i - d i + (d i - j) by grind, neg_pow (X - _)]; simp; ring), sub_eq_of_eq_add' this]
    exact Finset.dvd_sum fun j m => ((pow_dvd_pow_of_dvd_of_le (dvd_neg.2 dvd_rfl) (by grind)).mul_right _).mul_right _
  exact ⟨-(X ^ k * q) - X ^ (M i - d i) * (X ^ k * g i /ₘ (X - C 1) ^ d i), by
    linear_combination X ^ (M i - d i) * modByMonic_add_div (X ^ k * g i) ((X - C 1) ^ d i) - X ^ k * e⟩

def reference (𝔉 : Frame matrices M) (ρ : Qbar) (δ : ℝ) : L.Map Unit Unit :=
  (𝔉.act fun i => matrixOf (M i) (remainder ρ (M.len δ i))) * (1 - 𝔉.act fun i => matrixOf (M i) (remainder 0 (M i - M.len δ i)))

theorem exists_factors (𝔉 : Frame matrices M) (ne : ρ ≠ 0) (m : δ ∈ Set.Ioc 0 2⁻¹) : ((reference 𝔉 ρ δ).Mor 0 fun _ => bits M 2 + M.scale • (matrices.size ρ ⊔ 0)) ∧
    ∃ A B, Entries (matrices.Size (bits M 2 + ((δ + δ) * M.scale) • (matrices.size ρ⁻¹ ⊔ 0))) A ∧
      Entries (matrices.Size (bits M 4 + ((δ + δ) * M.scale) • (matrices.size ρ ⊔ 0))) B ∧ reference 𝔉 ρ δ = num matrices (ρ ^ M ·) * 𝔉.act A ∧
        𝔉.act A * 𝔉.act B = 𝔉.act fun i => matrixOf (M i) (remainder 0 (M.len δ i)) := by
  have r := M.ratio_len m.1.le
  have fit i : 2 * M.len δ i ≤ M i := by
    have : (M.len δ i : ℝ) ≤ δ * M i := Nat.floor_le (mul_nonneg m.1.le (by simp))
    grw [m.2] at this; rify; linarith
  unfold reference; generalize M.len δ = d at r fit
  obtain ⟨b, size, spec⟩ := exists_inverse fit
  let a i (u w : ℕ) : Qbar := if M i - d i ≤ w then (X ^ w %ₘ (X - C 1) ^ d i).coeff u else 0
  have small (u w : τ → ℕ) (l : ∀ᶠ i in τ.𝒰, w i < M i) : matrices.Size (bits M 2) fun i => a i (u i) (w i) := SumClosed.ite (P := matrices.Size _) (fun _ => by
    simpa only [zero_add, one_add_one_eq_two, Int.cast_one, Nat.cast_one, C_1, mul_one] using coeffs_rem (M := M) (c := 0) ((Coeffs.const (x := fun _ => 1) (by simpa [bits] using .const 1)).X_pow_mul w)
      (l.mono fun _ l => by simpa using l.le) d u) fun _ => SumClosed.zero
  have support {i u w} (h : a i u w ≠ 0) : M i - d i ≤ w ∧ u < d i := (ite_ne_right_iff.1 h).imp_right fun h => by
    simpa [-map_one] using (le_degree_of_ne_zero h).trans_lt (degree_modByMonic_lt _ ((monic_X_sub_C 1).pow _))
  have two := M.ratio_N (M.ratio_add r r)
  have A := Entries.of_nat (P := matrices.Size _) (m := M) (n := M) (fun i u w => a i u w * ρ⁻¹ ^ min (M i - w + u) (d i + d i))
    fun u w _ l => (small u w l).mul (.pow_le _ two (.of_forall fun _ => min_le_right ..))
  have B := Entries.of_nat (P := matrices.Size _) (m := M) (n := M) (fun i w u => (b i u).coeff w * ρ ^ min (M i - w + u) (d i + d i))
    fun w u _ _ => (size u w).mul (.pow_le _ two (.of_forall fun _ => min_le_right ..))
  have R := Entries.of_nat (P := matrices.Size _) (m := M) (n := M) (fun i u w => a i u w * ρ ^ (w - u))
    fun u w _ l => (small u w l).mul (.pow_le _ M.ratio_scale (l.mono (by omega)))
  have cut (n k : ℕ) : matrixOf n (remainder (0 : Qbar) k) = .diagonal fun u => if u.1 < k then 1 else 0 := by
    ext u w : 1; simp [matrixOf, remainder, coeff_modByMonic_X_pow, Matrix.diagonal_apply, Fin.ext_iff]; split_ifs <;> rfl
  have p : Entries Adm fun i => matrixOf (M i) (remainder ρ (d i)) := (step_eq_check 𝔉 (some ρ) r).1
  have q : Entries Adm fun i => matrixOf (M i) (remainder 0 (M i - d i)) :=
    (step_eq_check 𝔉 (some 0) (M.exists_ratio (C := 1) (n := fun i => M i - d i) (by simp)).choose_spec).1
  have e : (𝔉.act fun i => matrixOf (M i) (remainder ρ (d i))) * (1 - 𝔉.act fun i => matrixOf (M i) (remainder 0 (M i - d i))) =
      𝔉.act fun i => .of fun u w => a i u w * ρ ^ (w.1 - u) := by
    have := 𝔉.act_add (Entries.one.sub q) q
    simp only [sub_add_cancel, 𝔉.act_one] at this
    rw [sub_eq_of_eq_add this, ← 𝔉.act_mul p (Entries.one.sub q)]
    congr; ext i u w : 2
    have := congrArg (coeff · u) (comp_modByMonic (b := 0) (ρ := 1) ne (show _ = ρ by simp) (X ^ w.1) (d i))
    simp only [C_0, add_zero, comp_C_mul_X_coeff] at this
    rw [pow_comp, X_comp, mul_pow, ← C_pow, C_mul', smul_modByMonic, coeff_smul, smul_eq_mul, ← div_eq_iff (pow_ne_zero _ ne)] at this
    rw [cut, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.mul_diagonal, Matrix.of_apply, show matrixOf _ (remainder ρ (d i)) u w = (X ^ w.1 %ₘ (X - C ρ) ^ d i).coeff u from rfl, ← this]
    trans a i u w * (ρ ^ w.1 / ρ ^ u.1)
    · simp only [a]; split_ifs <;> first | omega | ring
    by_cases z : a i u w = 0; simp [z]
    rw [pow_sub₀ _ ne (by have := support z; have := fit i; omega), div_eq_mul_inv]
  refine ⟨e ▸ 𝔉.mor_act R, _, _, A, B, ?_, ?_⟩
  · rw [e, ← act_smul 𝔉 (.pow ρ Width.Linear.short) A.adm]; congr; ext i u w : 2
    by_cases z : a i u w = 0; simp [z]
    have := support z; have := fit i
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [mul_left_comm, inv_pow, ← pow_sub₀ _ ne (by omega)]; congr 2; omega
  rw [← 𝔉.act_mul A.adm B.adm]; congr; ext i u k : 2
  obtain ⟨deg, dvd, rem⟩ := spec i k
  have := sum_monomials (lcoeff Qbar u ∘ₗ modByMonicHom ((X - C 1) ^ d i)) deg
  simp only [LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply] at this
  trans (b i k %ₘ (X - C 1) ^ d i).coeff u * (ρ⁻¹ ^ u.1 * ρ ^ k.1)
  · rw [← this, Finset.sum_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases z : (b i k).coeff w = 0; simp [z]
    have l : M i - d i ≤ w := not_lt.1 (mt (X_pow_dvd_iff.1 dvd.1 w) z)
    have l' : k < d i := dvd.2 fun e => by simp [e] at z
    rw [show (X ^ w.1 %ₘ (X - C 1) ^ d i).coeff u = a i u w by simp only [a, l, ↓reduceIte]]
    by_cases z : a i u w = 0; simp [z]
    have := support z
    simp only [Matrix.of_apply]; rw [min_eq_left (by omega), min_eq_left (by omega)]; simp only [inv_pow, pow_add]; field_simp
  rw [rem, cut]; obtain rfl | n := eq_or_ne u k <;> split <;> simp [*, Fin.val_inj]

theorem exists_size_le (s ρ) : ∃ C : ℝ, ∀ z, (spot s).1 z ≠ 0 → (matrices.size ρ ⊔ 0).1 z ≤ C * (spot s).1 z := by
  obtain ⟨k, m⟩ := Motives.Fields.exists_mem_layer ρ
  obtain ⟨D, h⟩ := matrices.exists_rat_le (algebraMap (Motives.Fields.layer k) _) (-Logs.logs ⟨ρ, m⟩)
  rw [_root_.map_neg, ← matrices.size_eq, le_neg, ← _root_.map_neg] at h
  obtain ⟨C, le⟩ := exists_le_spot s (.divisor (-D))
  exact ⟨max C 0, fun z m => by rw [max_mul_of_nonneg _ _ (spot_nonneg s z), zero_mul]; exact max_le_max_right 0 ((h z).trans (le z m))⟩

structure Resembles {s v} (o : Over s v) (δ θ c : ℝ) (M : Width τ) (ρ : Qbar) (y : L.Map Unit Unit) : Prop where
  le (e) : (powers o).r (e * M.scale) (num matrices (ρ ^ M ·)) ≤ 0 → (powers o).r ((e - c) * M.scale) y ≤ θ
  ge (e) : (powers o).r (e * M.scale) (num matrices (ρ⁻¹ ^ M ·)) ≤ 0 → δ ≤ (powers o).r ((c - e) * M.scale) y + θ

theorem resembles_reference (s) (ne : ρ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ {v} (o : Over s v) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), 0 < M.scale → Resembles o δ 0 6 M ρ (reference 𝔉 ρ δ) := by
  have key (ρ : Qbar) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {v} (o : Over s v) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M) {c A}, c ∈ Set.Icc 0 4 →
      Entries (matrices.Size (bits M c + ((δ + δ) * M.scale) • (matrices.size ρ ⊔ 0))) A → (powers o).r (-5 * M.scale) (𝔉.act A) ≤ 0 := by
    obtain ⟨C, le⟩ := exists_size_le s ρ
    have : ∀ᶠ δ in 𝓝 (0 : ℝ), (δ + δ) * C < 1 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with δ small (pos : 0 < δ) v o M _ 𝔉 c A ⟨c0, c4⟩ size
    refine r_act o 𝔉 fun x m => (size m).mono_on le_top fun z m => ?_
    have p : 0 ≤ (spot s).1 z := spot_nonneg s z; have q := M.scale_nonneg; have p' : 0 ≤ (spot none).1 z := spot_nonneg _ z
    have l : (spot none).1 z ≤ (spot s).1 z := by rw [spot_apply m]; split <;> simp [p]
    change c * (M.scale * Real.log 2) * (spot none).1 z + (δ + δ) * M.scale * (matrices.size ρ ⊔ 0).1 z ≤ -(-5 * M.scale) * (spot s).1 z
    grw [le z m, l, c4, Real.log_le_sub_one_of_pos two_pos]; nlinarith [mul_nonneg p q]
  filter_upwards [key ρ, key ρ⁻¹, Ioc_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by simp)] with δ p q m v o M _ 𝔉 pos
  obtain ⟨-, A, B, a, b, eq, inv⟩ := exists_factors 𝔉 ne m
  replace a := q o 𝔉 (by norm_num) a; replace b := p o 𝔉 (by simp) b
  refine ⟨fun e h => ?_, fun e h => ?_⟩
  · rw [eq]; exact (r_mul o h a (by linarith)).trans (by simp)
  have : num matrices (ρ⁻¹ ^ M ·) * reference 𝔉 ρ δ * 𝔉.act B = _ := .trans (by
    rw [eq, ← mul_assoc, ← num_mul (.pow _ Width.Linear.short) (.pow _ Width.Linear.short)]; simp [ne, num_one]) inv
  have le := r_mul o (r_mul o h (le_refl ((powers o).r ((6 - e) * M.scale) (reference 𝔉 ρ δ))) le_rfl) b (show M.scale ≤ _ by linarith)
  have graph := graph_remainder 𝔉 0 (M.ratio_len m.1.le)
  rw [this] at le; generalize 𝔉.act (fun i => matrixOf (M i) (remainder 0 (M.len δ i))) = P at le graph
  have rel {x y} := Lin.Map.rel_graph.symm.trans (graph ▸ rel_idem : P.graph.Rel x y ↔ y ∈ step 𝔉.toActs (none, δ) ∧ x - y ∈ step 𝔉.toActs (some 0, δ))
  have fix {x} (m : x ∈ step 𝔉.toActs (none, δ)) : P x = x := rel.2 ⟨m, by simp⟩
  rw [(powers o).r_proj (pol_neutral (graph.symm.subst (motive := (Neutral ·)) (Class.inf _ (Class.comap _ (neutral_step 𝔉 rfl _)) (Class.comap _ (neutral_step 𝔉 rfl _))))).le
    (fun _ => fix (rel.1 rfl).1) pos] at le
  have := rk_mono (show step 𝔉.toActs (none, δ) ≤ P.range from fun x m => Lin.Map.mem_image.2 ⟨x, trivial, fix m⟩)
  simp only [rk_step, Option.elim, clamp, min_eq_left (m.2.trans two_inv_lt_one.le), max_eq_right m.1.le] at this; linarith

end Arakelov.Places
