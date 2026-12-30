import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open Filter Topology QuaternionForms Diagonal Finset
open Grand.Limit (Divisors)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {I ι : Type} [Fintype ι] {l : Filter I}

theorem exists_slow {c : I → ℕ} (lim : Tendsto c l atTop) {x : ℕ → I → ℝ≥0∞} (each : ∀ k, Tendsto (x k) l (𝓝 0)) : ∃ M ≤ c, Tendsto M l atTop ∧ Tendsto (fun i => x (M i) i) l (𝓝 0) := by
  have good (k : ℕ) : ∀ᶠ i in l, k ≤ c i ∧ x k i ≤ (k : ℝ≥0∞)⁻¹ := (lim.eventually_ge_atTop k).and ((each k).eventually_le_const (by simp))
  have slow : Tendsto (fun i => Nat.findGreatest (fun k => x k i ≤ (k : ℝ≥0∞)⁻¹) (c i)) l atTop := tendsto_atTop.2 fun k => (good k).mono fun _ h => Nat.le_findGreatest h.1 h.2
  exact ⟨_, fun _ => Nat.findGreatest_le _, slow, tendsto_nhds_bot_mono (ENNReal.tendsto_inv_nat_nhds_zero.comp slow)
    ((good 0).mono fun i h => Nat.findGreatest_spec (P := fun k => x k i ≤ (k : ℝ≥0∞)⁻¹) h.1 h.2)⟩

theorem exists_index_gauge_step_le {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {W : ι → ℕ → ℕ → Submodule R V} (mono : ∀ i, Monotone (W i).uncurry) (n M : ℕ) :
    ∃ k e : ℕ, n ≠ 0 → M ≠ 0 → k < n ∧ e < M ∧ ∀ i, n * G (W i (k + 1) e) (W i k e) ≤ M * ∑ i, G (W i n M) ⊥ ∧ M * G (W i (k + 1) (e + 1)) (W i (k + 1) e) ≤ ∑ i, G (W i n M) ⊥ := by
  by_cases pos : n ≠ 0 ∧ M ≠ 0; swap; exact ⟨0, 0, by tauto⟩
  obtain ⟨k, x, first⟩ := exists_plateau G (ι := Fin M × ι) (F := fun p k => W p.2 k p.1) (fun p a b l => mono p.2 (a := (a, _)) (b := (b, _)) ⟨l, le_rfl⟩) pos.1
  obtain ⟨e, y, second⟩ := exists_plateau G (F := (W · (k + 1))) (fun i a b l => mono i (a := (k + 1, a)) (b := (k + 1, b)) ⟨le_rfl, l⟩) pos.2
  have size {a b} (x : a ≤ n) (y : b ≤ M) : ∑ i, G (W i a b) ⊥ ≤ ∑ i, G (W i n M) ⊥ := sum_le_sum fun i _ => G.mono_left (mono i (a := (a, b)) (b := (n, M)) ⟨x, y⟩)
  exact ⟨k, e, fun _ _ => ⟨x, y, fun i => ⟨(first (⟨e, y⟩, i)).trans ((Fintype.sum_prod_type _).trans_le ((sum_le_sum fun b _ => size le_rfl b.2.le).trans_eq (by simp))),
    (second i).trans (size x le_rfl)⟩⟩⟩

theorem fades_of_mul {M : I → ℕ} {x : I → ℝ≥0∞} {m : ℝ≥0∞} (fin : m ≠ ∞) (lim : Tendsto M l atTop) (le : ∀ᶠ i in l, M i * x i ≤ m) : Tendsto x l (𝓝 0) :=
  have key : Tendsto (fun i => m * (M i : ℝ≥0∞)⁻¹) l (𝓝 0) := mul_zero m ▸ ENNReal.Tendsto.const_mul (ENNReal.tendsto_inv_nat_nhds_zero.comp lim) (.inr fin)
  tendsto_nhds_bot_mono key <|
    (le.and (lim.eventually_ne_atTop 0)).mono fun _ h => (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 h.2)) (.inr fin)).2 ((mul_comm ..).trans_le h.1)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {A : I → Native X} (L : ∀ i, (A i).Limit)

variable (l) in
structure IsPlateau (B : ι → ∀ i, ℕ → (A i).Sub) (N : ∀ i, ℕ → (A i).Sub) (Z : P → ℝ) (D : ι → I → P → ℝ) (k m w : I → ℕ) : Prop where
  step (β) : Tendsto (fun i => w i * 𝔤 ((L i).hull (B β i (k i + m i)) (D β i)) ((L i).hull (B β i (k i)) (D β i))) l (𝓝 0)
  torsion (β) : Tendsto (fun i => w i * 𝔤 ((L i).hull (B β i (k i + m i)) (D β i) ⊓ (L i).hull (N i (k i + m i)) (D β i)) ((L i).hull (N i (k i)) (D β i))) l (𝓝 0)
  deep (β) (a : ℕ) : Tendsto (fun i => 𝔤 ((L i).hull (B β i (k i + m i)) (D β i + a • Z)) ((L i).hull (B β i (k i + m i)) (D β i))) l (𝓝 0)

theorem exists_blocks {B : ι → ∀ i, ℕ → (A i).Sub} {N : ∀ i, ℕ → (A i).Sub} {F : ∀ i, (A i).Sub} {Y : ι → ∀ i, (L i).host.Sub} {Z : P → ℝ} {D : ι → I → P → ℝ} {c : I → ℕ} (m w : I → ℕ)
    (lim : Tendsto c l atTop) (pos : 0 ≤ Z) (some : ∀ i, w i ≠ 0) (mono : ∀ β i, Monotone (B β i) ∧ Monotone (N i)) (top : ∀ β i, B β i (w i * c i ^ 2 * m i) ≤ F i)
    (bounded : ∀ β, ∃ x : ℝ≥0, ∀ᶠ i in l, 𝔤 (Y β i) ⊥ ≤ x) (near : ∀ β (a : ℕ), Tendsto (fun i => 𝔤 ((L i).hull (F i) (D β i + a • Z)) (Y β i)) l (𝓝 0)) :
    ∃ k a : I → ℕ, (∀ᶠ i in l, k i + m i ≤ w i * c i ^ 2 * m i ∧ a i ≤ c i) ∧ IsPlateau l L B N Z (fun β i => D β i + a i • Z) k m w ∧
      ∀ β, Tendsto (fun i => 𝔤 ((L i).hull (F i) (D β i + a i • Z)) (Y β i)) l (𝓝 0) := by
  obtain ⟨M, le, slow, small⟩ := exists_slow (c := (c · |>.sqrt)) (tendsto_atTop.2 fun k => (lim.eventually_ge_atTop (k * k)).mono fun _ => Nat.le_sqrt.2)
    fun k => sum_const_zero (M := ℝ≥0∞) ▸ tendsto_finsetSum univ fun β _ => near β (k * k)
  replace small β := tendsto_nhds_bot_mono' small fun i => single_le_sum (f := fun β => 𝔤 ((L i).hull (F i) (D β i + (M i * M i) • Z)) (Y β i)) (fun _ _ => bot_le) (mem_univ β)
  have up {i β U V} {a b : ℕ} (x : U ≤ V) (y : a ≤ b) : (L i).hull U (D β i + a • Z) ≤ (L i).hull V (D β i + b • Z) :=
    ((L i).hull_mono x).trans (LatticeTranslates.spanned_mono (add_le_add_right (nsmul_le_nsmul_left pos y) _))
  let W i (p : ι × Bool) (k e : ℕ) := letI E := D p.1 i + (e * M i) • Z; (L i).hull (F i) E ⊓ (L i).hull (cond p.2 (B p.1) N i (k * m i)) E
  choose k e spec using fun i => exists_index_gauge_step_le 𝔤 (W := W i) (fun p _ _ l => inf_le_inf (up le_rfl (Nat.mul_le_mul_right _ l.2))
    (up (by cases p.2; exacts [(mono p.1 i).2 (Nat.mul_le_mul_right _ l.1), (mono p.1 i).1 (Nat.mul_le_mul_right _ l.1)]) (Nat.mul_le_mul_right _ l.2))) (w i * c i ^ 2) (M i)
  choose x bounded using bounded
  have size : ∀ᶠ i in l, ∑ p, 𝔤 (W i p (w i * c i ^ 2) (M i)) ⊥ ≤ ∑ p : ι × Bool, (1 + x p.1 : ℝ≥0∞) := (eventually_all.2 fun β => ((small β).eventually_le_const one_pos).and (bounded β)).mono
    fun i h => sum_le_sum fun p _ => (Gauge.mono_left _ inf_le_left).trans ((Gauge.triangle ..).trans (add_le_add (h p.1).1 (h p.1).2))
  have fin : ∑ p : ι × Bool, (1 + x p.1 : ℝ≥0∞) ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => by simp
  have all := (((lim.eventually_ne_atTop 0).and (slow.eventually_ne_atTop 0)).and size).mono fun i h => And.intro (spec i (mul_ne_zero (some i) (pow_ne_zero _ h.1.1)) h.1.2) h
  have first p : Tendsto (fun i => w i * 𝔤 (W i p (k i + 1) (e i)) (W i p (k i) (e i))) l (𝓝 0) := fades_of_mul fin lim <| all.mono fun i h =>
    (ENNReal.mul_le_mul_iff_right (a := c i) (Nat.cast_ne_zero.2 h.2.1.1) (by simp)).1 (le_of_eq_of_le (by push_cast; ring)
      ((h.1.2.2 p).1.trans (mul_le_mul' (Nat.cast_le.2 ((le i).trans (Nat.sqrt_le_self _))) h.2.2)))
  have low : ∀ᶠ i in l, k i * m i + m i ≤ w i * c i ^ 2 * m i ∧ e i * M i ≤ M i * M i := all.mono fun i h => ⟨Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ h.1.1, Nat.mul_le_mul_right _ h.1.2.1.le⟩
  refine ⟨k * m, e * M, low.mono fun i h => ⟨h.1, h.2.trans (Nat.le_sqrt.1 (le i))⟩, ⟨fun β => ?_, fun β => ?_, fun β a => fades_of_mul fin slow ?_⟩,
    fun β => tendsto_nhds_bot_mono (small β) (low.mono fun _ h => Gauge.mono_left _ (up le_rfl h.2))⟩
  · exact tendsto_nhds_bot_mono (first (β, true)) (low.mono fun i h => mul_le_mul_right (Gauge.mono _ (le_inf (up (((mono β i).1 h.1).trans (top β i)) le_rfl)
      (up ((mono β i).1 (Nat.succ_mul ..).ge) le_rfl)) inf_le_right) _)
  · exact tendsto_nhds_bot_mono (first (β, false)) (low.mono fun i h => mul_le_mul_right (Gauge.mono _ (inf_le_inf (up (((mono β i).1 h.1).trans (top β i)) le_rfl)
      (up ((mono β i).2 (Nat.succ_mul ..).ge) le_rfl)) inf_le_right) _)
  filter_upwards [all, low, slow.eventually_ge_atTop a] with i h low far
  rw [add_assoc, ← add_nsmul]; have far : e i * M i + a ≤ (e i + 1) * M i := by rw [Nat.succ_mul]; omega
  exact (mul_le_mul_right (Gauge.mono _ (le_inf (up (((mono β i).1 low.1).trans (top β i)) far) (up ((mono β i).1 (Nat.succ_mul ..).ge) far))
    (inf_le_right.trans (up ((mono β i).1 (Nat.succ_mul ..).le) le_rfl))) _).trans ((h.1.2.2 (β, true)).2.trans h.2.2)

end FormsAsCovers.Summit.Far.Wide
