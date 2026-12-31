import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.MidpointTopDigit
import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.BlindCoordinateRemoval
import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Translations
import Gln.GaussianModel.FiniteCovers.Companions.PolynomialCoefficients

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Real
open FiniteCoverTheory.Rigid hiding push
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) (k : ℕ)

def first (j : ℕ) : (Fin B.s → ZMod (ℓ ^ k)) →+ {i : Fin B.s // i.1 < j} → ZMod (ℓ ^ k) := .mk' (· ∘ Subtype.val) fun _ _ => rfl

def low (j : ℕ) : L.SubspaceFlag := B.R.flag fun x => first B k j ((B.adic k).lift.read x)

theorem reads_first (j) : Reads (fun x => first B k j ((B.adic k).lift.read x)) (k * Fintype.card {i : Fin B.s // i.1 < j}) :=
  (B.adic k).lift.reads_hom _ (by rw [(first B k j).range_eq_top.2 Subtype.val_injective.surjective_comp_right, AddSubgroup.card_top]; simp [pow_mul])

theorem card_first (j) : k * Fintype.card {i : Fin B.s // i.1 < j} ≤ k * B.s := Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))

theorem first_eq {j a b} : first B k j a = first B k j b ↔ ∀ i : Fin B.s, i.1 < j → a i = b i := by simp [first, funext_iff]

theorem dependsOn_shift (i ζ) : DependsOn (B.shift k 0 i ζ) (B.adic k).digits := fun _ _ e => by simp [Box.shift, (B.adic k).dependsOn e]

theorem lifts_adic (price N) [NeZero N] {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in atTop, Lifts (B.Y price N k n) (B.Y price N 0 n) (low B k B.s) δ := by
  filter_upwards [(slack_arbitrarily_small B.c).eventually_le_const p] with n small
  rw [low, B.R.flag_of_digits (T := (B.adic k).digits.image .inr) fun x y => by
    simp only [first_eq, Fin.is_lt, forall_const]; rw [← funext_iff, Boxes.Register.read_eq]; simp [Set.EqOn]]
  unfold Box.Y; rw [marks_zero]
  exact lifts T price p B.bddFlags_marks (B.M.bddFlags_marks B.c _ .zero) (B.R.neutral_q _)
    (fun ζ => B.M.liesOn_marks (S := Set.range .inl) (δ := 0) (K := ∅) B.c _ (dependsOn_const _)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; exact ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) (by simp))
    ((liesOn_ones _ _).compl (by simp [Set.disjoint_left])) (fun _ => pair_mark_nonneg B.c (B.M.plain (B.isShift k 0) ..) (by simp))
    fun ζ _ => le_trans (by simpa [Box.marks, Box.shifted] using
      (B.M.d2_marks_controls (N := N) (n := n) (t := 1) B.c (fun _ => 1) .zero ((dependsOn_const _).mono (Set.empty_subset _))
        (dependsOn_shift B k () ζ) (inv_le_one_of_one_le₀ (one_le_sqrt.2 (mod_cast NeZero.pos N))))) small

theorem mid_low (price N n) [NeZero N] (h z ω) {i : Fin B.s} {v : B.Vec} {c} (u : IsUnit c) (e : residue k v.2 = Pi.single i c) :
    mid T (B.Y price N k n) (low B k (i + 1)) h z ω ≤ mid T (B.Y price N k n) (low B k i) h z ω +
      (moved ω.2 (D.thick h (Z.pos z) ω) (B.Y price N k n z) (B.autOfVec k n v) +
        moved ω.2 (D.thick h (Z.pos z) ω) (B.Y price N k n (z * T.θ ω)) (B.autOfVec k n v)) / 2 * √(k * B.s : ℕ) := by
  obtain ⟨c, rfl⟩ := u
  have off := Boxes.Register.off_read (B.disjoint_digits_adic_digits k)
  let γ := control ((B.pushControl k).move fun u => -((B.adic k).read u i * c⁻¹.1))
  have fixed (z) : B.R.gate γ • B.Y price N k n z = B.Y price N k n z := (B.aut_Y _ z).trans <| congrArg (T.mixed _ · 0 z) <| funext₂ fun _ ζ =>
    (B.c.toLead.digits_lemma1 ..).trans <| congrArg _ <| funext fun x => by simp only [γ, control_inr, Box.shift, off.move, smul_zero]; rfl
  have same (a z τ) : moved ω.2 a (B.Y price N k n z) (B.R.gate γ * τ) ≤ moved ω.2 a (B.Y price N k n z) τ :=
    (map_mul_le_add ..).trans (by simp [moved_apply, fixed])
  have apart : ((B.adic k).lift.digits : Set SlidingFunctions.Digit) ⊆ (↑(B.pushControl k).lift.digits)ᶜ :=
    (Finset.disjoint_coe.2 ((Finset.disjoint_map _).2 (B.disjoint_digits_adic_digits k))).subset_compl_left
  have dep : DependsOn (fun x => first B k i ((B.adic k).lift.read x)) (↑(B.pushControl k).lift.digits)ᶜ :=
    fun _ _ e => congrArg _ ((B.adic k).lift.dependsOn.mono apart e)
  have read (x) : (B.adic k).lift.read (pull (γ * B.gate k n v) x) = Function.update ((B.adic k).lift.read x) i ((B.pushControl k).lift.read x * c) := by
    simp only [γ, Box.gate, Boxes.Register.lift_read, pull_mul, control_inr, push_controls, e, off.move,
      Boxes.Register.read_move (B.adic_off_comp_read (· • (Pi.single i c.1 : Fin B.s → _))), Boxes.Register.read_move (off.comp fun a => -(a i * c⁻¹.1))]
    funext j; obtain rfl | n := eq_or_ne j i; simp [add_mul]; simp [n]
  have image : (B.R.gate γ * B.autOfVec k n v) • low B k (i + 1) = low B k i + B.R.flag (B.pushControl k).lift.read := by
    rw [Box.autOfVec, ← map_mul, low, B.R.digits_lemma1 (reads_first ..), low, ← (B.R.flag_indep (reads_first B k i) (B.pushControl k).lift.reads
      ((reads_first B k i).pair (B.pushControl k).lift.reads dep (by simpa only [compl_compl] using (B.pushControl k).lift.dependsOn))).1]
    refine B.R.flag_congr fun x y => ?_
    simp only [read, Prod.mk.injEq, first_eq, ← c.mul_left_inj (b := (B.pushControl k).lift.read x)]
    exact ⟨fun h => ⟨fun j l => by simpa only [Function.update_of_ne (Fin.ne_of_lt l)] using h j (by omega),
      by simpa only [Function.update_self] using h i (by simp)⟩, fun h j l => by
        simp only [Function.update_apply]; split_ifs with q; exacts [h.2, h.1 j (by omega)]⟩
  have lies (z) : LiesOn B.R (↑(B.pushControl k).lift.digits)ᶜ (B.Y price N k n z) := T.on_mixed _ B.bddFlags_marks 0 z fun i _ ζ =>
    B.M.liesOn_marks B.c _ (dependsOn_shift B k i ζ) (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp) (by simp)
      fun j m => apart (by simpa using m)
  unfold mid
  grw [mid_le_aut _ _ _ _ _ (B.R.gate γ * B.autOfVec k n v), image, low, low, B.R.norm_flag (reads_first ..), same, same, card_first,
    midRampPairing_add_disjoint_right _ _ (lies _) (lies _) (B.R.on_flag (reads_first ..) dep)
      (LiesOn.compl (B.R.on_flag (B.pushControl k).lift.reads (B.pushControl k).lift.dependsOn) disjoint_compl_right), B.mean_Y, B.mean_Y]
  simp

theorem exists_relation (c : ℕ → ℤ) (e m : ℕ) : ∃ (b : ℕ → ℤ) (E : ℕ → ℕ), (∀ i < e + (e + 1), E i ≤ m + e ∧ ∃ j, |(b i : ℝ)| = |(c j : ℝ)|) ∧
    ∀ {A : Type} [AddCommGroup A] (F : ℕ → A), ∑ i ∈ .range (e + 1), c i • F (m + 1 + i) = ∑ i ∈ .range (e + 1), c i • F i →
      c 0 • F 0 = ∑ i ∈ .range (e + (e + 1)), b i • F (E i + 1) := by
  refine ⟨fun i => if i < e then -c (i + 1) else c (i - e), fun i => if i < e then i else m + (i - e), fun i l => ?_, fun F h => ?_⟩
  · dsimp only; split_ifs; exacts [⟨by omega, i + 1, by simp⟩, ⟨by omega, _, rfl⟩]
  rw [Finset.sum_range_add, Finset.sum_congr rfl (g := fun i => -(c (i + 1) • F (i + 1))) (by simp +contextual)]
  simp only [add_lt_iff_neg_left, not_lt_zero, ite_false, add_tsub_cancel_left, add_right_comm m _ 1]
  rw [h, Finset.sum_range_succ']; simp

theorem exists_cosets : ∃ v > 0, ∀ σ ξ, ∃ O ⊆ unitBand Z ξ, MeasurableSet O ∧ v ≤ volume.real O ∧ ∀ z ∈ O, σ⁻¹ * T.galois z ∈ B.level k := by
  have o : IsOpen (Z.pos ⁻¹' Set.Ioo 0 1 ∩ T.galois ⁻¹' B.level k) :=
    (isOpen_Ioo.preimage (by fun_prop)).inter ((B.isOpen_level k).preimage T.galois.continuous)
  refine ⟨_, ENNReal.toReal_pos (o.measure_ne_zero volume ⟨Z.real 2⁻¹, by norm_num [Packets.galois_real]⟩)
    (measure_ne_top_of_subset (s := unitBand Z 0) (fun z m => by simpa [unitBand] using Set.Ioo_subset_Ico_self m.1) (by simp)), fun σ ξ => ?_⟩
  obtain ⟨g, rfl⟩ := T.surjective σ
  refine ⟨_, fun z m => ?_, o.measurableSet.preimage (measurable_const_mul (Z.real (Z.pos g - ξ) * g⁻¹)), by rw [Measure.real, measure_preimage_mul],
    fun z m => by simpa [Packets.galois_real] using m.2⟩
  have := m.1; simp only [Set.mem_preimage, Z.pos_mul, Z.pos_real, Z.pos_inv] at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem residue_act {σ τ} (h : σ⁻¹ * τ ∈ B.level k) (w) : residue k (B.act τ *ᵥ w) = residue k (B.act σ *ᵥ w) := by
  rw [residue_mulVec, residue_mulVec]; exact congrArg (· *ᵥ _) ((MonoidHom.eq_iff _).2 h)

theorem exists_unit (price N) [NeZero N] (h : ℝ) {ε : ℝ} (pε : 0 < ε) : ∃ m, ∀ᶠ n : ℕ in atTop, ∀ z ∈ unitBand Z √n, ∀ᵐ ω ∂window D 1 √n, ∃ c : ℤ,
    IsUnit (c : ZMod (ℓ ^ k)) ∧ moved ω.2 (D.thick h (Z.pos z) ω) (B.Y price N k n z) (B.autOfVec k n (c • B.vector k n z)) ≤ ε ∧
      moved ω.2 (D.thick h (Z.pos z) ω) (B.Y price N k n (z * T.θ ω)) (B.autOfVec k n (c • B.vector k n z)) ≤
        ε + 2 * ((B.r + (B.r + 1) : ℕ) * spread T (B.Y price N k n) m h z ω) := by
  have := (B.level k).quotient_finite_of_isOpen (B.isOpen_level k)
  obtain ⟨m, em⟩ := Nat.exists_eq_succ_of_ne_zero (B.level k).index_ne_zero_of_finite
  obtain ⟨C, C₁, C₂⟩ := exists_ge_ge (2 * (m + B.r + 2) : ℝ) (1 + (B.a * B.r : ℕ) * 2)
  refine ⟨m + B.r + 1, ?_⟩
  filter_upwards [B.fixes N k price C pε, B.relation N k price C (2 * B.r + 1) pε, Box.eventually_le_exp (2 ^ B.r) 2 (B.a * B.r),
    tendsto_root.eventually (eventually_primes B.weil.poly), tendsto_root.eventually_gt_atTop (log ℓ), tendsto_root.eventually_ge_atTop 1]
    with n fixes relation size poly away one z ⟨z₁, z₂⟩
  filter_upwards [SlidingFunctions.Box.ae_window D 1 √n, SlidingFunctions.Box.window_ae (Q := fun ω => T.InClass ω.1 (T.θ ω)) (Packets.ae_inClass T)] with ω ⟨w₁, w₂⟩ cls
  obtain ⟨Q, weil, obeys⟩ := poly ω.1 w₁
  have deg := weil.natDegree_le
  have coeff (j) : |(Q.coeff j : ℝ)| ≤ exp (C * √n) := by grw [weil.abs_coeff_le_pow ω.1.2.one_le, size _ (mod_cast ω.1.2.pos) (by linarith), C₂]
  have pos {j} (l : j ≤ m + B.r + 1) : Z.pos (z * T.θ ω ^ j) ∈ Set.Icc (√n / 2) (C * √n) := by
    rw [Z.pos_mul, Z.pos_pow, T.pos_θ]; refine ⟨le_add_of_le_of_nonneg (by linarith) (by positivity), ?_⟩
    grw [l, ← C₁, show log ω.1 ≤ 2 * √n by linarith]; push_cast; linarith
  have unit : IsUnit (Q.coeff 0 : ZMod (ℓ ^ k)) := (ZMod.coe_int_isUnit_iff_isCoprime ..).2 <| by
    push_cast; exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 (weil.not_dvd (ℓ := ℓ) ω.1.2 Fact.out fun e => away.not_ge (e ▸ w₁))).pow_left
  obtain ⟨b, E, bounds, rel⟩ := exists_relation Q.coeff Q.natDegree m
  have high := relation (.range (Q.natDegree + (Q.natDegree + 1))) (fun j => z * T.θ ω ^ (E j + 1)) b z (Q.coeff 0) 0 (by simp; omega)
    (fun j l => let ⟨_, _, e⟩ := bounds j (Finset.mem_range.1 l); ⟨pos (by omega), e ▸ coeff _⟩) (coeff 0)
    (by simpa only [Int.cast_smul_eq_zsmul, pow_zero, mul_one] using (rel (fun j => B.M.ρ (z * T.θ ω ^ j) *ᵥ B.x) (by
      simp only [pow_add _ (m + 1), ← mul_assoc, ← Int.cast_smul_eq_zsmul ℝ, (obeys _ cls).sum_eq B.injective])))
    (by simpa only [sub_zero, map_sum, map_zsmul, pow_zero, mul_one] using (rel (fun j => residue k (B.act (T.galois (z * T.θ ω ^ j)) *ᵥ B.y))
      (Finset.sum_congr rfl fun j _ => congrArg _ (residue_act B k (by
        rw [add_comm, pow_add, ← mul_assoc, map_mul _ (z * _), inv_mul_cancel_left, map_pow, ← Nat.succ_eq_add_one, ← em]; apply Subgroup.pow_index_mem) _))))
    _ (Box.isMetric_rampDist ω.2 (D.thick h (Z.pos z) ω)) (z * T.θ ω)
  have ps := spread_nonneg T (Y := B.Y price N k n) (h := h) (m + B.r + 1) z ω
  grw [Prod.mk_zero_zero, add_zero, Finset.sum_le_card_nsmul _ _ _ fun j l => le_spread T (m := m + B.r + 1)
    (by have := (bounds j (Finset.mem_range.1 l)).1; omega) z ω, Finset.card_range, nsmul_eq_mul, deg] at high
  exact ⟨_, unit, (rampDist_le_l2Dist ..).trans (fixes z (by simpa using pos (Nat.zero_le _)) _ (coeff 0)), high⟩

variable [Values T] [LieValues T]

theorem blind_integral_mid_adic_digits_le (price N) [NeZero N] {h δ : ℝ} (ph : 0 < h) (pδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n, ∀ P ≥ √n,
    ∫ z in unitBand Z ξ, ∫ ω, mid T (B.Y price N k n) (low B k B.s) h z ω ∂window D 1 P ≤ δ := by
  obtain ⟨v, pv, cosets⟩ := exists_cosets B k
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt pδ (8 * B.s + 2)
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt pη √(k * B.s : ℕ)
  obtain ⟨m, units⟩ := exists_unit B k price N h pε
  filter_upwards [blind_integral_mid_coordinate_flag_le B k 1 1 m (k * B.s), units, eventually_ge_atTop N, eventually_cast_ge price, eventually_cast_ge h, eventually_cast_ge h⁻¹,
    eventually_cast_ge η⁻¹, eventually_cast_ge v⁻¹, eventually_cast_ge ((2 * B.r + 1) * √(k * B.s : ℕ))] with n blind units lN lp h₁ h₂ nη nv large ξ lξ P lP
  simp only [pow_one] at blind
  refine (blind N lN price lp h ⟨inv_le_of_inv_le₀ ph h₂, h₁⟩ η (inv_le_of_inv_le₀ pη nη) B.s (low B k)
    ((B.R.flag_congr (by simp [first_eq])).trans (flag_const _ ())) (fun j _ => ⟨_, _, _, reads_first B k j, card_first .., rfl⟩) (fun i => ?_) ξ lξ P lP).trans lη.le
  obtain ⟨σ, eσ⟩ := B.basis' i
  obtain ⟨O, sub, ms, vol, mem⟩ := cosets σ √n
  refine ⟨O, sub, ms, (inv_le_of_inv_le₀ pv nv).trans vol, fun z o => (units z (sub o)).mono fun ω ⟨c, unit, low, high⟩ => ?_⟩
  have ps := spread_nonneg T (Y := B.Y price N k n) (h := h) m z ω
  refine (mid_low B k price N n h z ω (v := c • B.vector k n z) unit.neg ?_).trans (by grw [low, high, ← lε.le, ← large]; exact le_of_eq (by push_cast; ring))
  rw [Prod.smul_snd, Box.vector, map_zsmul, map_neg, residue_act B k (mem z o), eσ]
  funext j; by_cases e : j = i <;> simp [residue_apply, e]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
