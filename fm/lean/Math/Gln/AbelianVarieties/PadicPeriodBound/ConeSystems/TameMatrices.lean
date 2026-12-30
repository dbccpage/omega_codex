import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.BoundsOffSmallCodimension
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.OperatorsAtPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight
variable {b : Base} {F : Fld} {S : Sight b F} {ι κ μ ν : ExponentialSizeIndexSets b}

def Cmp (ι κ : ExponentialSizeIndexSets b) : Prop := Tendsto (fun j => (card (κ.ι j) : ℝ) / card (ι.ι j)) b.U (𝓝 1)
theorem cpos (ι : ExponentialSizeIndexSets b) (j) : (0 : ℝ) < card (ι.ι j) := Nat.cast_pos.2 card_pos
theorem cmp_iff : Cmp ι κ ↔ ι.Lil fun j => card (ι.ι j) - card (κ.ι j) := by
  simp only [Cmp, ExponentialSizeIndexSets.Lil, sub_div, div_self (cpos ι _).ne']
  exact ⟨fun h => by simpa using h.const_sub 1, fun h => by simpa using h.const_sub 1⟩
theorem Cmp.refl (ι : ExponentialSizeIndexSets b) : Cmp ι ι := by simp only [Cmp, div_self (cpos ι _).ne']; exact tendsto_const_nhds
theorem Cmp.symm (h : Cmp ι κ) : Cmp κ ι := by simpa [Cmp] using Tendsto.inv₀ h one_ne_zero
theorem Cmp.trans (h : Cmp ι κ) (h' : Cmp κ μ) : Cmp ι μ := by
  simpa only [Cmp, mul_one, div_mul_div_cancel₀ (cpos κ _).ne'] using Tendsto.mul h' h
theorem Cmp.le (h : Cmp ι κ) : ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) ≤ 2 * card (ι.ι j) :=
  (h.eventually_le_const one_lt_two).mono fun j a => (div_le_iff₀ (cpos ι j)).1 a
theorem et_pos (j) : 0 < S.et j := one_pos.trans_le (S.one_le_placeWeight j)
theorem r_pos (j) : 0 < S.r j := (et_pos j).trans_le (S.le j)

def DominatedWithGain (d : ℕ → ℝ) (a : S.Mat κ ι) (c : S.Mat μ ι) : Prop := ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p,
  Rel (ε * card (ι.ι j)) (C * S.et j - d j) (a j p) (c j p)
abbrev one (S : Sight b F) (ι : ExponentialSizeIndexSets b) : S.Mat ι ι := fun _ _ => 1
abbrev mul (a : S.Mat μ κ) (c : S.Mat κ ι) : S.Mat μ ι := fun j p => a j p * c j p
variable {d d' : ℕ → ℝ} {a a' a'' : S.Mat κ ι} {c c' : S.Mat μ ι} {e : S.Mat ν ι}
theorem off_iff : Off a a' ↔ DominatedWithGain S.r (a - a') (one S ι) := Iff.rfl
theorem DominatedWithGain.congr (h : DominatedWithGain d a c) (x : ∀ j p, a j p = a' j p) (y : ∀ j p, c j p = c' j p) : DominatedWithGain d a' c' := by
  obtain rfl : a = a' := funext₂ x
  obtain rfl : c = c' := funext₂ y
  exact h
theorem DominatedWithGain.mono (l : ∀ j, d' j ≤ d j) : DominatedWithGain d a c → DominatedWithGain d' a c
  | ⟨C, h⟩ => ⟨C, fun ε hε => (h ε hε).mono fun j k p => rel_mono le_rfl (by linarith [l j]) (k p)⟩
theorem DominatedWithGain.trans : DominatedWithGain d a c → DominatedWithGain d' c e → DominatedWithGain (d + d') a e
  | ⟨C, h⟩, ⟨C', h'⟩ => ⟨C + C', fun ε hε => by
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with j k k' p
    exact rel_mono (by linarith) (by rw [Pi.add_apply]; linarith) (rel_trans (k p) (k' p))⟩
theorem DominatedWithGain.comp (x : S.Mat ι ν) (l : Cmp ν ι) : DominatedWithGain d a c → DominatedWithGain d (mul a x) (mul c x)
  | ⟨C, h⟩ => ⟨C, fun ε hε => by
    filter_upwards [h _ (half_pos hε), l.le] with j k k' p
    exact rel_mono (by nlinarith) le_rfl (rel_comp _ (k p))⟩
theorem DominatedWithGain.add : DominatedWithGain d a c → DominatedWithGain d a' c → DominatedWithGain d (a + a') c
  | ⟨C, h⟩, ⟨C', h'⟩ => ⟨max C C' + 1, fun ε hε => by
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with j k k' p
    have := mul_le_mul_of_nonneg_right (le_max_left C C') (et_pos (S := S) j).le
    have := mul_le_mul_of_nonneg_right (le_max_right C C') (et_pos (S := S) j).le
    exact rel_mono (by linarith) (by linarith [S.one_le_placeWeight j]) (rel_add (h := max C C' * S.et j - d j)
      (rel_mono le_rfl (by linarith) (k p)) (rel_mono le_rfl (by linarith) (k' p)))⟩
theorem DominatedWithGain.neg : DominatedWithGain d a c → DominatedWithGain d (-a) c
  | ⟨C, h⟩ => ⟨C, fun ε hε => (h ε hε).mono fun _ k p => rel_neg (k p)⟩
theorem DominatedWithGain.zero : DominatedWithGain d (0 : S.Mat κ ι) c :=
  ⟨0, fun _ hε => .of_forall fun j _ => rel_mono (mul_pos hε (cpos ι j)).le le_rfl rel_zero⟩
theorem deep (C : ℝ) : ∀ᶠ j in (b.U : Filter ℕ), C * S.et j - S.r j ≤ -1 := by
  filter_upwards [(by simpa using S.small.const_mul (C + 1) : Tendsto _ _ (𝓝 (0 : ℝ))).eventually_le_const one_pos] with j k
  rw [← mul_div_assoc, div_le_one (r_pos j)] at k
  linarith [S.one_le_placeWeight j]
theorem DominatedWithGain.near : DominatedWithGain S.r (a - a') a → DominatedWithGain 0 a a'
  | ⟨C, h⟩ => ⟨1, fun ε hε => by
    filter_upwards [h _ hε, deep (S := S) C] with j k k' p
    exact rel_mono le_rfl (by simpa using S.one_le_placeWeight j) (rel_near (rel_mono le_rfl k' (k p)))⟩
theorem tame_iff : Tame a ↔ Cmp ι κ ∧ DominatedWithGain 0 a (one S ι) ∧ DominatedWithGain 0 (one S ι) a := by
  refine and_congr cmp_iff.symm ⟨fun ⟨C, h⟩ => ⟨⟨C, fun ε hε => (h ε hε).mono fun j k p => by simpa using (k p).1⟩,
    C, fun ε hε => (h ε hε).mono fun j k p => by simpa using (k p).2⟩, fun ⟨⟨C, h⟩, C', h'⟩ => ⟨max C C', fun ε hε => ?_⟩⟩
  filter_upwards [h _ hε, h' _ hε] with j k k' p
  exact ⟨rel_mono le_rfl (by simpa using mul_le_mul_of_nonneg_right (le_max_left C C') (et_pos (S := S) j).le) (k p),
    rel_mono le_rfl (by simpa using mul_le_mul_of_nonneg_right (le_max_right C C') (et_pos (S := S) j).le) (k' p)⟩
theorem size_condition_one_of_bounded : Bd a → DominatedWithGain 0 a (one S ι)
  | ⟨C, h⟩ => ⟨C, fun _ hε => h.mono fun j k p => rel_mono (mul_pos hε (cpos ι j)).le (by simp) (k p)⟩
theorem off_refl : Off a a := off_iff.2 (by rw [sub_self]; exact DominatedWithGain.zero)
theorem off_symm (h : Off a a') : Off a' a := off_iff.2 (neg_sub a a' ▸ (off_iff.1 h).neg)
theorem off_trans (h : Off a a') (h' : Off a' a'') : Off a a'' := off_iff.2 (sub_add_sub_cancel a a' a'' ▸ (off_iff.1 h).add h')
theorem tame_off (h : Tame a) (o : Off a a') : Tame a' := by
  obtain ⟨x, y, z⟩ := tame_iff.1 h
  refine tame_iff.2 ⟨x, ?_, by simpa using z.trans (DominatedWithGain.near (by simpa using (off_iff.1 o).trans z))⟩
  simpa using y.add ((off_iff.1 (off_symm o)).mono fun j => (r_pos j).le)
variable {t t' : S.Mat μ κ}
theorem tame_mul (h' : Tame t) (h : Tame a) : Tame (mul t a) := by
  obtain ⟨x, y, z⟩ := tame_iff.1 h
  obtain ⟨x', y', z'⟩ := tame_iff.1 h'
  exact tame_iff.2 ⟨x.trans x', by simpa using ((y'.comp a x).congr (fun _ _ => rfl) fun _ _ => Matrix.one_mul _).trans y,
    by simpa using z.trans ((z'.comp a x).congr (fun _ _ => Matrix.one_mul _) fun _ _ => rfl)⟩
theorem off_mul (h : Tame a) (k : Bd t') (o : Off t t') (o' : Off a a') : Off (mul t a) (mul t' a') := by
  obtain ⟨x, y, -⟩ := tame_iff.1 h
  have u := (((off_iff.1 o).comp a x).congr (fun _ _ => rfl) fun _ _ => Matrix.one_mul _).trans y
  have v := (((size_condition_one_of_bounded k).comp (a - a') x).congr (fun _ _ => rfl) fun _ _ => Matrix.one_mul _).trans (off_iff.1 o')
  rw [add_zero] at u; rw [zero_add] at v
  exact (u.add v).congr (fun j p => by simp [mul, Matrix.sub_mul, Matrix.mul_sub]) fun _ _ => rfl
theorem bd_mul : Bd t → Bd a → Bd (mul t a)
  | ⟨C, h⟩, ⟨C', h'⟩ => ⟨C + C', by
    filter_upwards [h, h'] with j k k' p
    have := rel_comp (a j p) (k p)
    rw [Matrix.one_mul] at this
    simpa [add_mul] using rel_trans this (k' p)⟩
theorem bd_one : Bd (one S ι) := ⟨0, .of_forall fun _ _ => rel_all fun v => by simp⟩
theorem exists_bd (h : Tame a) : ∃ (a' : S.Mat κ ι) (u : S.Mat ι κ), Bd a' ∧ Bd u ∧ Off a a' ∧ Off (mul u a') (one S ι) := by
  obtain ⟨-, C, h⟩ := h
  choose a' u x y z using fun j p => exists_inv (a j p) (C * S.et j)
  refine ⟨a', u, ⟨C, .of_forall x⟩, ⟨C, .of_forall y⟩, ⟨0, fun ε hε => ?_⟩, 0, fun ε hε => ?_⟩ <;>
    filter_upwards [h _ (half_pos hε)] with j k p
  exacts [rel_mono (by linarith) le_rfl (z j p _ (k p).1 (k p).2 _).1, rel_mono (by linarith) le_rfl (z j p _ (k p).1 (k p).2 _).2]
theorem quasiIso_of_tame_of_rank_le {k : ℕ → Type} [∀ j, Field (k j)] {θ : PeriodBoundConeSystems.Mat k κ ι} (h : Tame a)
    (l : ∀ j p, (a j p).rank ≤ (θ j).rank) : IsQuasiIsomorphism₂ θ := by
  obtain ⟨x, C, h⟩ := h
  have : ι.Lil fun j => card (ι.ι j) - (θ j).rank := Metric.tendsto_nhds.2 fun ε hε => (h _ (half_pos hε)).mono fun j k => by
    have p : S.P j := Classical.arbitrary _
    have u := lo_rank (k p).2
    have v : ((a j p).rank : ℝ) ≤ (θ j).rank := by exact_mod_cast l j p
    have w : ((θ j).rank : ℝ) ≤ card (ι.ι j) := by exact_mod_cast (θ j).rank_le_card_width
    have := cpos ι j
    rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (by linarith) this.le), div_lt_iff₀ this]
    nlinarith
  have := (Tendsto.const_mul 2 this).sub x
  rw [mul_zero, sub_zero] at this
  exact this.congr fun j => by ring
theorem rank_map_le {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (σ : k →+* ℂ) (θ : Matrix κ ι k) : (θ.map σ).rank ≤ θ.rank := by
  classical
  let β := Module.finBasis k (LinearMap.range θ.mulVecLin)
  have : θ = (Matrix.of fun a i => (β i).1 a) * Matrix.of fun i x => β.repr ⟨_, Pi.single x 1, rfl⟩ i := by
    ext a x
    have := congrFun (congrArg Subtype.val (β.sum_repr ⟨_, Pi.single x 1, rfl⟩)) a
    rw [Submodule.coe_sum, Finset.sum_apply] at this
    refine Eq.trans (by simp) (this.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
  conv_lhs => rw [this, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (card_fin _).le)

theorem bd_real (h : Bd a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (b.U : Filter ℕ), HeightLimitLattices.Bd (C * S.et j) (realMatrixOfComplexFamily (a j)) :=
  let ⟨C, h⟩ := h
  ⟨|C|, abs_nonneg _, h.mono fun j k => (chartLaws ℚ).real_bd _ _ fun p v => by
    simpa only [one_mulVec, n2] using all_rel (rel_mono le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C) (et_pos j).le) (k p)) v⟩
theorem off_rows (h : Off a a') (l : Cmp ι κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ (m : ℕ → ℕ) (β : ∀ j, Matrix (Fin (m j)) (ι.ι j × S.P j × Bool) ℝ),
    ∀ᶠ j in (b.U : Filter ℕ), (card (Fin (m j)) : ℝ) ≤ ε * card (κ.ι j × S.P j × Bool) ∧ ∀ v, β j *ᵥ v = 0 →
      euc _ ((realMatrixOfComplexFamily (a j) - realMatrixOfComplexFamily (a' j)) *ᵥ v) ≤ Real.exp (2 * (C * S.et j - S.r j)) * euc _ v := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C|, abs_nonneg _, fun ε hε => ?_⟩
  obtain ⟨f, hf⟩ := @Wb.ev_choice b.U (fun j => Σ m, Matrix (Fin m) (ι.ι j × S.P j × Bool) ℝ) (fun _ => ⟨⟨0, 0⟩⟩)
    (fun j f => (card (Fin f.1) : ℝ) ≤ ε * card (κ.ι j × S.P j × Bool) ∧ ∀ v, f.2 *ᵥ v = 0 →
      euc _ ((realMatrixOfComplexFamily (a j) - realMatrixOfComplexFamily (a' j)) *ᵥ v) ≤ Real.exp (2 * (|C| * S.et j - S.r j)) * euc _ v) (by
    filter_upwards [h _ (half_pos hε), l.symm.le] with j k k'
    obtain ⟨m, β, x, y⟩ := rows fun p => rel_mono le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (le_abs_self C) (et_pos j).le) _) (k p)
    rw [(chartLaws ℚ).real_sub] at y
    refine ⟨⟨m, β⟩, ?_, y⟩
    simp only [card_fin, card_prod, card_bool]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left k' (mul_nonneg hε.le (Nat.cast_nonneg (card (S.P j))))])
  exact ⟨fun j => (f j).1, fun j => (f j).2, hf⟩

end PeriodBoundConeSystems.Ga
