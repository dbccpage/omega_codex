module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.DominantTerm
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def LevelGood (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, ReducesTo g' M c) ∧ AnalyticGood g c M ∧ AnalyticGood g c (M / 2)

theorem LevelGood.pos_c {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : 0 < c := h.1

theorem LevelGood.pos {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : 0 < M := h.2.1

theorem LevelGood.four_dvd {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : 4 ∣ M := h.2.2.1

theorem LevelGood.reducesTo {g M : ℕ} {c : ℝ} (h : LevelGood g c M) {g' : ℕ} (hg : g' ≤ g) :
    ReducesTo g' M c := h.2.2.2.1 g' hg

theorem LevelGood.analyticGood {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : AnalyticGood g c M := h.2.2.2.2.1

theorem LevelGood.analyticGood_half {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : AnalyticGood g c (M / 2) :=
  h.2.2.2.2.2

theorem ReducesTo.anti {g M : ℕ} {c c' : ℝ} (h : ReducesTo g M c) (hc : c' ≤ c) : ReducesTo g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => SiegelSet.anti hc hΓ

theorem LevelGood.mono {g g' M : ℕ} {c : ℝ} (h : LevelGood g c M) (hg : g' ≤ g) : LevelGood g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, ha2⟩ := h
  exact ⟨hc, hM, h4, fun g'' hg'' => hr g'' (hg''.trans hg), ha.mono hg le_rfl, ha2.mono hg le_rfl⟩

theorem analyticGood_of_le {g D M : ℕ} (hD : 0 < D) (hM : levelAt g D ≤ M) : AnalyticGood g (1 / D) M := by
  intro g' hg'
  have hpow : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : levelAt g' D ≤ M := le_trans (by unfold levelAt; gcongr; exact detDenom_mono hg') hM
  have he : 0 < detDenom g' := lt_of_lt_of_le (by norm_num) (two_le_detDenom g')
  refine ⟨classMomentGood_of_le (g := g') hD he hle, radicalGood_of_le (g := g') hD (le_trans ?_ hle)⟩
  unfold levelAt
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * detDenom g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem exists_analyticGood (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → AnalyticGood g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hDc : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨levelAt g (⌈1 / c⌉₊ + 1), fun M hM => (analyticGood_of_le hD hM).mono le_rfl hDc⟩

theorem exists_levelGood (h : ExactReduction) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → LevelGood g c M := by
  choose c hc hred using h
  have hne : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' hne c :=
    (Finset.lt_inf'_iff hne).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' hne c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hpos
  exact ⟨_, 2 * M₀, fun M hM hM0 h4 =>
    ⟨hpos, hM0, h4, fun g' hg' => (hred g' M hM0 h4).anti (hle g' hg'), hM₀ M (by omega),
      hM₀ (M / 2) (by omega)⟩⟩

end AbcNumberFields.ThetaHeights
