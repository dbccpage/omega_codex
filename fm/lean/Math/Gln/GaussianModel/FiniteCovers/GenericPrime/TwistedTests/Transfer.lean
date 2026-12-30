import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.TopLevel
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.LevelRemoval
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Main

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Entropy Cost Cost.Tests

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} [P.HasInfinity] (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)]
  (T : Target P)

set_option maxHeartbeats 600000 in
theorem finish (a D : ℕ) : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ {n q W E₀ : ℕ} [NeZero q] [NeZero W] [NeZero E₀] {Ω : Type} [Fintype Ω] [Nonempty Ω] {M : Model G Ω}
    {l : Lens Ω (Core (Guarded D (4 ^ n) q) a W (2 ^ (2 * m)) E₀)} {o : Lens (Guarded D (4 ^ n) q) (Isolation.Box D n)} {v : Z → Fin D → ℝ} {Y : T.B.BandFlag}
    {S d₀ d} {ν c ε x K : ℝ}, TopRungConclusion (4 ^ n * q) S d₀ d (high q) M l ν c ε ((m : ℝ) ^ 5)⁻¹ x K Y → Blurred (M.restrict (l.trans upper)) Y ((m : ℝ) ^ 5)⁻¹ →
    (∀ x j, o.get x j = high q x j) → (∀ j, T.IsPolynomial a (2 ^ m) fun z => -q * (2 ^ n * v z j)) → S.Nonempty → 1 ≤ c → 0 ≤ ν →
    ν * √(2 * (2 * (carry Unit (Coord a) K + carry Unit (Fin D) 15))) ≤ ε → ν * √(given id (high q : Guarded D (4 ^ n) q → _)) ≤ 1 →
      ∃ Y, T.FunctionalBoundedBy (C * c) Y ∧ ‖Y‖ ≤ C * c ∧
        Follows S (275 * ε) Y fun z ω => ν • (M.restrict (l.trans (outer o))).neg (testVar (ω.1.1 ^ a) (v z)) := by
  obtain ⟨C, Cp, tr⟩ := transfer G T a
  obtain ⟨J, ex⟩ := exists_push T a
  use C + 4
  filter_upwards [eventually_ge_atTop (J + D + 4000), tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * C)] with m big mC n q W E₀ _ _ _ Ω _ _ M l o v Y S d₀ d
    ν c ε x K h bl get poly ne c1 ν0 small guard
  have big : (J + D + 4000 : ℝ) ≤ m := by exact_mod_cast big
  have J0 := J.cast_nonneg (α := ℝ); have D0 := D.cast_nonneg (α := ℝ); have ε0 := h.follows.nonneg
  have mW : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast m.lt_two_pow_self.le
  have m1 : (1 : ℝ) ≤ m := by linarith
  obtain ⟨f, fine, hf⟩ := ex (4 * m) (fun _ : Unit => poly) (DigitLevelRegister.norm_le (E := 2 ^ (2 * m))) (by positivity) (by
    simp only [inv_pow, Nat.cast_pow, Nat.cast_two, pow_mul', Fintype.card_unit, Nat.cast_one]; field_simp; linarith)
  obtain ⟨A, _, _, M', Y', rfl, hull, nY, ch⟩ := tr (x := (5 * m : ℕ)) (l := l.trans upper) (fine.mono le_rfl (by push_cast; linarith)) h.uses h.topFlagCondition h.norm h.knows bl
    (fun _ : Unit => poly) hf DigitLevelRegister.norm_le c1 (by push_cast; linarith) (by positivity) (by push_cast; field_simp; linarith)
    (by grw [Real.rpow_natCast, Fintype.card_unit, Nat.cast_one, one_mul, (by linarith : (D : ℝ) ≤ 2 ^ m)]; exact pow_le_pow_right₀ one_le_two (by omega))
    ⟨by linarith, by rw [Real.rpow_natCast]; exact pow_le_pow_right₀ one_le_two (by omega)⟩ (by positivity)
    (by simp only [Real.rpow_natCast, inv_pow, Nat.cast_pow, Nat.cast_two, pow_mul']; field_simp; linarith)
    (by simp only [Nat.cast_pow, Nat.cast_two, pow_mul', Fintype.card_unit, Nat.cast_one]; field_simp; linarith)
  let M := (M'.restrict .fst).restrict l
  have f₁ := h.follows.of_dist <| hull (dist · Y ≤ ε + 8 * ε) (fun _ _ => dist_mid_le_of) fun k => h.follows.moves_le fun z p ω => by
    rw [aut_smul, d2_smul _ _ ν0]
    refine (mul_le_mul_of_nonneg_left (d2_spill M' l k) ν0).trans (le_trans ?_ small)
    gcongr; exact le_add_of_nonneg_left (carry_nonneg (by linarith [(h.isShiftPair_of_ne_zero z p).mild.ge]))
  have f₂ := (f₁.gate (push ((M'.restrict .fst).restrict (l.trans upper)) fine.1)).congr ε0
    (fun z ω => M.constW_neg (fun s => (goals (d₀ z) (d z) s, testVar (ω.1.1 ^ a) (v z) ((outer o).get s))) ν) fun z p _ _ => .of_forall fun _ => by
      rw [aut_smul, d2_smul _ _ ν0]
      refine (mul_le_mul_of_nonneg_left ((h.isShiftPair_of_ne_zero z p).d2_push get (fun j => ?_) (f := f z) (fun s j => by simpa using hf z p s j) M) ν0).trans small
      have := (poly j).bound z (mem_zone p (by simp)).2
      rw [abs_mul, abs_neg, Nat.abs_cast] at this
      grw [← (by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q), one_mul] at this
      exact this.trans (by push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega))
  rw [← norm_gate_smul (push ((M'.restrict .fst).restrict (l.trans upper)) fine.1)] at nY
  generalize push (P := P) ((M'.restrict .fst).restrict (l.trans upper)) fine.1 • Y' = Y₂ at ch nY f₂
  have w₀ := M.constW_neg (P := P) (fun s => (goals 0 0 s, id ((outer o).get s))) ν
  have w₁ := M.constW_neg (P := P) (outer .id).get ν
  have w₂ := M.constW_flag (P := P) (outer o).rest ν
  refine ⟨_, ((ch.add (.const w₁)).add (.const w₂)).mono (by linarith), ?_,
    (((f₂.add (.const ne (.const w₁) (d2_self _).le)).add (.const ne (.const w₂) (d2_self _).le)).congr le_rfl
      (fun z ω => (M.restrict (outer o)).constW_neg (testVar (ω.1.1 ^ a) (v z)) ν)
      fun z _ _ _ => .of_forall fun _ => ?_).mono (by linarith)⟩
  · have := (GaussianFoundations.Flag.d2_add_le _ _ (T.B.cells fun _ => ν • M.flag (outer o).rest)).trans
      (GaussianFoundations.Flag.d2_add_le Y₂ (T.B.cells fun _ => ν • M.neg fun s => (goals 0 0 s, id ((outer o).get s))) (T.B.cells fun _ => ν • M.neg (outer .id).get))
    rw [cells_add (.const w₀) (.const w₁), cells_add (.const (constW_add w₀ w₁)) (.const w₂), ← GaussianFoundations.Flag.smul_add (h := ν0), ← GaussianFoundations.Flag.smul_add (h := ν0),
      remove_goals M o id] at this
    have s₀ := (size_cells (B := T.B) (m := 1) w₀ (M.law_neg _) ν0 (by grw [forgets_goals get, guard])).norm_le
    have s₁ := (size_cells (B := T.B) (m := 0) ((M.restrict (outer o)).constW_neg id ν) (Model.law_neg ..) ν0 (by simp)).norm_le
    grw [d2_triangle Y₂ 0, d2_comm 0, d2_zero, d2_zero] at this
    rw [← d2_zero] at s₁ ⊢
    exact ((d2_triangle ..).trans (add_le_add this s₁)).trans (by nlinarith)
  · rw [← GaussianFoundations.Flag.smul_add (h := ν0), ← GaussianFoundations.Flag.smul_add (h := ν0), remove_goals M o]; exact (d2_self _).le

end FiniteCoverTheory.Generic.Tests
