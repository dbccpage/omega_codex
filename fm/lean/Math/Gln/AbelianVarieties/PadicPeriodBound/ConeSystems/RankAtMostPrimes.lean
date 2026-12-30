import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ChoiceOfPlaces
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.SolutionLift
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.RankDropPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {F : Fld} {ι κ : ExponentialSizeIndexSets b}

theorem most_rank {α β : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)] (A : ∀ j, Matrix (α j) (β j) (𝓞 (F.L j)))
    (H n : ℕ → ℝ) (hn : ∀ j, 0 < n j) (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∃ (u : α j → ℝ) (w : β j → ℝ), (∀ a, 0 ≤ u a) ∧ (∀ a, 0 ≤ w a) ∧
      (∀ x y (σ : F.L j →+* ℂ), ‖σ (A j x y)‖ ≤ Real.exp (u x + w y)) ∧
      ∑ a, u a + ∑ a, w a + card (β j) * Real.log (card (β j)) ≤ C * H j * n j) :
    ∀ᶠ v in Most b F H, Tendsto (fun j => (((up (A j)).rank : ℝ) - ((A j).map (v j).ρ).rank) / n j) b.U (𝓝 0) := by
  classical
  refine CountableGenerateSets.basic ⟨fun j v => (((up (A j)).rank : ℝ) - ((A j).map v.ρ).rank) / n j, ⟨fun j v => ?_, C, ?_⟩, rfl⟩
  · exact div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (rankModIdeal_le_rank_map _ (IsFractionRing.injective _ _) v.I v.max (A j)))) (hn j).le
  · filter_upwards [h] with j ⟨u, w, hu, hw, hA, hs⟩ Q
    have := drop (A j) u w hu hw hA (Q.image Plc.I) (by simpa using fun v _ => v.max)
    rw [Finset.sum_image fun _ _ _ _ e => Plc.inj e] at this
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ (hn j)]
    exact this.trans hs

theorem IsQuasiIsomorphism₂.smul' {k : ℕ → Type} [∀ j, Field (k j)] {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) {c : ∀ j, k j} (hc : ∀ j, c j ≠ 0) :
    IsQuasiIsomorphism₂ (k := k) fun j => c j • θ j := h.of_rank (.of_forall fun j => by
  conv_lhs => rw [← inv_smul_smul₀ (hc j) (θ j), smul_eq_mul_diagonal]
  exact rank_mul_le_left _ _)

theorem solutions_global_and_mod_prime : SolutionsGlobalAndModPrime := by
  intro A b F W ι κ c θ hs hq
  have pos : ∀ (ι : ExponentialSizeIndexSets b) j, (0 : ℝ) < card (ι.ι j) := fun _ _ => Nat.cast_pos.2 card_pos
  refine ⟨fun v θ' hs' hq' x => ?_, fun H hH ⟨C, h, hc⟩ => ?_⟩
  · choose s θ₀ h0 hl using fun j => Sol.lift (algebraMap (𝓞 (F.L j)) (F.L j)) (IsFractionRing.injective _ _) (v j).ρ (c.P j) (c.T j) (c.Q j)
    have h1 : ∀ j, algebraMap _ (F.L j) (s j) ≠ 0 := fun j e => h0 j (by rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 e, map_zero])
    have k := fun (ε : ℝ) (hε : 0 < ε) =>
      ((hs (ε / 5) (by positivity)).and (hs' (ε / 5) (by positivity))).mono fun j a => hl j _ _ _ a.1 a.2
    have n1 : IsNearMatrix (k := F.L) (fun j => algebraMap _ (F.L j) (s j) • θ j) fun j => up (θ₀ j) := ExponentialSizeIndexSets.Lil.iff.2 fun ε hε =>
      (k ε hε).mono fun j a => by rw [Nat.abs_cast]; exact a.1.trans_eq (by ring)
    have n2 : IsNearMatrix (k := fun j => (v j).k) (fun j => (v j).ρ (s j) • θ' j) fun j => (θ₀ j).map (v j).ρ := ExponentialSizeIndexSets.Lil.iff.2 fun ε hε =>
      (k ε hε).mono fun j a => by rw [Nat.abs_cast]; exact a.2.trans_eq (by ring)
    rw [← W.S.op_smul _ θ hq (.of_forall h1), ← W.S.op_nr _ _ (hq.smul' h1) n1, W.red_int _ _ _ _ ((hq'.smul' h0).nr n2),
      (W.Z v).op_nr _ _ (hq'.smul' h0) n2, (W.Z v).op_smul _ θ' hq' (.of_forall h0)]
  · obtain ⟨C₁, s₁⟩ := c.β.small
    obtain ⟨C₂, s₂⟩ := ι.small
    have m₁ := most_rank (b := b) c.T H _ (pos ι) (C * (1 + |C₁|)) (by
      filter_upwards [hc, s₁] with j ⟨_, _, hT, g, l⟩ s₁
      have := b.ge j
      refine ⟨fun _ => h j, 0, fun _ => by linarith, fun _ => le_rfl, by simpa [HasEntriesOfHouseLe] using hT, ?_⟩
      have a : Real.log (card (c.β.ι j)) ≤ |C₁| * h j := s₁.trans (mul_le_mul (le_abs_self _) g (by linarith) (abs_nonneg _))
      have := mul_le_mul_of_nonneg_left a (pos c.β j).le
      have := mul_le_mul_of_nonneg_left l (abs_nonneg C₁)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply, mul_zero]
      linarith)
    have m₂ := most_rank (b := b) (fun j => fromBlocks (c.T j) (c.Q j) (c.P j) 0) H _ (pos ι) (4 * C + (C + 1) * (|C₁| + |C₂| + 1)) (by
      filter_upwards [hc, s₁, s₂, ExponentialSizeIndexSets.Lil.iff.1 hq.sim 1 one_pos] with j ⟨hP, hQ, hT, g, l⟩ s₁ s₂ sim
      have g1 := b.ge j
      have pβ : (1 : ℝ) ≤ card (c.β.ι j) := Nat.one_le_cast.2 card_pos
      have pι : (1 : ℝ) ≤ card (ι.ι j) := Nat.one_le_cast.2 card_pos
      have c0 : 0 ≤ C * H j := by by_contra z; nlinarith
      refine ⟨Sum.elim (fun _ => h j) fun _ => C * H j, Sum.elim 0 fun _ => C * H j, by rintro (_ | _) <;> simp <;> linarith,
        by rintro (_ | _) <;> simp [c0], ?_, ?_⟩
      · rintro (x | x) (y | y) σ
        · simpa using hT x y σ
        · exact (hQ x y σ).trans (Real.exp_le_exp.2 (by simp; linarith))
        · simpa using hP x y σ
        · simpa using Real.exp_nonneg _
      · have a : Real.log (card (c.β.ι j) + card (ι.ι j)) ≤ (|C₁| + |C₂| + 1) * b.H₀ j := by
          have e : Real.log (card (c.β.ι j) + card (ι.ι j)) ≤ Real.log (2 * (card (c.β.ι j) * card (ι.ι j))) :=
            Real.log_le_log (by linarith) (by nlinarith)
          rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) (by positivity)] at e
          have := Real.log_le_sub_one_of_pos two_pos
          have := mul_le_mul_of_nonneg_right (le_abs_self C₁) (zero_le_one.trans g1)
          have := mul_le_mul_of_nonneg_right (le_abs_self C₂) (zero_le_one.trans g1)
          linarith
        have a₁ : b.H₀ j * card (c.β.ι j) ≤ C * H j * card (ι.ι j) := le_trans (by gcongr) l
        have a₂ : b.H₀ j * card (ι.ι j) ≤ H j * card (ι.ι j) := by
          have := hH j
          gcongr; nlinarith
        have a₃ := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ card (c.β.ι j) + card (ι.ι j) by positivity)
        have a₄ := mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) (show 0 ≤ |C₁| + |C₂| + 1 by positivity)
        have a₅ := mul_le_mul_of_nonneg_left (abs_le.1 sim).1 c0
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply,
          mul_zero, card_sum, Nat.cast_add]
        linarith)
    filter_upwards [m₁, m₂] with v m₁ m₂
    refine ⟨?_, fun θ' hs' => IsQuasiIsomorphism₂.iff.2 ⟨hq.sim, ExponentialSizeIndexSets.Lil.iff.2 fun ε hε => ?_⟩⟩
    · choose θ' h' using fun j => Sol.ex ((c.P j).map (v j).ρ) ((c.T j).map (v j).ρ) ((c.Q j).map (v j).ρ)
      refine ⟨θ', fun ε hε => ?_⟩
      filter_upwards [ExponentialSizeIndexSets.Lil.iff.1 m₁ (ε / 2) (by positivity), hs (ε / 2) (by positivity)] with j a a'
      refine (h' j).mono ?_
      have := (abs_le.1 a).2
      have := a'.1
      linarith
    · filter_upwards [ExponentialSizeIndexSets.Lil.iff.1 m₂ (ε / 18) (by positivity), hs (ε / 18) (by positivity), hs' (ε / 18) (by positivity),
        ExponentialSizeIndexSets.Lil.iff.1 (IsQuasiIsomorphism₂.iff.1 hq).2 (ε / 18) (by positivity)] with j a a₁ a₂ a₃
      have b₁ := abs_le.1 a₁.border
      have b₂ := abs_le.1 a₂.border
      rw [up, fromBlocks_map, fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)] at a
      rw [abs_le] at a a₃ ⊢
      constructor <;> linarith [a.1, a.2, a₃.1, a₃.2, b₁.1, b₁.2, b₂.1, b₂.2]

end PeriodBoundConeSystems
