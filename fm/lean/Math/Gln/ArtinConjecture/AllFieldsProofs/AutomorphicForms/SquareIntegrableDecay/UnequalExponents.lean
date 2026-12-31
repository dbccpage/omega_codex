import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermStatements
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinAllFieldsLemmas.UnequalExponents

theorem first_rho {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : ℕ) (han : a ≤ n)
    (hsep : ∀ j j' : Fin n, β.blk j = β.blk j' → ((j : ℕ) < a ↔ (j' : ℕ) < a)) :
    ∑ b : Fin n, (if (b : ℕ) < a then (β.rho (β.blk b)).re else 0) = (a : ℝ) * ((n : ℝ) - a) / 2 := by
  have hrho : ∀ b : Fin n, (β.rho (β.blk b)).re =
      (∑ c : Fin n, ((if β.blk b < β.blk c then (1 : ℝ) else 0) - (if β.blk c < β.blk b then 1 else 0))) / 2 := by
    intro b
    rw [SymplecticTransfer.Blocks.rho, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    simp
  let f : Fin n → Fin n → ℝ := fun b c =>
    ((if β.blk b < β.blk c then (1 : ℝ) else 0) - (if β.blk c < β.blk b then 1 else 0))
  have key : ∀ b c : Fin n, (if (b : ℕ) < a then f b c else 0) =
      (if (b : ℕ) < a ∧ (c : ℕ) < a then f b c else 0) +
      (if (b : ℕ) < a then (if (c : ℕ) < a then 0 else 1) else 0) := by
    intro b c
    by_cases hb : (b : ℕ) < a
    · by_cases hc : (c : ℕ) < a
      · simp [hb, hc]
      · have hle : β.blk b ≤ β.blk c := β.mono (Fin.le_def.2 (by omega))
        have hlt : β.blk b < β.blk c := lt_of_le_of_ne hle fun e => hc ((hsep b c e).1 hb)
        simp [f, hb, hc, hlt, not_lt.2 hle]
    · simp [hb]
  have hzero : ∑ b : Fin n, ∑ c : Fin n, (if (b : ℕ) < a ∧ (c : ℕ) < a then f b c else 0) = 0 := by
    have h := Finset.sum_comm (f := fun b c : Fin n => if (b : ℕ) < a ∧ (c : ℕ) < a then f b c else 0)
      (s := Finset.univ) (t := Finset.univ)
    have h2 : ∀ b c : Fin n, (if (b : ℕ) < a ∧ (c : ℕ) < a then f b c else 0) =
        -(if (c : ℕ) < a ∧ (b : ℕ) < a then f c b else 0) := by
      intro b c
      by_cases hb : (b : ℕ) < a <;> by_cases hc : (c : ℕ) < a <;> simp [f, hb, hc]
    have h3 : ∑ b : Fin n, ∑ c : Fin n, (if (b : ℕ) < a ∧ (c : ℕ) < a then f b c else 0) =
        -∑ b : Fin n, ∑ c : Fin n, (if (c : ℕ) < a ∧ (b : ℕ) < a then f c b else 0) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => h2 b c
    linarith
  have hc1 : ∑ c : Fin n, (if (c : ℕ) < a then (1 : ℝ) else 0) = a := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right han]
  have hc2 : ∑ c : Fin n, (if (c : ℕ) < a then (0 : ℝ) else 1) = (n : ℝ) - a := by
    have : ∀ c : Fin n, (if (c : ℕ) < a then (0 : ℝ) else 1) = 1 - (if (c : ℕ) < a then (1 : ℝ) else 0) := by
      intro c; split <;> simp
    simp [this, Finset.sum_sub_distrib, hc1]
  calc ∑ b : Fin n, (if (b : ℕ) < a then (β.rho (β.blk b)).re else 0)
      = (∑ b : Fin n, ∑ c : Fin n, (if (b : ℕ) < a then f b c else 0)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : (b : ℕ) < a
        · simp [hb, hrho, f]
        · simp [hb]
    _ = (∑ b : Fin n, (if (b : ℕ) < a then ∑ c : Fin n, (if (c : ℕ) < a then (0 : ℝ) else 1) else 0)) / 2 := by
        simp only [key, Finset.sum_add_distrib, hzero, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : (b : ℕ) < a <;> simp [hb]
    _ = (a : ℝ) * ((n : ℝ) - a) / 2 := by
        rw [hc2]
        congr 1
        rw [← hc1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : (b : ℕ) < a <;> simp [hb, hc1]

theorem rho_zero {n : ℕ} (β : SymplecticTransfer.Blocks n) : ∑ b : Fin n, (β.rho (β.blk b)).re = 0 := by
  simp only [← Complex.re_sum, SymplecticTransfer.Blocks.rho, Finset.card_filter, ← Finset.sum_div, Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_comm, sub_self, zero_div, Complex.zero_re]

theorem sum_blk {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (g : Fin l.β.r → ℝ) :
    ∑ i, (l.m i : ℝ) * g i = ∑ b, g (l.β.blk b) := by
  rw [← Finset.sum_fiberwise Finset.univ l.β.blk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : l.m i = (Finset.univ.filter fun a => l.β.blk a = i).card := by
    have e : l.m i = Fintype.card (l.β.B i) := by simpa using (Fintype.card_congr (l.e i).toEquiv).symm
    rw [e, Fintype.card_subtype]
  rw [Finset.sum_congr rfl (g := fun _ => g i) fun b hb => by rw [(Finset.mem_filter.1 hb).2]]
  rw [hm, Finset.sum_const, nsmul_eq_mul]

def tt {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (a : ℕ) (m : ℝ) (i : Fin l.β.r) : ℝ :=
  if ((Function.surjInv l.β.surj i : Fin n) : ℕ) < a then ((n : ℝ) - a) * m else -(a : ℝ) * m

theorem tt_blk {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (a : ℕ) (m : ℝ) (h : ArtinAllFieldsProofs.P3_11.Refl l a) (b : Fin n) :
    tt l a m (l.β.blk b) = if (b : ℕ) < a then ((n : ℝ) - a) * m else -(a : ℝ) * m := by
  have e := h.2.2 _ b (Function.surjInv_eq l.β.surj (l.β.blk b))
  simp only [tt, e]

theorem isArchimedeanSplitCentral_sA {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (a : ℕ) (m : ℝ) (h : ArtinAllFieldsProofs.P3_11.Refl l a) :
    TwistedTraceFormula.S.IsArchimedeanSplitCentral (K := K) l (tt l a m) (ArtinAllFieldsProofs.P3_11.sA K n a m) := by
  refine ⟨fun w i j => ?_, fun w i j => ?_, rfl⟩
  · show (ArtinAllFieldsProofs.P3_11.sD ℝ n a m).val i j = _
    by_cases e : i = j <;> simp [ArtinAllFieldsProofs.P3_11.sD, tt_blk l a m h, e]
  · show (ArtinAllFieldsProofs.P3_11.sD ℂ n a m).val i j = _
    by_cases e : i = j <;> simp [ArtinAllFieldsProofs.P3_11.sD, tt_blk l a m h, e]

theorem re_eA_eq_of_re_eq {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (a : ℕ) (m : ℝ)
    (h : ArtinAllFieldsProofs.P3_11.Refl l a) (hz : ∀ i j, (z i).re = (z j).re) :
    (TwistedTraceFormula.S.eA K l z (tt l a m)).re = (Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, (z i).re = c :=
    ⟨(z (l.β.blk ⟨0, lt_trans h.1 h.2.1⟩)).re, fun i => hz _ _⟩
  have h0 : ∑ b : Fin n, ((if (b : ℕ) < a then ((n : ℝ) - a) * m else -(a : ℝ) * m)) = 0 := by
    have : ∀ b : Fin n, (if (b : ℕ) < a then ((n : ℝ) - a) * m else -(a : ℝ) * m) =
        (n : ℝ) * m * (if (b : ℕ) < a then 1 else 0) - a * m := by
      intro b; split <;> ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt,
      min_eq_right h.2.1.le]
    simp; ring
  have h1 := first_rho l.β a h.2.1.le h.2.2
  have h2 : ∑ b : Fin n, (l.β.rho (l.β.blk b)).re = 0 := by
    exact rho_zero l.β
  have e1 : (TwistedTraceFormula.S.eA K l z (tt l a m)).re =
      (Module.finrank ℚ K : ℝ) * ∑ i, (l.m i : ℝ) * ((c + (l.β.rho i).re) * tt l a m i) := by
    simp only [TwistedTraceFormula.S.eA, UnitaryTraceFormula.InducedLocalComponent.rP_eq_rho, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.mul_im, hc i]
    ring
  rw [e1, sum_blk l fun i => (c + (l.β.rho i).re) * tt l a m i]
  have e2 : ∀ b : Fin n, (c + (l.β.rho (l.β.blk b)).re) * tt l a m (l.β.blk b) =
      c * (if (b : ℕ) < a then ((n : ℝ) - a) * m else -(a : ℝ) * m) +
        ((n : ℝ) * m * (if (b : ℕ) < a then (l.β.rho (l.β.blk b)).re else 0) - a * m * (l.β.rho (l.β.blk b)).re) := by
    intro b; rw [tt_blk l a m h b]; split <;> ring
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1, h2]
  ring

end ArtinAllFieldsLemmas.UnequalExponents

theorem ArtinAllFieldsProofs.P3_11.expNe_holds : ArtinAllFieldsProofs.P3_11.ExpNe := by
  unfold ArtinAllFieldsProofs.P3_11.ExpNe
  intro K _ n l ρ z R Φ a hI hR hD hz
  obtain ⟨x, hx⟩ := hI.ne
  have hp : 0 < ‖Φ x‖ := norm_pos_iff.2 hx
  obtain ⟨m₀, hm⟩ := hD x (‖Φ x‖ / 2) (half_pos hp)
  have h := hm m₀ le_rfl
  rw [hI.eqvA _ _ x (ArtinAllFieldsLemmas.UnequalExponents.isArchimedeanSplitCentral_sA l a (m₀ : ℝ) hR), norm_smul, Complex.norm_exp,
    ArtinAllFieldsLemmas.UnequalExponents.re_eA_eq_of_re_eq l z a (m₀ : ℝ) hR hz] at h
  nlinarith [Real.exp_pos ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m₀ / 2)]
