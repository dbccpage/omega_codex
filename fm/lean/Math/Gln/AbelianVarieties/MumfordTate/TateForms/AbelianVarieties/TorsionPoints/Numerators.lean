import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaQuotients
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.IteratedDerivatives

open Complex Matrix NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem numerator_exponent_le {C₀ Ch C' κ P ν D t L e W lw c : ℕ} (hν : 1 ≤ ν)
    (ht : C₀ + Ch * (κ + 2) * (P + 2) + C' * (κ + 2) + 2 ≤ t) (he : e ≤ t * D) (hW : W ≤ (κ + 2) * D)
    (hlw : lw ≤ P + L + 1) (hc : c ≤ D * (L + 1)) :
    C₀ * ν * e + Ch * ν * W * lw + c ≤ (C₀ + Ch * (κ + 2) * (P + 2) + C' * (κ + 2) + 2) * ν * D * (t + L) := by
  have key : ∀ a A B X Y s L' : ℕ, 1 ≤ s → X ≤ A * s → Y ≤ A * L' →
      a * s + (X + Y) + (L' + 1) ≤ (a + A + B + 2) * (s + L') := by
    intro a A B X Y s L' hs hX hY
    nlinarith [Nat.zero_le (a * L'), Nat.zero_le (B * s), Nat.zero_le (B * L')]
  have ht1 : 1 ≤ t := le_trans (by omega) ht
  have hA1 : Ch * (κ + 2) * (P + 1) ≤ Ch * (κ + 2) * (P + 2) * t :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ ht1)
  have hA2 : Ch * (κ + 2) * L ≤ Ch * (κ + 2) * (P + 2) * L :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hI := key C₀ (Ch * (κ + 2) * (P + 2)) (C' * (κ + 2)) _ _ t L ht1 hA1 hA2
  have h1 : C₀ * ν * e ≤ ν * D * (C₀ * t) :=
    (Nat.mul_le_mul_left _ he).trans_eq (by ring)
  have h2 : Ch * ν * W * lw ≤ ν * D * (Ch * (κ + 2) * (P + 1) + Ch * (κ + 2) * L) :=
    calc Ch * ν * W * lw ≤ Ch * ν * ((κ + 2) * D) * (P + L + 1) := by gcongr
      _ = ν * D * (Ch * (κ + 2) * (P + 1) + Ch * (κ + 2) * L) := by ring
  have h3 : c ≤ ν * D * (L + 1) := hc.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hν))
  calc C₀ * ν * e + Ch * ν * W * lw + c
      ≤ ν * D * (C₀ * t) + ν * D * (Ch * (κ + 2) * (P + 1) + Ch * (κ + 2) * L) + ν * D * (L + 1) :=
        Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = ν * D * (C₀ * t + (Ch * (κ + 2) * (P + 1) + Ch * (κ + 2) * L) + (L + 1)) := by ring
    _ ≤ ν * D * ((C₀ + Ch * (κ + 2) * (P + 2) + C' * (κ + 2) + 2) * (t + L)) := Nat.mul_le_mul_left _ hI
    _ = _ := by ring

theorem num_ex : AllG fun {_ _ g Φ K _} G l => ∀ C₀, ∃ C, ∀ ν ≠ 0, ∀ X : Tow Φ K (l ^ ν),
    (∀ m i α, X.Nice (C₀ * ν) (C₀ * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩) → ∀ D ≠ 0, ∀ t ≥ C, ∃ N₀ : ℕ, N₀ ≠ 0 ∧
    ∀ (a : Fin G.κ → ℕ) (d : Fin (g + g) →₀ ℕ) (x : Fin (g + g) → ZMod (l ^ ν)), (∀ s, a s ≤ D) → d.degree ≤ D → ∃ f : X.S,
      X.HasIntegralSize (C * ν * D * (t + Nat.log 2 D)) f ∧ ∀ (σ : X.G) (τ : Φ.T), (σ.1 f).1 τ = N₀ * ((σ.1 ⟨_, X.fibreDerivative_mem (fun i => (x i).val) Φ.o 0⟩).1 τ ^ (t * D) *
        (∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ s, G.fn s x τ ^ a s) (l ^ ν) (fun i => ((X.r σ *ᵥ x) i).val) τ)) := by
  intro K₀ n g l _ Φ K h hK hf hee Z G C₀
  have hS : Std Φ K l := ⟨h, hK, hf⟩
  obtain ⟨Ch, C', H⟩ := expansionPolynomial_holds K₀ n g l Φ K h hK hf hee Z G C₀
  refine ⟨C₀ + Ch * (G.κ + 2) * (Nat.log 2 (G.κ + 4) + 2) + C' * (G.κ + 2) + 2, fun ν hν X hX D hD t ht => ?_⟩
  refine ⟨((G.κ + 1) * D + 1).factorial, Nat.factorial_ne_zero _, fun a d x ha hd => ?_⟩
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD
  have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr hν
  have hWle : (G.κ + 1) * D + 1 ≤ (G.κ + 2) * D := by
    have : (G.κ + 2) * D = (G.κ + 1) * D + D := by ring
    omega
  have hCW : C' * ((G.κ + 1) * D + 1) < t * D := by
    calc C' * ((G.κ + 1) * D + 1) ≤ C' * ((G.κ + 2) * D) := Nat.mul_le_mul_left _ hWle
      _ = (C' * (G.κ + 2)) * D := by ring
      _ < t * D := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hW : (Finsupp.equivFunOnFinite.symm a).degree + d.degree < (G.κ + 1) * D + 1 := by
    rw [Finsupp.degree_eq_sum]
    have h1 : ∑ i, (Finsupp.equivFunOnFinite.symm a) i ≤ G.κ * D := by
      calc ∑ i, (Finsupp.equivFunOnFinite.symm a) i ≤ ∑ _i : Fin G.κ, D := Finset.sum_le_sum fun i _ => ha i
        _ = G.κ * D := by simp
    have h2 : (G.κ + 1) * D = G.κ * D + D := by ring
    omega
  obtain ⟨F, hF⟩ := H ν hν X hX (Finsupp.equivFunOnFinite.symm a) d _ hW
  haveI : NeZero (l ^ ν) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  set m : Fin (g + g) → ℤ := fun i => ((x i).val : ℤ) with hm
  refine ⟨((∏ i, (d i).factorial : ℕ) : X.S) * (⟨_, X.fibreDerivative_mem m Φ.o 0⟩ ^ (t * D - C' * ((G.κ + 1) * D + 1)) * F m), ?_, fun σ τ => ?_⟩
  · have hSz := X.isSz hS
    have h0 : (0 : Fin g →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    have h22 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    have hY1 : X.HasIntegralSize (C₀ * ν) ⟨_, X.fibreDerivative_mem m Φ.o 0⟩ :=
      hSz.mono (Tow.Nice.sz hS (hX m Φ.o 0)) (by rw [h0, h22]; simp)
    have hF1 := Tow.Nice.sz hS (hF m).1
    have hP := hSz.mul (hSz.pow hY1 (t * D - C' * ((G.κ + 1) * D + 1))) hF1
    have hc : (∏ i, (d i).factorial : ℕ) ≤ 2 ^ (D * (Nat.log 2 D + 1)) := by
      have h1 : (∏ i, (d i).factorial : ℕ) ≤ (∑ i, d i).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)
      rw [← Finsupp.degree_eq_sum] at h1
      calc (∏ i, (d i).factorial : ℕ) ≤ d.degree.factorial := h1
        _ ≤ D.factorial := Nat.factorial_le hd
        _ ≤ D ^ D := Nat.factorial_le_pow D
        _ ≤ (2 ^ (Nat.log 2 D + 1)) ^ D := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) D).le D
        _ = 2 ^ (D * (Nat.log 2 D + 1)) := by rw [← pow_mul, mul_comm]
    have hs := hSz.sum ({()} : Finset Unit) (fun _ => ((∏ i, (d i).factorial : ℕ) : ℤ))
      (fun _ => ⟨_, X.fibreDerivative_mem m Φ.o 0⟩ ^ (t * D - C' * ((G.κ + 1) * D + 1)) * F m) _ (D * (Nat.log 2 D + 1))
      (fun _ _ => hP) (by simp only [Finset.sum_singleton, Nat.abs_cast]; exact_mod_cast hc)
    rw [Finset.sum_singleton, zsmul_eq_mul, Int.cast_natCast] at hs
    refine hSz.mono hs ?_
    have hlw : Nat.log 2 ((G.κ + 1) * D + 1 + 2) ≤ Nat.log 2 (G.κ + 4) + Nat.log 2 D + 1 := by
      have e1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (G.κ + 4)
      have e2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) D
      have e3 : (G.κ + 1) * D + 1 + 2 < 2 ^ (Nat.log 2 (G.κ + 4) + Nat.log 2 D + 2) := by
        calc (G.κ + 1) * D + 1 + 2 ≤ (G.κ + 4) * D := by
              have : (G.κ + 4) * D = (G.κ + 2) * D + 2 * D := by ring
              omega
          _ < 2 ^ (Nat.log 2 (G.κ + 4)).succ * 2 ^ (Nat.log 2 D).succ := mul_lt_mul'' e1 e2 (Nat.zero_le _) (Nat.zero_le _)
          _ = _ := by rw [← pow_add]; congr 1 <;> omega
      have := Nat.log_lt_of_lt_pow (by omega) e3
      omega
    exact numerator_exponent_le hν1 ht (Nat.sub_le _ _) hWle hlw le_rfl
  · set m' : Fin (g + g) → ℤ := fun i => (((X.r σ *ᵥ x) i).val : ℤ) with hm'
    have hx : (fun i => (m i : ZMod (l ^ ν))) = x := by
      funext i; simp [hm, ZMod.natCast_zmod_val]
    have hcast : (fun i => (m' i : ZMod (l ^ ν))) = X.r σ *ᵥ fun i => (m i : ZMod (l ^ ν)) := by
      rw [hx]; funext i; simp [hm', ZMod.natCast_zmod_val]
    have hmap : (σ.1 (((∏ i, (d i).factorial : ℕ) : X.S) * (⟨_, X.fibreDerivative_mem m Φ.o 0⟩ ^ (t * D - C' * ((G.κ + 1) * D + 1)) * F m))).1 τ
        = ((∏ i, (d i).factorial : ℕ) : ℂ) * ((σ.1 ⟨_, X.fibreDerivative_mem m Φ.o 0⟩).1 τ ^ (t * D - C' * ((G.κ + 1) * D + 1)) * (σ.1 (F m)).1 τ) := by
      rw [map_mul, map_mul, map_pow, map_natCast]
      first
        | rfl
        | (simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]; done)
        | (simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]; push_cast; ring)
    rw [hmap]
    by_cases hz : Φ.Y (l ^ ν) m' Φ.o τ ≠ 0
    · have e := (hF m).2 σ m' τ hcast hz
      simp only [Finsupp.coe_equivFunOnFinite_symm] at e
      rw [e]
      have hpow : ∀ z : ℂ, z ^ (t * D) = z ^ (t * D - C' * ((G.κ + 1) * D + 1)) * z ^ (C' * ((G.κ + 1) * D + 1)) :=
        fun z => by rw [← pow_add, Nat.sub_add_cancel hCW.le]
      rw [hpow]; ring
    · push_neg at hz
      have hY0 : (σ.1 ⟨_, X.fibreDerivative_mem m Φ.o 0⟩).1 τ = 0 := by
        obtain ⟨ev, c0, hev, e1⟩ := tow_ev X σ τ hcast
        rw [hev, e1, thetaJet_zero_eq_twistedTheta]
        have : Φ.Ψ Φ.o (rq (l ^ ν) (8 • m')) τ 0 = 0 := by rwa [Raw.Y] at hz
        rw [this, mul_zero]
      have he0 : t * D - C' * ((G.κ + 1) * D + 1) ≠ 0 := by omega
      have htD : t * D ≠ 0 := by omega
      rw [hY0, zero_pow he0, zero_pow htD]; simp

end MumfordTateTateForms.LU
