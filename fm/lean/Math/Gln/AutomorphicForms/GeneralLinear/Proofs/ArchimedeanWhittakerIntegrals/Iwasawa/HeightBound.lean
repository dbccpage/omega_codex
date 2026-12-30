import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.TorusEntryBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem fin (w ρ D R F Bq x : ℝ) (k N s m : ℕ) (hw : 0 ≤ w) (hρ : 1 ≤ ρ) (hD : 1 ≤ D) (hR : 1 ≤ R) (hF : 1 ≤ F) (hB : 0 ≤ Bq)
    (h : w * ρ ^ (k * N + k * s) ≤ Bq * R ^ m * (F * ρ ^ k * D ^ 2) ^ s) (hx0 : 0 ≤ x) (hx : x ≤ F * ρ ^ k * D ^ 2) :
    w * (1 + x) ^ N ≤ (2 * F) ^ N * F ^ s * Bq * (R * D) ^ (m + 2 * s + 2 * N) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : w * ρ ^ (k * N) ≤ Bq * R ^ m * F ^ s * D ^ (2 * s) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hρ0 (k * s))
    calc w * ρ ^ (k * N) * ρ ^ (k * s) = w * ρ ^ (k * N + k * s) := by rw [pow_add]; ring
      _ ≤ _ := h
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hA1 : 1 ≤ F * ρ ^ k * D ^ 2 := by
    have a := one_le_pow₀ hρ (n := k)
    have b := one_le_pow₀ hD (n := 2)
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h2 : (1 + x) ^ N ≤ (2 * F) ^ N * ρ ^ (k * N) * D ^ (2 * N) := by
    calc (1 + x) ^ N ≤ (2 * (F * ρ ^ k * D ^ 2)) ^ N := by gcongr; linarith
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have h3 : R ^ m * D ^ (2 * s + 2 * N) ≤ (R * D) ^ (m + 2 * s + 2 * N) := by
    rw [mul_pow]
    have a : R ^ m ≤ R ^ (m + 2 * s + 2 * N) := pow_le_pow_right₀ hR (by omega)
    have b : D ^ (2 * s + 2 * N) ≤ D ^ (m + 2 * s + 2 * N) := pow_le_pow_right₀ hD (by omega)
    gcongr
  calc w * (1 + x) ^ N ≤ w * ((2 * F) ^ N * ρ ^ (k * N) * D ^ (2 * N)) := mul_le_mul_of_nonneg_left h2 hw
    _ = (2 * F) ^ N * D ^ (2 * N) * (w * ρ ^ (k * N)) := by ring
    _ ≤ (2 * F) ^ N * D ^ (2 * N) * (Bq * R ^ m * F ^ s * D ^ (2 * s)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * F) ^ N * F ^ s * Bq * (R ^ m * D ^ (2 * s + 2 * N)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem geo (hdA : LowerTriangularMinorBound) (hdB : BlockLowerTriangularMinors) (hcc : St_cc) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ)
    (hy : Uni y) (ho : IsUnitaryGL o) (hX : X = y * dg t * o) (hL : IsLowerTriangularBlockSum X) (ρ D : ℝ)
    (hρ : ρ = ∏ i : Fin n, (if i.val + 1 < n then 1 + ‖(rt t i).val‖ else 1)) (hD : D = ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹) :
    1 ≤ ρ ∧ 1 ≤ D ∧ (∀ a b, ‖X.val a b‖ ≤ n.factorial * ρ ^ (n * n) * D ^ 2) ∧ hgt t ≤ (n.factorial * ρ ^ (n * n) * D ^ 2) ^ n := by
  obtain ⟨hlow, q, hcol, hrow, hblk⟩ := hL
  have hf : ∀ i : Fin n, (1 : ℝ) ≤ (if i.val + 1 < n then 1 + ‖(rt t i).val‖ else 1) := by
    intro i; split_ifs
    · linarith [norm_nonneg (rt t i).val]
    · exact le_rfl
  have hρ1 : 1 ≤ ρ := hρ ▸ one_le_prod _ hf
  have hξ : ∀ l, 0 < ‖X.val l l‖ := by
    intro l
    have hdet : X.val.det = ∏ i, X.val i i := Matrix.det_of_lowerTriangular _ (fun i j hij => hlow i j (OrderDual.toDual_lt_toDual.mp hij))
    have hne : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero
    rw [hdet, Finset.prod_ne_zero_iff] at hne
    exact norm_pos_iff.mpr (hne l (Finset.mem_univ _))
  have hτ : ∀ l, 0 < ‖(t l).val‖ := fun l => norm_pos_iff.mpr (t l).ne_zero
  have hD1 : 1 ≤ D := hD ▸ one_le_prod _ fun l => one_le_max_self_inv _ (hξ l)
  have hs : ∀ i j : Fin n, i.val + 1 = j.val → ‖(t i).val‖ ≤ ρ * ‖(t j).val‖ := by
    intro i j hij
    have hlt : i.val + 1 < n := hij ▸ j.isLt
    have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hij.symm
    have e : (rt t i).val = (t i).val * ((t j).val)⁻¹ := by simp [rt, hlt, hj]
    have h1 := le_prod _ hf i
    rw [← hρ, if_pos hlt, e, norm_mul, norm_inv] at h1
    have h2 : ‖(t i).val‖ * ‖(t j).val‖⁻¹ ≤ ρ := by linarith
    calc ‖(t i).val‖ = ‖(t i).val‖ * ‖(t j).val‖⁻¹ * ‖(t j).val‖ := by field_simp [(hτ j).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (hτ j).le
  have hA : ∀ j : Fin n, P (fun l => ‖X.val l l‖) j.val ≤ n.factorial * P (fun l => ‖(t l).val‖) j.val := by
    intro j
    have := (hdA 𝕜 n X y o t hy ho hX hlow j).1
    rwa [P_le (fun l => ‖X.val l l‖), P_le (fun l => ‖(t l).val‖)] at this
  have hB1 : P (fun l => ‖(t l).val‖) q.val = P (fun l => ‖X.val l l‖) q.val :=
    hdB 𝕜 n X y o t hy ho hX hlow q.val (fun a b h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · have : a = q := Fin.ext h.symm
        rw [this, hrow, if_neg (fun hh => by rw [← hh] at h2; omega)]
      · exact hblk a b (Fin.lt_def.mpr h2) (Fin.lt_def.mpr h))
  have hB2 : P (fun l => ‖(t l).val‖) (q.val + 1) = P (fun l => ‖X.val l l‖) (q.val + 1) :=
    hdB 𝕜 n X y o t hy ho hX hlow (q.val + 1) (fun a b h1 h2 => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with h | h
      · have : b = q := Fin.ext h
        rw [this, hcol, if_neg (fun hh => by rw [hh] at h1; omega)]
      · exact hblk a b (Fin.lt_def.mpr h) (Fin.lt_def.mpr h1))
  have hq : ‖X.val q q‖ = 1 := by rw [hcol]; simp
  obtain ⟨hi, hm⟩ := core hcc n (fun l => ‖(t l).val‖) (fun l => ‖X.val l l‖) ρ q hτ hξ hρ1 hs hA hB1 hB2 hq
  simp only [← hD] at hi hm
  have hr1 : 1 ≤ ρ ^ (n * n) := one_le_pow₀ hρ1
  have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  refine ⟨hρ1, hD1, fun a b => ?_, ?_⟩
  · rcases lt_trichotomy a b with h | h | h
    · rw [hlow a b h, norm_zero]; positivity
    · subst h
      have h1 : ‖X.val a a‖ ≤ D := by
        rw [hD]
        exact (le_max_left _ _).trans (le_prod (fun i => max ‖X.val i i‖ ‖X.val i i‖⁻¹) (fun l => one_le_max_self_inv _ (hξ l)) a)
      calc ‖X.val a a‖ ≤ D := h1
        _ = 1 * 1 * (D * 1) := by ring
        _ ≤ n.factorial * ρ ^ (n * n) * (D * D) := by gcongr
        _ = _ := by ring
    · have h1 := (hdA 𝕜 n X y o t hy ho hX hlow a).2 b h
      rw [P_lt (fun l => ‖X.val l l‖), P_le (fun l => ‖(t l).val‖)] at h1
      have h2 : 1 ≤ D * P (fun l => ‖X.val l l‖) (a.val + 1) := by
        rw [hD]; exact sub_ge (fun l => ‖X.val l l‖) hξ (fun l : Fin n => a.val + 1 ≤ l.val)
      calc ‖X.val a b‖ = ‖X.val a b‖ * 1 := (mul_one _).symm
        _ ≤ ‖X.val a b‖ * (D * P (fun l => ‖X.val l l‖) (a.val + 1)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = D * (‖X.val a b‖ * P (fun l => ‖X.val l l‖) (a.val + 1)) := by ring
        _ ≤ D * (n.factorial * (ρ ^ (n * n) * D)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hi _) (by positivity))) (by positivity)
        _ = _ := by ring
  · unfold hgt
    calc ∏ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ ∏ _j : Fin n, (n.factorial * ρ ^ (n * n) * D ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ => le_max_of_le_left (norm_nonneg _)) (fun j _ => hm j)
      _ = _ := by simp

end GeneralLinearForms.Proofs₂.IwasawaDecay
