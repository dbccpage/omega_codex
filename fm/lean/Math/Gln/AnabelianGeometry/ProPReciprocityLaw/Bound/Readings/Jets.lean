import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

set_option autoImplicit false

open MvPowerSeries MumfordTateTateForms.LG
open scoped Pointwise

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

variable {𝔉 : MumfordTateTateForms.LG.Families}

theorem card_antidiagonal_le {n M : ℕ} {β : Fin n →₀ ℕ} (h : ∀ i, β i ≤ M) :
    (Finset.HasAntidiagonal.antidiagonal β).card ≤ 2 ^ (M * n) := by
  refine (Finset.card_le_card_of_injOn (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => ⇑x.1)
    (t := Fintype.piFinset fun _ => Finset.range (2 ^ M)) (fun x hx => ?_)
    fun x hx y hy e => ?_).trans (by simp [pow_mul])
  · obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      ((le_of_add_le_left (h i)).trans_lt Nat.lt_two_pow_self)
  · have e : x.1 = y.1 := DFunLike.coe_injective e
    refine Prod.ext e (add_left_cancel (a := x.1) ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hx, e,
      Finset.HasAntidiagonal.mem_antidiagonal.1 hy]

theorem factorial_pow_le (M n : ℕ) : M.factorial ^ n ≤ 2 ^ (M * M * n) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (M.factorial_le_pow.trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _

theorem le_norm_factorial (p : ℕ) [hp : Fact p.Prime] (M : ℕ) :
    ((p : ℝ) ^ M)⁻¹ ≤ ‖(M.factorial : ℂ_[p])‖ := by
  have h : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.1.pos
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 M.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h (padicValNat_factorial_le p M))

variable {K₀ K : IntermediateField ℚ ℂ} {n g l N p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {X : Tow Φ K N} (φ : X.S →+* ℂ_[p])

noncomputable def sheetTaylor (f : X.S) (σ : X.G) : MvPowerSeries (Fin n) ℂ_[p] :=
  fun β => φ (X.D β (σ.1 f)) / (∏ i, (β i).factorial : ℕ)

def SmallJets (M s : ℕ) (a : ℂ_[p]) (P : X.G → MvPowerSeries (Fin n) ℂ_[p]) : Prop :=
  ∀ β : Fin n →₀ ℕ, (∀ i, β i ≤ M) → ∃ E, X.HasIntegralSize s E ∧ ∀ σ : X.G, φ (σ.1 E) = a * coeff β (P σ)

theorem apply_of_mem_base {f : X.S} (h : f.1 ∈ RegK Φ K) (σ : X.G) : σ.1 f = f :=
  (X.fixed f).2 h _ σ.2

variable {φ} {M s s' : ℕ} {a a' : ℂ_[p]} {P P' : X.G → MvPowerSeries (Fin n) ℂ_[p]}
  (st : Std Φ K l)

include st

theorem size_natCast {m : ℕ} (h : m ≤ 2 ^ s) : X.HasIntegralSize s (m : X.S) := by
  simpa using (X.isSz st).sum' (Finset.range m) (fun _ => 1) 0 s (fun _ _ => (X.isSz st).one)
    (by simpa using h)

namespace SmallJets

theorem mono (h : SmallJets φ M s a P) (le : s ≤ s') : SmallJets φ M s' a P :=
  fun β hβ => (h β hβ).imp fun _ => And.imp_left fun z => (X.isSz st).mono z le

theorem one : SmallJets φ M 0 1 1 := fun β _ => by
  by_cases h : β = 0
  · exact ⟨1, (X.isSz st).one, fun _ => by simp [h]⟩
  · exact ⟨0, (X.isSz st).zero _, fun _ => by simp [coeff_one, h]⟩

theorem scale (h : SmallJets φ M s a P) {d : X.S} (hd : d.1 ∈ RegK Φ K) (z : X.HasIntegralSize s' d) :
    SmallJets φ M (s' + s) (φ d * a) P := fun β hβ => by
  obtain ⟨E, zE, e⟩ := h β hβ
  exact ⟨d * E, (X.isSz st).mul z zE, fun σ => by
    rw [map_mul, map_mul, apply_of_mem_base hd, e, mul_assoc]⟩

theorem mul (h : SmallJets φ M s a P) (h' : SmallJets φ M s' a' P') :
    SmallJets φ M (s + s' + M * n) (a * a') (P * P') := fun β hβ => by
  choose! E z e using h
  choose! E' z' e' using h'
  have le : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal β, (∀ i, x.1 i ≤ M) ∧ ∀ i, x.2 i ≤ M := by
    intro x hx
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact ⟨fun i => le_of_add_le_left (hβ i), fun i => le_of_add_le_right (hβ i)⟩
  refine ⟨_, (X.isSz st).sum' _ (fun x => E x.1 * E' x.2) _ _
    (fun x hx => (X.isSz st).mul (z _ (le x hx).1) (z' _ (le x hx).2))
    (card_antidiagonal_le hβ), fun σ => ?_⟩
  rw [map_sum, map_sum, Pi.mul_apply, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_mul, map_mul, e _ (le x hx).1, e' _ (le x hx).2, mul_mul_mul_comm]

theorem of_mem_pow {m : ℕ} (h : P ∈ {P | SmallJets φ M s a P} ^ m) :
    SmallJets φ M (m * (s + M * n)) (a ^ m) P := by
  induction m generalizing P with
  | zero =>
    obtain rfl : P = 1 := by simpa using h
    simpa using one st
  | succ m ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨P, h, P', h', rfl⟩ := h
    exact ((ih h).mul st h').mono st (le_of_eq (by ring))

theorem taylor {f : X.S} (h : X.Nice M M f) :
    SmallJets φ M (M * M * n + (M + M * (n * M) * (n * M + 2))) (M.factorial ^ n : ℕ)
      (sheetTaylor φ f) := fun β hβ => by
  have dvd : ∏ i, (β i).factorial ∣ M.factorial ^ n := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _
      fun i _ => Nat.factorial_dvd_factorial (hβ i)
  have deg : β.degree ≤ n * M := by
    simpa [Finsupp.degree_eq_sum] using Finset.sum_le_card_nsmul .univ β M fun i _ => hβ i
  refine ⟨(M.factorial ^ n / ∏ i, (β i).factorial : ℕ) * X.D β f, (X.isSz st).mul
    (size_natCast st ((Nat.div_le_self _ _).trans (factorial_pow_le M n)))
    ((X.isSz st).mono (h β) ?_), fun σ => ?_⟩
  · gcongr
    exact (Nat.log_le_self _ _).trans (by omega)
  · rw [map_mul, map_mul, map_natCast, map_natCast, Nat.cast_div_charZero dvd,
      show σ.1 (X.D β f) = X.D β (σ.1 f) from Subtype.ext (X.comm σ β f), mul_comm_div]
    rfl

theorem centre {d : X.S} (hd : d.1 ∈ RegK Φ K) (z : X.HasIntegralSize s d) {w : MvPowerSeries (Fin n) ℂ_[p]}
    (h : ∀ β, ∃ f : X.S, f.1 ∈ RegK Φ K ∧ X.HasIntegralSize s f ∧ φ d * coeff β w = φ f) {c : ℕ} (hc : c ≤ M) :
    SmallJets φ M (s + M + 1) (φ d) fun _ => w + c := fun β _ => by
  obtain ⟨f, hf, zf, e⟩ := h β
  refine ⟨f + d * (if β = 0 then c else 0 : ℕ), (X.isSz st).add ((X.isSz st).mono zf (by omega))
    ((X.isSz st).mul z (size_natCast st (le_trans (by split_ifs <;> omega)
      (Nat.lt_two_pow_self (n := M)).le))), fun σ => ?_⟩
  simp only [map_add, map_mul, map_natCast, apply_of_mem_base hf, apply_of_mem_base hd, mul_add, e]
  rw [← map_natCast (C (σ := Fin n) (R := ℂ_[p])) c, coeff_C, Nat.cast_ite, Nat.cast_zero]

end SmallJets

theorem exists_denominator {Ax : Type} [Fintype Ax] (big : n * n + 3 * n + Fintype.card Ax + 3 ≤ M)
    {d : X.S} (hd : d.1 ∈ RegK Φ K) (z : X.HasIntegralSize (M ^ 3) d) (val : ((p : ℝ) ^ M ^ 3)⁻¹ ≤ ‖φ d‖)
    {w : Ax → MvPowerSeries (Fin n) ℂ_[p]}
    (hw : ∀ u β, ∃ f : X.S, f.1 ∈ RegK Φ K ∧ X.HasIntegralSize (M ^ 3) f ∧ φ d * coeff β (w u) = φ f) :
    ∃ Δ : X.S, ((p : ℝ) ^ M ^ 6)⁻¹ ≤ ‖φ Δ‖ ∧
      ∀ (b α : X.S) (y : Fin n → X.S) (k : ℕ) (e : Fin n → ℕ) (c e' : Ax → ℕ), X.Nice M M b →
        X.Nice M M α → (∀ i, X.Nice M M (y i)) → k ≤ M → (∀ i, e i ≤ M) → (∀ u, c u ≤ M) →
        (∀ u, e' u ≤ M) → SmallJets φ M (M ^ 7) (φ Δ) (sheetTaylor φ b * sheetTaylor φ α ^ k *
          (∏ i, sheetTaylor φ (y i) ^ e i) * ∏ u, (fun _ => w u + c u) ^ e' u) := by
  have pos : 0 < M := by omega
  have le₁ : M ≤ M ^ 3 := Nat.le_self_pow (by omega) _
  have le₂ : n * M ^ 2 ≤ n * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
  have le₃ := Nat.mul_le_mul_right (M ^ 3) (show n * n + 3 * n + 3 ≤ M by omega)
  have le₄ := Nat.mul_le_mul_left n le₁
  have le₅ := Nat.zero_le (n * n * M ^ 3)
  have le₆ := Nat.zero_le (n * M ^ 3)
  let 𝒜 := {P | SmallJets φ M (M ^ 4) (φ d * (M.factorial ^ n : ℕ)) P}
  have base {P} (h : SmallJets φ M (M ^ 3 + M + 1) (φ d) P) : P ∈ 𝒜 := by
    have h := h.scale st (d := (M.factorial ^ n : ℕ)) (natCast_mem (RegK Φ K) _)
      (size_natCast st (factorial_pow_le M n))
    rw [map_natCast, mul_comm _ (φ d)] at h
    exact h.mono st (by linarith)
  have one : 1 ∈ 𝒜 := base (mul_one (φ d) ▸ ((SmallJets.one st).scale st hd z).mono st (by omega))
  have tay {f} (h : X.Nice M M f) : sheetTaylor φ f ∈ 𝒜 :=
    ((SmallJets.taylor st h).scale st hd z).mono st (by linarith)
  have pow {P k} (h : P ∈ 𝒜) (le : k ≤ M) : P ^ k ∈ 𝒜 ^ M :=
    Set.pow_subset_pow_right one le (Set.pow_mem_pow h)
  refine ⟨(d * (M.factorial ^ n : ℕ)) ^ M ^ 2, ?_, fun b α y k e c e' hb hα hy hk he hc he' => ?_⟩
  · have h : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
    have f := le_norm_factorial p M
    rw [map_pow, map_mul, map_natCast, Nat.cast_pow, norm_pow, norm_mul, norm_pow]
    calc ((p : ℝ) ^ M ^ 6)⁻¹ = (((p : ℝ) ^ M ^ 4)⁻¹) ^ M ^ 2 := by
          rw [inv_pow, ← pow_mul, ← pow_add]
      _ ≤ (((p : ℝ) ^ (M ^ 3 + M * n))⁻¹) ^ M ^ 2 := pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by linarith))) _
      _ = (((p : ℝ) ^ M ^ 3)⁻¹ * ((p : ℝ) ^ M)⁻¹ ^ n) ^ M ^ 2 := by
          rw [pow_add (p : ℝ), mul_inv, pow_mul, inv_pow]
      _ ≤ _ := by gcongr
  · have mem := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (tay hb) (pow (tay hα) hk))
      (Set.finsetProd_mem_finsetProd .univ _ _ fun i _ => pow (tay (hy i)) (he i)))
      (Set.finsetProd_mem_finsetProd .univ _ _ fun u _ =>
        pow (base (SmallJets.centre st hd z (hw u) (hc u))) (he' u))
    rw [Finset.prod_const, Finset.prod_const, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add,
      ← pow_add, Finset.card_fin, Finset.card_univ] at mem
    rw [map_pow, map_mul, map_natCast]
    refine (SmallJets.of_mem_pow st (Set.pow_subset_pow_right one ?_ mem)).mono st ?_
    · linarith [Nat.mul_le_mul_right M (show n + Fintype.card Ax + 2 ≤ M by omega)]
    · calc M ^ 2 * (M ^ 4 + M * n) ≤ M ^ 2 * (2 * M ^ 4) := Nat.mul_le_mul_left _ (by linarith)
        _ ≤ M ^ 2 * (M * M ^ 4) := by gcongr; omega
        _ = _ := by ring

end MainClauses.AnabelianReciprocity.ProP.Bound.Readings
