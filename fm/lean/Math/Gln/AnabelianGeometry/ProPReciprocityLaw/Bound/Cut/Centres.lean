import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.UniformSize

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

open MumfordTateTateForms.LG MumfordTateTateForms.LU.S
open scoped MumfordTateTateForms.LU

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {J : Type}

def SmallQuotients (φ : RegK Φ K →+* ℂ_[p]) (s : ℕ) (w : J → MvPolynomial (Fin n) ℂ_[p]) : Prop :=
  ∃ d, hasUniformTowerSize Φ K s d ∧ ((p : ℝ) ^ s)⁻¹ ≤ ‖φ d‖ ∧
    ∀ a β, ∃ f, hasUniformTowerSize Φ K s f ∧ φ d * (w a).coeff β = φ f

variable {φ : RegK Φ K →+* ℂ_[p]} {s s' : ℕ} {w : J → MvPolynomial (Fin n) ℂ_[p]}

theorem SmallQuotients.mono (h : SmallQuotients φ s w) (hΦ : MumfordTateTateForms.LG.Std Φ K l) (hs : s ≤ s') :
    SmallQuotients φ s' w := by
  obtain ⟨d, hd, hv, hf⟩ := h
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  exact ⟨d, hasUniformTowerSize_mono hΦ hd hs, le_trans (by gcongr) hv,
    fun a β => (hf a β).imp fun f h => ⟨hasUniformTowerSize_mono hΦ h.1 hs, h.2⟩⟩

theorem SmallQuotients.comp (h : SmallQuotients φ s w) {J' : Type} (ε : J' → J) :
    SmallQuotients φ s fun a => w (ε a) :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1, fun a => h.2.2 (ε a)⟩) h

theorem SmallQuotients.rat (h : SmallQuotients φ s w) {io : ℂ →+* ℂ_[p]}
    (hmem : ∀ f, φ f ∈ padicClosureField p io K) (hnorm : ∀ f, ‖φ f‖ ≤ 1) : MumfordTateTateForms.LU.S.Rat Φ K io φ s w := by
  obtain ⟨d, hd, hv, hf⟩ := h
  have hp : (0 : ℝ) < p ^ s := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hd₀ : φ d ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hp).trans_le hv)
  refine rat_of_coeff_hasUniformTowerSize io φ s w d hd₀ hd fun a β => ?_
  obtain ⟨f, hf, he⟩ := hf a β
  have hq := (eq_inv_mul_iff_mul_eq₀ hd₀).2 he
  refine ⟨mem_padicClosureField.1 (hq ▸ mul_mem (inv_mem (hmem d)) (hmem f)), ?_, f, he, hf⟩
  rw [hq, norm_mul, norm_inv]
  exact (mul_le_of_le_one_right (by positivity) (hnorm f)).trans (inv_le_of_inv_le₀ hp hv)

theorem exists_smallQuotients_cen (hΦ : MumfordTateTateForms.LG.Std Φ K l) (φ : RegK Φ K →+* ℂ_[p]) {Γ : Type}
    [Fintype Γ] (B : ℕ) (G D : Γ → RegK Φ K) (hD : ∀ a, φ (D a) ≠ 0) :
    ∃ c : ℕ, ∀ κ N : ℕ, 0 < κ → N ≠ 0 → N ≤ 2 ^ κ ^ B → SmallQuotients φ (c * κ ^ B)
      (cen (B := B) κ (fun a => C (φ (G a))) (fun a => C (φ (D a))⁻¹) (C (N : ℂ_[p])⁻¹) X) := by
  classical
  have hp : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.2 (Fact.out : p.Prime).two_le
  choose sG hsG using fun a => exists_hasUniformTowerSize hΦ (G a)
  choose sD hsD using fun a => exists_hasUniformTowerSize hΦ (D a)
  obtain ⟨b, hb⟩ := Finite.exists_le sG
  obtain ⟨v, hv⟩ := pow_unbounded_of_one_lt ‖(φ (∏ a, D a))⁻¹‖ (one_lt_two.trans_le hp)
  refine ⟨2 + ∑ a, sD a + b + v, fun κ N hκ hN₀ hN => ?_⟩
  have hpos : 0 < κ ^ B := pow_pos hκ B
  have hpow (i : Fin B) : κ ^ (i.1 + 1) ≤ κ ^ B := Nat.pow_le_pow_right hκ i.2
  have hN' : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have hprod := hasUniformTowerSize_prod hΦ Finset.univ sD D fun a _ => hsD a
  have hd := hasUniformTowerSize_mul hΦ (hasUniformTowerSize_natCast hΦ hN) hprod
  set s := 2 * κ ^ B + ∑ a, sD a + b * κ ^ B + v with hs
  refine SmallQuotients.mono (s := s) ?_ hΦ (by
    simp only [hs, add_mul]
    gcongr <;> exact Nat.le_mul_of_pos_right _ hpos)
  refine ⟨N * ∏ a, D a, hasUniformTowerSize_mono hΦ hd (by omega), inv_le_of_inv_le₀ ?_ ?_, ?_⟩
  · simpa [hN₀, Finset.prod_eq_zero_iff, -norm_mul] using hD
  · calc ‖φ (N * ∏ a, D a)‖⁻¹ = ‖(N : ℂ_[p])⁻¹‖ * ‖(φ (∏ a, D a))⁻¹‖ := by
          rw [← norm_mul, ← mul_inv, norm_inv, map_mul, map_natCast]
      _ ≤ 2 ^ κ ^ B * (p : ℝ) ^ v := by
          gcongr
          exact (padicComplex_norm_inv_natCast_le hN₀).trans (by exact_mod_cast hN)
      _ ≤ (p : ℝ) ^ (κ ^ B + v) := by rw [pow_add]; gcongr
      _ ≤ (p : ℝ) ^ s := pow_le_pow_right₀ (one_le_two.trans hp) (by omega)
  let P (y : ℂ_[p]) : Prop := ∃ f, hasUniformTowerSize Φ K s f ∧ φ (N * ∏ a, D a) * y = φ f
  have hvalue {f : RegK Φ K} {u : ℕ} (hf : hasUniformTowerSize Φ K u f) (hu : u ≤ κ ^ B + b * κ ^ B) :
      P (φ f) := ⟨_, hasUniformTowerSize_mono hΦ (hasUniformTowerSize_mul hΦ hd hf) (by omega), (map_mul _ _ _).symm⟩
  have hG (a : Γ) {m : ℕ} (hm : m ≤ κ ^ B) : P (φ (G a) ^ m) :=
    map_pow φ _ _ ▸ hvalue (hasUniformTowerSize_pow hΦ (hsG a) m) (by nlinarith [hb a])
  have hnat {m : ℕ} (hm : m ≤ 2 ^ κ ^ B) : P m :=
    map_natCast φ m ▸ hvalue (hasUniformTowerSize_natCast hΦ hm) (Nat.le_add_right _ _)
  refine cen_coeff_induction P (by exact_mod_cast hnat (Nat.zero_le _))
    (by exact_mod_cast hnat Nat.one_le_two_pow) κ _ _ _ (fun a => pow_one (φ (G a)) ▸ hG a hpos)
    (fun a => ?_) ⟨_, hasUniformTowerSize_mono hΦ hprod (by omega), ?_⟩
    (fun i => by exact_mod_cast hnat (Nat.pow_le_pow_right two_pos (hpow i)))
    fun a i => hG a (hpow i)
  · obtain ⟨f, he, hf⟩ := exists_hasUniformTowerSize_prod_mul_inv hΦ φ D sD hsD hD a
    exact ⟨_, hasUniformTowerSize_mono hΦ (hasUniformTowerSize_mul hΦ (hasUniformTowerSize_natCast hΦ hN) hf) (by omega),
      by rw [map_mul, map_mul, mul_assoc, he]⟩
  · rw [map_mul, map_natCast, mul_right_comm, mul_inv_cancel₀ hN', one_mul]

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
