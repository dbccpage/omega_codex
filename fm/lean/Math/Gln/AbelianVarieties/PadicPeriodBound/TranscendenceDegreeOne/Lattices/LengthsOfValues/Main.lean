import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.CongruenceLatticeShortVectors

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP
namespace N
variable {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] ℂ_[p]}
theorem norm_p (a : ℕ) : ‖(((p : PadicFieldIntegerSubring k) ^ a : PadicFieldIntegerSubring k) : ℂ_[p])‖ = ((p : ℝ) ^ a)⁻¹ := by
  have : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  simp [this]
theorem dvd_of {a b : PadicFieldIntegerSubring k} (h : ‖b.1‖ ≤ ‖a.1‖) (n : 0 < ‖a.1‖) : a ∣ b := by
  have m : PadicFieldIntegerSubring k ≤ k.toSubfield.toSubring := Subring.closure_le.2 fun _ h => h.1
  exact ⟨⟨b.1 / a.1, Subring.subset_closure ⟨k.div_mem (m b.2) (m a.2), by rw [norm_div]; exact div_le_one_of_le₀ h n.le⟩⟩,
    Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.1 n)).symm⟩
theorem num {ε t l L X J lam κ w ℓ g E : ℝ} (e : 0 ≤ ε) (e4 : ε ≤ 1 / 4) (et : 2 ≤ ε * t) (L0 : 0 < g) (hL : L = w * g) (w0 : 0 ≤ w)
    (d : (1 - ε) * L ≤ (t + 2) * l * (X + J)) (j : (t + 2) * l * J ≤ ε * L) (lk : lam ≤ κ) (l0 : 4 * ε * κ ≤ lam) (k0 : 0 ≤ κ) (x : 0 ≤ l * X)
    (a : t * l * (X * lam) ≤ g * ℓ + E) (b : E ≤ ε * t * (l * X) * κ) : w * (lam - 4 * ε * κ) ≤ ℓ := by
  have L' : 0 ≤ L := hL ▸ mul_nonneg w0 L0.le
  have h₁ : (1 - 2 * ε) * L ≤ (t + 2) * (l * X) := by linarith
  have h₂ : (1 - ε) * ((t + 2) * (l * X)) ≤ t * (l * X) := by nlinarith [mul_nonneg e x, mul_le_mul_of_nonneg_right et x]
  have h₃ : (1 - 3 * ε) * L ≤ t * (l * X) := by nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1 - ε), mul_nonneg (mul_nonneg e e) L']
  have ek := mul_nonneg e k0
  have h₄ := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ lam - ε * κ)
  have h₅ : lam - 4 * ε * κ ≤ (1 - 3 * ε) * (lam - ε * κ) := by nlinarith [mul_le_mul_of_nonneg_left lk e, mul_nonneg e ek]
  refine le_of_mul_le_mul_left ?_ L0
  nlinarith [mul_le_mul_of_nonneg_left h₅ L']
end N
open N
theorem freePointLengthStatement_holds : FreePointLengthStatement := by
  intro A dg K _ _ f δ hf
  obtain ⟨C₁, h₁⟩ := N.nrm hf
  obtain ⟨C₂, C0, h₂⟩ := core_W K dg
  obtain ⟨C, c₁, c₂, c₃⟩ : ∃ C : ℕ, C₁ ≤ C ∧ 3 * δ * card (B K) ≤ C ∧ 4 * C₂ + 2 ≤ C := ⟨C₁ + 3 * δ * card (B K) + ⌈4 * C₂ + 2⌉₊, by omega, by omega,
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
  refine ⟨C, fun p _ io r o j mo M rd x Ω κ _ _ _ ψ n t s ρ₀ h ε y I on fr w b h0 hs hr ht => ?_⟩
  have := I.fin
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have r0 := (o.fin j).2.1
  have : Nontrivial (o.O j) := ⟨1, 0, fun e => by
    have := (o.ker j 1).1 ((map_one _).trans e)
    exact this.not_gt (by simpa using inv_lt_one_of_one_lt₀ (one_lt_pow₀ p1 r0.ne'))⟩
  obtain ⟨q, q2, cO, cq⟩ := MumfordTateTateForms.LU.card_pow (o.π j p) (r j) (by rw [← map_pow, o.ker, norm_p]) fun z hz => by
    obtain ⟨z, rfl⟩ := o.surj j z
    rw [← map_mul, o.ker, Subring.coe_mul, norm_mul, ← pow_one (p : PadicFieldIntegerSubring _), norm_p, inv_mul_le_iff₀ (by positivity)] at hz
    rw [← map_pow]
    refine map_dvd _ (dvd_of (hz.trans_eq ?_) (by rw [norm_p]; positivity))
    rw [norm_p, show (p : ℝ) ^ r j = p ^ 1 * p ^ (r j - 1) by rw [← pow_add]; congr 1; omega, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨g, hg⟩ : ∃ g, g = Real.log (Nat.card (o.O j)) := ⟨_, rfl⟩
  rw [← hg] at ht
  have l2 : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have lq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast q2)
  have gq : g = r j * Real.log q := by rw [hg, cO, Nat.cast_pow, Real.log_pow]
  have r0' : (0 : ℝ) < r j := by exact_mod_cast r0
  have q0 : 0 < Real.log q := by linarith
  have g0 : 0 < g := by rw [gq]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log (1 + card κ * card Ω * g) := ⟨_, rfl⟩
  rw [← hΛ] at ht
  have Λ0 : 0 ≤ Λ := hΛ ▸ Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have et : 2 ≤ ε * t := le_trans ((by linarith : (2 : ℝ) ≤ C).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))) ht
  have e0 : 0 ≤ ε := le_of_not_gt fun e => by linarith [mul_nonneg (neg_nonneg.2 e.le) (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero fun z => by norm_num [z] at et
  have lk : lg y / (n * δ) ≤ card κ := div_le_of_le_mul₀ (by positivity) (by positivity) ((sub_length_le_card mo.mass y).trans_eq (by simp))
  by_contra! bad
  have pos := (mul_pos_iff.1 ((sub_length_nonneg _).trans_lt bad)).resolve_right fun k => k.1.not_ge (Nat.cast_nonneg _)
  have k0 : (0 : ℝ) ≤ card κ := Nat.cast_nonneg _
  have e4 : ε ≤ 1 / 4 := le_of_not_gt fun e => by linarith [pos.2, mul_le_mul_of_nonneg_right e.le k0]
  have nd : (0 : ℝ) < n * δ := lt_of_le_of_ne (by positivity) fun z => by rw [← z, div_zero] at pos; linarith [pos.2, mul_nonneg e0 k0]
  have w1 : (1 : ℝ) ≤ card Ω := by exact_mod_cast Nat.cast_pos.1 pos.1
  have d0 : (0 : ℝ) < card (B K) := Nat.cast_pos.2 card_pos
  have nt : (0 : ℝ) ≤ C * n * t := by positivity
  have ρr : ρ₀ ≤ r j := by exact_mod_cast (by linarith [mul_le_mul_of_nonneg_right e4 r0'.le] : (ρ₀ : ℝ) ≤ r j)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = n * δ * card (B K) := ⟨_, rfl⟩
  have J0 : 0 < J := hJ ▸ mul_pos nd d0
  have u0 : 0 < (t + 2) * Real.log 2 * J := by have := l2.1; positivity
  have v0 : 0 ≤ (r j - ρ₀ : ℝ) * card Ω * Real.log q := by have := sub_nonneg.2 (Nat.cast_le (α := ℝ).2 ρr); positivity
  set D := ⌊(r j - ρ₀ : ℝ) * card Ω * Real.log q / ((t + 2) * Real.log 2 * J)⌋₊ with hD
  have D₁ := (le_div_iff₀ u0).1 (Nat.floor_le (div_nonneg v0 u0.le))
  have D₂ := (div_lt_iff₀ u0).1 (Nat.lt_floor_add_one ((r j - ρ₀ : ℝ) * card Ω * Real.log q / ((t + 2) * Real.log 2 * J)))
  rw [← hD] at D₁ D₂
  clear_value D
  have wq : 0 ≤ card Ω * Real.log q := by positivity
  have a := h₂ (fun z => ψ (N.mo z)) t D h y I w b fun c c0 cb => ?_
  · simp only [card_prod, Fintype.card_fin, Nat.cast_mul, mu] at a
    clear h₁ h₂ cq hD
    rw [← hg] at a
    have X0 : 0 ≤ D * J := by positivity
    refine bad.not_ge (num (l := Real.log 2) (X := D * J) (J := J) e0 e4 et g0 rfl pos.1.le ?_ ?_ lk (by linarith [pos.2]) k0 (by have := l2.1; positivity)
      (Eq.trans_le (by rw [mul_assoc (D : ℝ), hJ, mul_right_comm _ (card (B K) : ℝ), mul_div_cancel₀ _ nd.ne', mul_comm (lg y)]) (a.trans_eq (add_assoc _ _ _))) ?_)
    · rw [gq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (ρ₀ : ℝ) ≤ ε * r j) wq]
    · have c : (3 * δ * card (B K) : ℝ) ≤ C := by exact_mod_cast c₂
      calc (t + 2) * Real.log 2 * J ≤ 3 * t * Real.log q * J := by gcongr; linarith
        _ = 3 * δ * card (B K) * n * t * (1 * Real.log q) := by rw [hJ]; ring
        _ ≤ C * n * t * (card Ω * Real.log q) := by gcongr
        _ ≤ ε * r j * (card Ω * Real.log q) := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (Nat.cast_nonneg ρ₀)).trans hr) wq
        _ = _ := by rw [gq]; ring
    · have m : (card κ * (n * δ) * D * card (B K) : ℝ) = D * J * card κ := by rw [hJ]; ring
      have x : D * J ≤ card Ω * g := by
        rw [gq]; linarith [mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right t1 (by linarith : 0 ≤ Real.log 2)] : 1 ≤ (t + 2) * Real.log 2) X0, mul_nonneg (Nat.cast_nonneg ρ₀) wq]
      have z : Real.log (2 * (D * J * card κ) + 2) ≤ 1 + Λ := by
        refine (Real.log_le_log (by positivity) (y := 2 * (1 + card κ * card Ω * g)) (by linarith [mul_le_mul_of_nonneg_right x k0])).trans ?_
        rw [Real.log_mul two_ne_zero (by positivity)]; linarith
      have z' : h + C₂ + C₂ * (1 + Λ) ≤ ε * t * Real.log 2 := by
        linarith [mul_le_mul_of_nonneg_right c₃ (by positivity : 0 ≤ h + 1 + Λ), mul_le_mul_of_nonneg_left l2.1.le (by linarith : 0 ≤ ε * t),
          mul_nonneg C0 h0, mul_nonneg C0 Λ0]
      rw [m]
      calc _ ≤ (h + C₂) * (D * J * card κ) + C₂ * (D * J * card κ * (1 + Λ)) := add_le_add (le_of_eq (by rw [hJ]; ring)) (by gcongr)
        _ = (h + C₂ + C₂ * (1 + Λ)) * (D * J * card κ) := by ring
        _ ≤ ε * t * Real.log 2 * (D * J * card κ) := by gcongr
        _ = _ := by ring
  obtain ⟨P, P0, dP, cP, hP⟩ := h₁ n t c c0 cb
  obtain ⟨G, hG⟩ := hP _ _ ψ _ _ on
  have s₁ : C₁ * (n + t + 1) ≤ s := (Nat.mul_le_mul_right _ c₁).trans hs
  have F := fr P P0 (dP.trans ((Nat.mul_le_mul_left _ (by omega)).trans s₁)) fun k => (cP k).trans (pow_le_pow_right₀ one_le_two s₁)
  rw [show Polynomial.aeval x.1 P = (Polynomial.aeval x P).1 from
    (Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := (PadicFieldIntegerSubring _).subtype) (Subsingleton.elim _ _) P x).trans (by simp) |>.symm] at F
  obtain ⟨z, hz⟩ := dvd_of ((norm_p ρ₀).trans_le F) (lt_of_lt_of_le (by positivity) F)
  rw [show Polynomial.aeval (o.π j x) P = o.π j (Polynomial.aeval x P) from Polynomial.aeval_algHom_apply (o.π j).toIntAlgHom x P] at hG
  refine le_trans ?_ ((cq ρ₀ Ω).ge.trans (Nat.card_mono (Set.toFinite _) ?_))
  · have : 0 < q := by omega
    rw [← Nat.cast_le (α := ℝ), ← Real.log_le_log_iff (by positivity) (by positivity)]
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_sub ρr, card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    exact Eq.trans_le (by rw [hJ]; ring) D₁
  · rintro _ ⟨v, rfl⟩
    exact ⟨G *ᵥ (o.π j z • v), by rw [mulVec_mulVec, hG, smul_mulVec, one_mulVec, smul_smul, ← map_mul, ← hz, map_pow]⟩
theorem lengths_of_values_main : FreePointLengthStatement ∧ GeneralPointLengthStatement := ⟨freePointLengthStatement_holds, lengths_of_values_general_point⟩

end TranscendenceDegreeOne.E
