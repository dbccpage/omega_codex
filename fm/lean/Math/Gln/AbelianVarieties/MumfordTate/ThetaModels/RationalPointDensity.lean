import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ConjugationQuotient
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.Angle
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.CountableOrbitPairing

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

variable {Ω : Mat ℂ g} {F F' : (Fin (g + g) → ℝ) → ℂ}

theorem norm_expTwoPiI_eq_one (t : ℝ) : ‖ee t‖ = 1 := by
  have : (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [ee, this, norm_exp_ofReal_mul_I]

theorem expTwoPiI_ne_zero (t : ℝ) : ee t ≠ 0 := exp_ne_zero _

theorem translate_const_smul (a) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) : tr a (c • F) = c • tr a F := by
  funext x
  simp only [tr, Pi.smul_apply, smul_eq_mul]
  ring

theorem continuous_of_isSection (h : IsSec Ω F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := h
  have c1 : Continuous (rc : (Fin (g + g) → ℝ) → _) :=
    continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous fun x : Fin (g + g) → ℝ => rc (fs x) :=
    continuous_pi fun i => continuous_ofReal.comp (continuous_apply _)
  have c3 : Continuous fun x : Fin (g + g) → ℝ => NormalizedPeriodMatrix Ω *ᵥ rc x := continuous_const.matrix_mulVec c1
  rw [funext e]
  exact (continuous_const.mul (c2.dotProduct c3)).cexp.mul (hf.continuous.comp c3)

theorem isSection_linearCombination {T : Type} [Fintype T] {G : T → (Fin (g + g) → ℝ) → ℂ} (h : ∀ t, IsSec Ω (G t))
    (c : T → ℂ) : IsSec Ω fun x => ∑ t, c t * G t x := by
  choose f hf e using h
  refine ⟨fun z => ∑ t, c t * f t z, by fun_prop, fun x => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [e]; ring

theorem translate_two_smul_eq_of_sign_eigen (h : ∀ l : Fin (g + g) → ℤ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ tr (zr l) F = ε • F) (l) :
    tr (zr (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h l
  have := tr_tr (zr l) (zr l) F
  have z : RealAlternatingForm (zr l) (zr l) = 0 := by rw [realSymplecticForm_eq_dotProduct_sub, dotProduct_comm, sub_self]
  have y : zr l + zr l = zr (2 • l) := by ext; simp [zr, two_mul]
  rw [k, translate_const_smul, k, smul_smul, ← sq, e, one_smul, z, y] at this
  simpa [ee] using this.symm

theorem translate_two_smul_theta (hF : Facts g) (h : Sieg Ω) (l) : tr (zr (2 • l)) (thetaConstantWithChar Ω) = thetaConstantWithChar Ω :=
  translate_two_smul_eq_of_sign_eigen (fun l => ⟨_, by rw [sq, ← _root_.mul_zpow]; norm_num,
    hF.per Ω h l⟩) l

theorem rationalPoint_mul_smul {n e t : ℕ} (ht : t ≠ 0) (b : Fin n → ℤ) : rr (e * t) ((t : ℤ) • b) = rr e b := by
  ext i
  have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht
  simp only [rr, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_comm (e : ℝ), mul_div_mul_left _ _ this]

theorem dvd_mulVec_sub_mulVec_of_dvd_sub {n : ℕ} {L : ℤ} {A A' : Mat ℤ n} (h : ∀ i j, L ∣ (A - A') i j) (l i) :
    L ∣ (A *ᵥ l) i - (A' *ᵥ l) i := by
  rw [← Pi.sub_apply, ← sub_mulVec, mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => (h i j).mul_right _

theorem conjugate_translate_apply_rationalPoint {σ : ℂ ≃+* ℂ} {e N : ℕ} (hN : N ≠ 0) (he : e ∣ N) {U U₀ χ}
    (h : Conj σ N F F' U χ) (hp : ∀ l, tr (zr (2 • l)) F' = F')
    (k : ∀ i j, (2 * e ^ 2 : ℤ) ∣ (U - U₀) i j) (b l) :
    σ (tr (rr e b) F (rr N l)) = tr (rr e (U₀ *ᵥ b)) F' (rr N (U *ᵥ l)) := by
  obtain ⟨t, rfl⟩ := he
  have := (h.tr hN ((t : ℤ) • b)).1 l
  rw [mulVec_smul, rationalPoint_mul_smul (right_ne_zero_of_mul hN), rationalPoint_mul_smul (right_ne_zero_of_mul hN),
    tr_congr hp (left_ne_zero_of_mul hN) (dvd_mulVec_sub_mulVec_of_dvd_sub k b)] at this
  exact this

def nz4 {n : ℕ} (β : CharacteristicVector₂ n) : Fin n → ℤ := fun i => ((β i : ℕ) : ℤ)

theorem characteristic_eq_rationalPoint_four {n : ℕ} (β : CharacteristicVector₂ n) : ch β = rr 4 (nz4 β) := by
  ext; simp [ch, rr, nz4]

theorem exists_thetaCoordinate_eq_smul_translate (hF : Facts g) (h : Sieg Ω) {U : Mat ℤ (g + g)} (hU : IsCoprime U.det 4) {U₀}
    (k : ∀ i j, (4 : ℤ) ∣ (U - U₀) i j) {c : ℂ} (hc : c ≠ 0) (u) (β' : CharacteristicVector₂ (g + g)) :
    ∃ (β : CharacteristicVector₂ (g + g)) (ζ : ℂ), X0 Ω β' = ζ • tr (rr 4 (U₀ *ᵥ nz4 β)) (c • tr (rr 2 u) (thetaConstantWithChar Ω)) := by
  obtain ⟨V, hV, -⟩ := exists_inv_mod hU
  set w := V *ᵥ (nz4 β' - 2 • u) with hw
  let β : CharacteristicVector₂ (g + g) := fun i => ⟨(w i % 4).toNat, by omega⟩
  have h1 : ∀ i, (4 : ℤ) ∣ nz4 β i - w i := fun i => by
    simp only [nz4, β]
    omega
  have h2 : ∀ i, ∃ l : ℤ, (U₀ *ᵥ nz4 β) i + 2 * u i = nz4 β' i + 4 * l := fun i => by
    have a1 := dvd_mulVec_sub_mulVec_of_dvd_sub k (nz4 β) i
    have a2 : (4 : ℤ) ∣ (U *ᵥ nz4 β) i - (U *ᵥ w) i := by
      rw [← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ => (h1 j).mul_left _
    have a3 := dvd_mulVec_sub_mulVec_of_dvd_sub hV (nz4 β' - 2 • u) i
    rw [← mulVec_mulVec, ← hw, one_mulVec] at a3
    simp only [Pi.sub_apply, two_smul, Pi.add_apply] at a3
    exact ⟨((U₀ *ᵥ nz4 β) i + 2 * u i - nz4 β' i) / 4, by omega⟩
  choose l hl using h2
  have e : rr 4 (U₀ *ᵥ nz4 β) + rr 2 u = ch β' + zr l := by
    ext i
    have : ((U₀ *ᵥ nz4 β) i : ℝ) + 2 * u i = nz4 β' i + 4 * l i := by exact_mod_cast hl i
    simp only [characteristic_eq_rationalPoint_four, rr, zr, Pi.add_apply, Nat.cast_ofNat]
    linarith
  have t := tr_tr (ch β') (zr l) (thetaConstantWithChar Ω)
  rw [hF.per Ω h, translate_const_smul] at t
  have s0 : (-1 : ℂ) ^ (fs l ⬝ᵥ sn l) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨β, ((-1 : ℂ) ^ (fs l ⬝ᵥ sn l))⁻¹ * ee (RealAlternatingForm (zr l) (ch β') / 2) *
    (c * ee (RealAlternatingForm (rr 2 u) (rr 4 (U₀ *ᵥ nz4 β)) / 2))⁻¹, ?_⟩
  rw [translate_const_smul, tr_tr, e, smul_smul c, smul_smul,
    inv_mul_cancel_right₀ (mul_ne_zero hc (expTwoPiI_ne_zero _)), ← smul_smul, ← t, smul_smul,
    inv_mul_cancel₀ s0, one_smul]
  rfl

theorem finite_integerMatrix_abs_le (n : ℕ) (B : ℤ) : {A : Mat ℤ n | ∀ i j, |A i j| ≤ B}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin n => Set.Finite.pi' fun _ : Fin n =>
    Set.finite_Icc (-B) B).subset fun A h i j => abs_le.1 (h i j)

theorem exists_conjugation_fixed_congruenceClass {σ : ℂ ≃+* ℂ} (h : ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N F F' U χ) {μ : ℤ}
    (hμ : μ ≠ 0) : ∃ U₀ : Mat ℤ (g + g), ∀ N : ℕ, N ≠ 0 →
      ∃ U χ, Conj σ N F F' U χ ∧ ∀ i j, μ ∣ (U - U₀) i j := by
  obtain ⟨U₀, -, k⟩ := exists_forall_level (finite_integerMatrix_abs_le (g + g) |μ|)
    (P := fun N U₀ => ∃ U χ, Conj σ N F F' U χ ∧ ∀ i j, μ ∣ (U - U₀) i j)
    (fun M N c hN d ⟨U, χ, a, b⟩ => ⟨U, χ, a.of_dvd hN d, b⟩) fun N hN => by
      obtain ⟨U, χ, a⟩ := h N hN
      refine ⟨of fun i j => U i j % μ, fun i j => ?_, U, χ, a, fun i j => Int.dvd_self_sub_emod⟩
      rw [of_apply, abs_of_nonneg (Int.emod_nonneg _ hμ)]
      exact (Int.emod_lt_abs _ hμ).le
  exact ⟨U₀, k⟩

theorem eq_of_continuous_of_eq_on_rationalPoints {n : ℕ} {Y G : (Fin n → ℝ) → ℂ} (hY : Continuous Y) (hG : Continuous G)
    (h : ∀ (N : ℕ) l, N ≠ 0 → Y (rr N l) = G (rr N l)) : Y = G := by
  have d : DenseRange fun (q : Fin n → ℚ) i => (q i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine d.equalizer hY hG (funext fun q => ?_)
  have N0 : ∏ i, (q i).den ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (q i).den_nz
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have e : (fun i => (q i : ℝ)) = rr (∏ i, (q i).den) fun i => (q i).num * t i := by
    funext i
    have t0 : (t i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (ht i ▸ N0))
    rw [rr, ht i, Rat.cast_def]
    push_cast
    rw [mul_div_mul_right _ _ t0]
  simp only [Function.comp_apply, e]
  exact h _ _ N0

theorem intCast_mulVec_rationalPoint {n : ℕ} (A : Mat ℤ n) (N : ℕ) (l) : qr (zq A) *ᵥ rr N l = rr N (A *ᵥ l) := by
  ext i
  simp [qr, zq, rr, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end MumfordTateTateForms
