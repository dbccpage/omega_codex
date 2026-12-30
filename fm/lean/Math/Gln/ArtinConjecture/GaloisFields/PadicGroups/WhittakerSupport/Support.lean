import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.ShiftMatrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

def eps (x : LF) (m : ℕ) : ℝ := (x.q : ℝ) ^ (-(m : ℤ))

theorem detGmE {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) : (GmE θ ρ).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (shiftMatrix_mul_shiftMatrixInverse hn θ hθ ρ)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

def supportParameterElement {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) : x.G n :=
  GeneralLinearGroup.mkOfDetNeZero (GmE θ ρ) (detGmE hn hθ ρ)

theorem val_gG_eq_GmE {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) : (supportParameterElement hn hθ ρ).val = GmE θ ρ := rfl

theorem val_inv_gG_eq_GiE {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) :
    ((supportParameterElement hn hθ ρ)⁻¹).val = ShiftMatrixInverse θ ρ := by
  have h := shiftMatrix_mul_shiftMatrixInverse hn θ hθ ρ
  calc ((supportParameterElement hn hθ ρ)⁻¹).val = ((supportParameterElement hn hθ ρ)⁻¹).val * ((supportParameterElement hn hθ ρ).val * ShiftMatrixInverse θ ρ) := by rw [val_gG_eq_GmE, h, Matrix.mul_one]
    _ = ShiftMatrixInverse θ ρ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem ev_Gm {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) (W : x.G n → ℂ) :
    ev W (CompanionTorusMatrix θ ρ) = W (supportParameterElement hn hθ ρ) := by
  rw [Gm_eq hn]; unfold ev; rw [dif_pos (detGmE hn hθ ρ)]; rfl

theorem norm_shiftMatrixInverse_col_le {n : ℕ} {θ : x.K} (ρ : Fin (n - 1) → x.K) (i : Fin n) (hi : i.val + 1 < n) (S : ℝ) (hS : 1 ≤ S)
    (hρ : ‖ρ ⟨i.val, by omega⟩‖ ≤ S) (a : Fin n) : ‖ShiftMatrixInverse θ ρ a i‖ ≤ S := by
  simp only [ShiftMatrixInverse, of_apply, dif_pos hi]
  split_ifs
  · simpa using hS
  · simpa using hρ
  · simp; linarith

theorem norm_last_row_entry_le {n : ℕ} (ρ : Fin (n - 1) → x.K) (S : ℝ) (hS : 1 ≤ S) (hρ : ∀ j, ‖ρ j‖ ≤ S) (c : Fin n) : ‖rh ρ c‖ ≤ S := by
  unfold rh; split_ifs
  · simpa using hS
  · exact hρ _

theorem kill_bound {n m : ℕ} (hn : 2 ≤ n) (D : Ms x) (W : x.G n → ℂ) (heq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K)
    (i : Fin n) (hi : i.val + 1 < n) (Q : Fin n → x.K) (hQ : ∀ b : Fin n, b.val ≤ i.val → Q b = 0)
    (j : Fin n) (hj : j.val = i.val + 1) (hQj : Q j = 1) (z : x.K) (hz : D.ψ z ≠ 1) (S X : ℝ) (hS : 1 ≤ S)
    (hρi : ‖ρ ⟨i.val, by omega⟩‖ ≤ S) (hX : 0 < X) (hQg : ∀ c, ‖(Q ᵥ* GmE θ ρ) c‖ ≤ S / X)
    (norms_le_uniformBound : ‖z‖ / eps x m * S ^ 2 ≤ X) : W (supportParameterElement hn hθ ρ) = 0 := by
  have he : 0 < eps x m := ArtinGaloisProofs.z6int2.eps_pos x m
  have he' : eps x m ≠ 0 := he.ne'
  refine kill D W heq hinv (supportParameterElement hn hθ ρ) (scaledRowCoordinates i z Q) ?_ ?_
  · intro a c
    rw [val_inv_gG_eq_GiE, val_gG_eq_GmE, conj_entry _ _ (_root_.mul_eq_one_comm.1 (shiftMatrix_mul_shiftMatrixInverse hn θ hθ ρ)) i z Q hQ a c,
      norm_mul, norm_mul]
    have h1 := norm_shiftMatrixInverse_col_le (θ := θ) ρ i hi S hS hρi a
    have h2 := hQg c
    calc ‖z‖ * ‖ShiftMatrixInverse θ ρ a i‖ * ‖(Q ᵥ* GmE θ ρ) c‖ ≤ ‖z‖ * S * (S / X) := by gcongr
      _ = ‖z‖ / eps x m * S ^ 2 * eps x m / X := by field_simp
      _ ≤ X * eps x m / X := by gcongr
      _ = (x.q : ℝ) ^ (-(m : ℤ)) := by field_simp; rfl
  · rw [unipotentCharacter_single_row D i j hj, hQj, mul_one]
    intro h
    exact hz (Circle.coe_inj.1 (by simpa using h))

theorem rho_step {n m : ℕ} (hn : 2 ≤ n) (D : Ms x) (W : x.G n → ℂ) (heq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K)
    (hW : W (supportParameterElement hn hθ ρ) ≠ 0) (z : x.K) (hz : D.ψ z ≠ 1) (k : ℕ) (hk : k + 2 < n) (S : ℝ) (hS : 1 ≤ S)
    (hb : ∀ j : Fin (n - 1), j.val ≤ k → ‖ρ j‖ ≤ S) : ‖ρ ⟨k + 1, by omega⟩‖ ≤ ‖z‖ / eps x m * S ^ 2 := by
  have he : 0 < eps x m := ArtinGaloisProofs.z6int2.eps_pos x m
  by_contra hlt0
  have hlt := lt_of_not_ge hlt0
  set r := ρ ⟨k + 1, by omega⟩ with hr
  have hr0 : 0 < ‖r‖ := lt_of_le_of_lt (by positivity) hlt
  have hr0' : r ≠ 0 := norm_pos_iff.1 hr0
  let Q : Fin n → x.K := fun b => if b.val = k + 1 then 1 else
    if h : k + 1 < b.val ∧ b.val + 1 < n then ρ ⟨b.val, by omega⟩ / r else if b.val + 1 = n then -θ / r else 0
  refine hW (kill_bound hn D W heq hinv hθ ρ ⟨k, by omega⟩ (by simp; omega) Q ?_ ⟨k + 1, by omega⟩ rfl ?_ z hz S ‖r‖ hS
    (hb _ le_rfl) hr0 ?_ hlt.le)
  · intro b hbk
    have h1 : ¬ b.val = k + 1 := by simp at hbk; omega
    have h2 : ¬ (k + 1 < b.val ∧ b.val + 1 < n) := by simp at hbk; omega
    have h3 : ¬ b.val + 1 = n := by simp at hbk; omega
    simp [Q, h1, h2, h3]
  · simp [Q]
  · intro c
    have hQl : Q ⟨n - 1, by omega⟩ = -θ / r := by
      have h1 : ¬ n - 1 = k + 1 := by omega
      have h2 : ¬ (k + 1 < n - 1 ∧ n - 1 + 1 < n) := by omega
      have h3 : n - 1 + 1 = n := by omega
      simp [Q, h1, h2, h3]
    rw [vecMul_shiftMatrix hn, hQl]
    by_cases hc : c.val = 0
    · simp only [hc, dif_pos, rh]
      rw [show (-θ / r) * (θ⁻¹ * 1) = -(1 / r) by field_simp]
      rw [zero_add, norm_neg, norm_div, norm_one]
      gcongr
    · have hc1 : c.val - 1 + 1 < n := by have := c.isLt; omega
      simp only [hc, dif_neg, not_false_eq_true, rh]
      by_cases e1 : c.val - 1 = k + 1
      · have hQc : Q ⟨c.val - 1, by omega⟩ = 1 := by simp [Q, e1]
        have hρc : ρ ⟨c.val - 1, by omega⟩ = r := by rw [hr]; congr 1; exact Fin.ext e1
        rw [hQc, hρc, show (1 : x.K) + -θ / r * (θ⁻¹ * r) = 0 by field_simp; ring, norm_zero]
        positivity
      · by_cases e2 : k + 1 < c.val - 1
        · have hQc : Q ⟨c.val - 1, by omega⟩ = ρ ⟨c.val - 1, by omega⟩ / r := by
            have : k + 1 < c.val - 1 ∧ c.val - 1 + 1 < n := ⟨e2, hc1⟩
            simp [Q, e1, this]
          rw [hQc, show ρ ⟨c.val - 1, by omega⟩ / r + -θ / r * (θ⁻¹ * ρ ⟨c.val - 1, by omega⟩) = 0 by
            field_simp; ring, norm_zero]
          positivity
        · have hQc : Q ⟨c.val - 1, by omega⟩ = 0 := by
            have h2 : ¬ (k + 1 < c.val - 1 ∧ c.val - 1 + 1 < n) := fun h => e2 h.1
            have h3 : ¬ c.val - 1 + 1 = n := by omega
            simp [Q, e1, h2, h3]
          rw [hQc, show (0 : x.K) + -θ / r * (θ⁻¹ * ρ ⟨c.val - 1, by omega⟩) = -(ρ ⟨c.val - 1, by omega⟩ / r) by
            field_simp; ring, norm_neg, norm_div]
          gcongr
          exact hb _ (by simp; omega)

theorem theta_step {n m : ℕ} (hn : 2 ≤ n) (D : Ms x) (W : x.G n → ℂ) (heq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K)
    (hW : W (supportParameterElement hn hθ ρ) ≠ 0) (z : x.K) (hz : D.ψ z ≠ 1) (S : ℝ) (hS : 1 ≤ S)
    (hb : ∀ j : Fin (n - 1), ‖ρ j‖ ≤ S) : ‖θ‖ ≤ ‖z‖ / eps x m * S ^ 2 := by
  by_contra hlt0
  have hlt := lt_of_not_ge hlt0
  have ht0 : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  let Q : Fin n → x.K := fun b => if b.val = n - 1 then 1 else 0
  refine hW (kill_bound hn D W heq hinv hθ ρ ⟨n - 2, by omega⟩ (by simp; omega) Q ?_ ⟨n - 1, by omega⟩
    (by simp; omega) ?_ z hz S ‖θ‖ hS (hb _) ht0 ?_ hlt.le)
  · intro b hbk
    have h1 : ¬ b.val = n - 1 := by simp at hbk; omega
    simp [Q, h1]
  · simp [Q]
  · intro c
    have hQl : Q ⟨n - 1, by omega⟩ = 1 := by simp [Q]
    rw [vecMul_shiftMatrix hn, hQl, one_mul]
    have h0 : (if h : c.val = 0 then (0 : x.K) else Q ⟨c.val - 1, by omega⟩) = 0 := by
      split_ifs with hc
      · rfl
      · have : ¬ c.val - 1 = n - 1 := by have := c.isLt; omega
        simp [Q, this]
    rw [h0, zero_add, norm_mul, norm_inv, inv_mul_eq_div]
    gcongr
    exact norm_last_row_entry_le ρ S hS hb c

theorem whittakerSupport_holds : ArtinGalois.ShellSumWhittakerSupport.WhittakerSupportAndGrowth := by
  unfold ArtinGalois.ShellSumWhittakerSupport.WhittakerSupportAndGrowth
  intro x n D W m hn hm hMod heq hinv B
  obtain ⟨z, hz⟩ := AddChar.ne_one_iff.1 D.ne
  have he : 0 < eps x m := ArtinGaloisProofs.z6int2.eps_pos x m
  have hκ : 0 ≤ ‖z‖ / eps x m := div_nonneg (norm_nonneg _) he.le
  let Rk : ℕ → ℝ := fun k => Nat.rec (max B 1) (fun _ r => max r (‖z‖ / eps x m * r ^ 2)) k
  have hsucc : ∀ k, Rk (k + 1) = max (Rk k) (‖z‖ / eps x m * Rk k ^ 2) := fun k => rfl
  have hR1 : ∀ k, 1 ≤ Rk k := by
    intro k
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih => rw [hsucc]; exact ih.trans (le_max_left _ _)
  have hmono : Monotone Rk := monotone_nat_of_le_succ fun k => by rw [hsucc]; exact le_max_left _ _
  obtain ⟨C₀, M, hC⟩ := hMod
  refine ⟨‖z‖ / eps x m * Rk n ^ 2, Rk n, max C₀ 0 * (Rk n * max 1 (‖z‖ / eps x m * Rk n ^ 2) *
    max 1 (‖z‖ / eps x m * Rk n ^ 2)) ^ M, M, ?_⟩
  intro θ ρ hθ hB hev
  have hW : W (supportParameterElement hn hθ ρ) ≠ 0 := by rwa [ev_Gm hn hθ] at hev
  have bnd : ∀ k, ∀ j : Fin (n - 1), j.val ≤ k → ‖ρ j‖ ≤ Rk k := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j.val = 0 := by omega
      have e : r0 ρ = ρ j := by
        unfold r0
        rw [Finset.sum_eq_single j]
        · simp [hj0]
        · intro b _ hb
          have : b.val ≠ 0 := fun h => hb (Fin.ext (by omega))
          simp [this]
        · simp
      rw [← e]; exact hB.trans (le_max_left _ _)
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j.val (k + 1) with h | h
      · rw [hsucc]; exact (ih j (by omega)).trans (le_max_left _ _)
      · have hjk : j.val = k + 1 := by omega
        have hk : k + 2 < n := by have := j.isLt; omega
        have := rho_step hn D W heq hinv hθ ρ hW z hz k hk (Rk k) (hR1 k) ih
        have e : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
        rw [e, hsucc]; exact this.trans (le_max_right _ _)
  have hall : ∀ j, ‖ρ j‖ ≤ Rk n := fun j => (bnd j.val j le_rfl).trans (hmono (by have := j.isLt; omega))
  have hT := theta_step hn D W heq hinv hθ ρ hW z hz (Rk n) (hR1 n) hall
  refine ⟨hT, hall, ?_⟩
  set R := Rk n with hRdef
  set T1 := max 1 (‖z‖ / eps x m * R ^ 2) with hyp297
  have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hT1 : 1 ≤ T1 := le_max_left _ _
  have htT : ‖θ‖ ≤ T1 := hT.trans (le_max_right _ _)
  have hR : 1 ≤ R := hR1 n
  have hA : R ≤ R * T1 * T1 := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hT1 hT1)
  have g1 : R ≤ R * T1 * T1 / ‖θ‖ := by
    rw [le_div_iff₀ ht]
    calc R * ‖θ‖ ≤ R * T1 := by gcongr
      _ ≤ R * T1 * T1 := le_mul_of_one_le_right (by positivity) hT1
  have g2 : R / ‖θ‖ ≤ R * T1 * T1 / ‖θ‖ := div_le_div_of_nonneg_right hA ht.le
  have g3 : ‖θ‖ ≤ R * T1 * T1 / ‖θ‖ := by
    rw [le_div_iff₀ ht]
    calc ‖θ‖ * ‖θ‖ ≤ T1 * T1 := mul_le_mul htT htT ht.le (by linarith)
      _ ≤ R * T1 * T1 := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hR
  have hg : ∀ a b, ‖(supportParameterElement hn hθ ρ).val a b‖ ≤ R * T1 * T1 / ‖θ‖ := by
    intro a b
    rw [val_gG_eq_GmE]; simp only [GmE, of_apply]
    split_ifs
    · simp; linarith
    · simp; linarith
    · rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right (norm_last_row_entry_le ρ R hR hall b) ht.le).trans g2
  have hgi : ∀ a b, ‖((supportParameterElement hn hθ ρ)⁻¹).val a b‖ ≤ R * T1 * T1 / ‖θ‖ := by
    intro a b
    rw [val_inv_gG_eq_GiE]; simp only [ShiftMatrixInverse, of_apply]
    split_ifs
    · simp; linarith
    · rw [norm_neg]; exact (hall _).trans g1
    · simp; linarith
    · exact g3
    · simp; linarith
  have hW' := hC (supportParameterElement hn hθ ρ) _ hg hgi
  rw [ev_Gm hn hθ]
  calc ‖W (supportParameterElement hn hθ ρ)‖ ≤ C₀ * (R * T1 * T1 / ‖θ‖) ^ M := hW'
    _ ≤ max C₀ 0 * (R * T1 * T1 / ‖θ‖) ^ M := by gcongr; exact le_max_left _ _
    _ = max C₀ 0 * (R * T1 * T1) ^ M * ‖θ‖ ^ (-(M : ℤ)) := by
      rw [div_pow, _root_.zpow_neg, zpow_natCast]; ring

end ArtinGaloisProofs.WhittakerSupport
