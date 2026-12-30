import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.TowerApproximation

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

section kd

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ)

include h in
theorem kummerMap_mul_eq_add : ∀ i (σ τ : isometricAutFixing S.FF), κ i (σ * τ) = κ i σ + κ i τ := by
  have hr0 : ∀ i n, r i n ≠ 0 := by
    intro i n h0
    have := norm_gaussVariableRoot_eq_one S (fun i => (h.2 i).1) i n
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact fun i σ τ => kummer_add S h.1 (hr0 i) (h.2 i).2 σ τ

include h in
theorem kummerCharacter_apply_one : ∀ i, κ i 1 = 0 := fun i => by
  have := kummerMap_mul_eq_add S h i 1 1
  simp only [mul_one] at this
  linear_combination -this

include h in
theorem kummerCharacter_apply_inv : ∀ i (σ : isometricAutFixing S.FF), κ i σ⁻¹ = -κ i σ := fun i σ => by
  have := kummerMap_mul_eq_add S h i σ σ⁻¹
  rw [mul_inv_cancel, kummerCharacter_apply_one S h] at this
  linear_combination -this

include h in
theorem kummerCharacter_apply_pow : ∀ i (σ : isometricAutFixing S.FF) (n : ℕ), κ i (σ ^ n) = (n : ℤ_[p]) * κ i σ := by
  intro i σ n
  induction n with
  | zero => rw [pow_zero, kummerCharacter_apply_one S h]; simp
  | succ n ih => rw [pow_succ, kummerMap_mul_eq_add S h, ih]; push_cast; ring

include h in
theorem kummerCongruenceSubgroup_mul_mem (m0 : ℕ) {σ τ : isometricAutFixing S.FF} (hσ : σ ∈ kummerCongruenceSubgroup S κ m0)
    (hτ : τ ∈ kummerCongruenceSubgroup S κ m0) : σ * τ ∈ kummerCongruenceSubgroup S κ m0 := by
  intro i
  rw [kummerMap_mul_eq_add S h, map_add, hσ i, hτ i, add_zero]

include h in
theorem kummerCongruenceSubgroup_inv_mem (m0 : ℕ) {σ : isometricAutFixing S.FF} (hσ : σ ∈ kummerCongruenceSubgroup S κ m0) :
    σ⁻¹ ∈ kummerCongruenceSubgroup S κ m0 := by
  intro i
  rw [kummerCharacter_apply_inv S h, map_neg, hσ i, neg_zero]

theorem mem_kummerCongruenceSubgroup_of_mem_kummerKernel (m0 : ℕ) {σ : isometricAutFixing S.FF} (hσ : σ ∈ kummerKernel S κ) :
    σ ∈ kummerCongruenceSubgroup S κ m0 := by
  intro i
  rw [show κ i σ = 0 from hσ i, map_zero]

theorem mem_kummerCongruenceSubgroup_of_eq_pow_mul (m0 : ℕ) {σ : isometricAutFixing S.FF} (w : Fin S.g → ℤ_[p])
    (hσ : ∀ i, κ i σ = (p : ℤ_[p]) ^ m0 * w i) : σ ∈ kummerCongruenceSubgroup S κ m0 := by
  intro i
  rw [hσ i, map_mul, map_pow, map_natCast]
  have : ((p ^ m0 : ℕ) : ZMod (p ^ m0)) = 0 := ZMod.natCast_self _
  push_cast at this
  rw [this, zero_mul]

include h in
theorem exists_kummer_eq_pow_log_mul (w : Fin S.g → ℤ_[p]) : ∃ τ : isometricAutFixing S.FF,
    ∀ i, κ i τ = (p : ℤ_[p]) ^ Nat.log p S.F.natDegree * w i := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨hI0, hIN⟩ := kummerImageIndexBoundAt_thm S ε r κ h
  set M := (kummerImageSubgroup κ).index with hM
  obtain ⟨e, m', hm', hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hI0 p hp.ne_one
  have hpe : p ^ e ≤ S.F.natDegree := by
    calc p ^ e ≤ p ^ e * m' := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by
            rintro rfl; simp at hMe; exact hI0 hMe))
      _ = M := hMe.symm
      _ ≤ _ := hIN
  have he : e ≤ Nat.log p S.F.natDegree := Nat.le_log_of_pow_le hp.one_lt hpe
  have hu : IsUnit (m' : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra hlt
    push Not at hlt
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (m' : ℤ)).1 (by exact_mod_cast hlt)
    exact hm' (by exact_mod_cast this)
  obtain ⟨u, hu'⟩ := hu
  set v : Fin S.g → ℤ_[p] := fun i =>
    (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w i with hv
  have hmem := AddSubgroup.nsmul_index_mem (kummerImageSubgroup κ) v
  obtain ⟨τ, hτ⟩ := kummerImageSubgroup_sub S h _ hmem
  refine ⟨τ, fun i => ?_⟩
  rw [hτ i, Pi.smul_apply, ← hM, hMe, nsmul_eq_mul, hv]
  push_cast
  rw [← hu']
  have e1 : (p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e) =
      (p : ℤ_[p]) ^ Nat.log p S.F.natDegree := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  have e2 : (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := u.mul_inv
  calc (p : ℤ_[p]) ^ e * (u : ℤ_[p]) * ((p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e) *
        ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w i)
      = ((p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e)) *
        ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * w i := by ring
    _ = _ := by rw [e1, e2, mul_one]

include h in
theorem bounded_additive_eq_zero_on_kummerCongruence (s : Fin S.g → isometricAutFixing S.FF) (hs : isKummerDualGenerators S κ (Nat.log p S.F.natDegree) s)
    (ψ : isometricAutFixing S.FF → CC) (B : ℝ)
    (hadd : ∀ σ ∈ kummerCongruenceSubgroup S κ (Nat.log p S.F.natDegree), ∀ τ ∈ kummerCongruenceSubgroup S κ (Nat.log p S.F.natDegree),
      ψ (σ * τ) = ψ σ + ψ τ)
    (hs0 : ∀ j, ψ (s j) = 0) (hoo : ∀ σ ∈ kummerKernel S κ, ψ σ = 0)
    (hB : ∀ σ ∈ kummerCongruenceSubgroup S κ (Nat.log p S.F.natDegree), ‖ψ σ‖ ≤ B) :
    ∀ σ ∈ kummerCongruenceSubgroup S κ (Nat.log p S.F.natDegree), ψ σ = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  set m0 := Nat.log p S.F.natDegree with hm0
  set Gp := kummerCongruenceSubgroup S κ m0
  let A : (Fin S.g → ℤ_[p]) → Prop := fun v => ∃ ρ ∈ Gp, ψ ρ = 0 ∧ ∀ i, κ i ρ = v i
  have hψ1 : ψ 1 = 0 := by
    have := hadd 1 (mem_kummerCongruenceSubgroup_of_mem_kummerKernel S m0 (fun i => kummerCharacter_apply_one S h i)) 1
      (mem_kummerCongruenceSubgroup_of_mem_kummerKernel S m0 (fun i => kummerCharacter_apply_one S h i))
    rw [mul_one] at this
    linear_combination -this
  have hA0 : A 0 := ⟨1, mem_kummerCongruenceSubgroup_of_mem_kummerKernel S m0 (fun i => kummerCharacter_apply_one S h i), hψ1,
    fun i => kummerCharacter_apply_one S h i⟩
  have hAadd : ∀ v w, A v → A w → A (v + w) := by
    rintro v w ⟨ρ1, h1, h1', h1''⟩ ⟨ρ2, h2, h2', h2''⟩
    exact ⟨ρ1 * ρ2, kummerCongruenceSubgroup_mul_mem S h m0 h1 h2, by rw [hadd _ h1 _ h2, h1', h2', add_zero],
      fun i => by rw [kummerMap_mul_eq_add S h, h1'', h2'']; rfl⟩
  have hAn : ∀ v (n : ℕ), A v → A (n • v) := by
    intro v n hv
    induction n with
    | zero => rw [zero_smul]; exact hA0
    | succ n ih => rw [succ_nsmul]; exact hAadd _ _ ih hv
  have hAs : ∀ j, A (fun i => if i = j then (p : ℤ_[p]) ^ m0 else 0) := fun j =>
    ⟨s j, mem_kummerCongruenceSubgroup_of_eq_pow_mul S m0 (fun i => if i = j then 1 else 0) (fun i => by
      rw [hs i j]; split_ifs <;> simp), hs0 j, fun i => hs i j⟩
  have hAnat : ∀ n : Fin S.g → ℕ, A (fun i => (p : ℤ_[p]) ^ m0 * (n i : ℤ_[p])) := by
    intro n
    have e : (fun i => (p : ℤ_[p]) ^ m0 * (n i : ℤ_[p])) =
        ∑ j, n j • (fun i => if i = j then (p : ℤ_[p]) ^ m0 else 0) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [e]
    exact Finset.sum_induction _ A hAadd hA0 (fun j _ => hAn _ _ (hAs j))
  have hpow : ∀ τ ∈ Gp, ∀ n : ℕ, τ ^ n ∈ Gp ∧ ψ (τ ^ n) = (n : CC) * ψ τ := by
    intro τ hτ n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact mem_kummerCongruenceSubgroup_of_mem_kummerKernel S m0 (fun i => kummerCharacter_apply_one S h i),
        by rw [pow_zero, hψ1]; simp⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact kummerCongruenceSubgroup_mul_mem S h m0 ih.1 hτ, ?_⟩
      rw [pow_succ, hadd _ ih.1 _ hτ, ih.2]
      push_cast
      ring
  intro σ hσ
  have hdiv : ∀ i, ∃ u : ℤ_[p], κ i σ = (p : ℤ_[p]) ^ m0 * u := by
    intro i
    have : κ i σ ∈ RingHom.ker (PadicInt.toZModPow (p := p) m0) := hσ i
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu⟩
  choose u hu using hdiv
  have hbound : ∀ k : ℕ, ‖ψ σ‖ ≤ ((p : ℝ)⁻¹) ^ k * B := by
    intro k
    have hdk : ∀ i, ∃ w : ℤ_[p], u i - (PadicInt.appr (u i) k : ℤ_[p]) = (p : ℤ_[p]) ^ k * w := by
      intro i
      have := PadicInt.appr_spec k (u i)
      rw [Ideal.mem_span_singleton] at this
      obtain ⟨w, hw⟩ := this
      exact ⟨w, hw⟩
    choose w hw using hdk
    obtain ⟨τ, hτ⟩ := exists_kummer_eq_pow_log_mul S h w
    have hτG : τ ∈ Gp := mem_kummerCongruenceSubgroup_of_eq_pow_mul S m0 w hτ
    obtain ⟨ρ, hρG, hρ0, hρκ⟩ := hAnat (fun i => PadicInt.appr (u i) k)
    obtain ⟨hτk, hτk'⟩ := hpow τ hτG (p ^ k)
    set η := (ρ * τ ^ (p ^ k))⁻¹ * σ with hη
    have hηoo : η ∈ kummerKernel S κ := by
      intro i
      rw [hη, kummerMap_mul_eq_add S h, kummerCharacter_apply_inv S h, kummerMap_mul_eq_add S h, kummerCharacter_apply_pow S h, hρκ, hτ, hu i]
      have := hw i
      push_cast
      linear_combination (p : ℤ_[p]) ^ m0 * this
    have hσe : σ = ρ * τ ^ (p ^ k) * η := by rw [hη, mul_inv_cancel_left]
    have hρτ : ρ * τ ^ (p ^ k) ∈ Gp := kummerCongruenceSubgroup_mul_mem S h m0 hρG hτk
    have : ψ σ = ((p : CC) ^ k) * ψ τ := by
      rw [hσe, hadd _ hρτ _ (mem_kummerCongruenceSubgroup_of_mem_kummerKernel S m0 hηoo), hoo η hηoo, hadd _ hρG _ hτk, hρ0, hτk']
      push_cast
      ring
    rw [this, norm_mul, norm_pow, S.norm_p]
    exact mul_le_mul_of_nonneg_left (hB τ hτG) (by positivity)
  by_contra hne
  have hpos : 0 < ‖ψ σ‖ := norm_pos_iff.2 hne
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB σ hσ)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ‖ψ σ‖ / (B + 1)) hp1
  have h1 := hbound k
  have h2 : ((p : ℝ)⁻¹) ^ k * B < ‖ψ σ‖ := by
    have hB1 : 0 < B + 1 := by linarith
    rw [lt_div_iff₀ hB1] at hk
    nlinarith [pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)) k]
  linarith

end kd

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
