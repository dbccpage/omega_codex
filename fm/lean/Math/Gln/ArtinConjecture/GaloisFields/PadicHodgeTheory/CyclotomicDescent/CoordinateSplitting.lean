import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.RatioPowers
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt ArtinGaloisProofs.CyclotomicTiltValuation
namespace ArtinGaloisProofs.split178b2
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem rX_lt_and_dvd_add (n : ℤ) : rX p n < p ∧ ∃ q : ℤ, n + (rX p n : ℤ) = (p : ℤ) * q := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have h1 := Int.emod_nonneg (-n) hp0.ne'
  have h2 := Int.emod_lt_of_pos (-n) hp0
  have e : (rX p n : ℤ) = (-n) % (p : ℤ) := by unfold rX; exact Int.toNat_of_nonneg h1
  refine ⟨by omega, -((-n) / (p : ℤ)), ?_⟩
  have h3 := Int.mul_ediv_add_emod (-n) (p : ℤ)
  rw [mul_neg]; omega

theorem exists_add_rX_eq_rX_sub_add_mul (n : ℤ) (k : ℕ) : ∃ s : ℕ, k + rX p n = rX p (n - k) + p * s := by
  obtain ⟨h1, q, hq⟩ := rX_lt_and_dvd_add (p := p) n
  obtain ⟨h1', q', hq'⟩ := rX_lt_and_dvd_add (p := p) (n - k)
  have e : ((k + rX p n : ℕ) : ℤ) = (rX p (n - k) : ℤ) + (p : ℤ) * (q - q') := by
    rw [mul_sub]; push_cast; omega
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hs : 0 ≤ q - q' := by
    by_contra h
    have h4 : (p : ℤ) * (q - q') ≤ (p : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) hp0.le
    omega
  refine ⟨(q - q').toNat, ?_⟩
  have := Int.toNat_of_nonneg hs
  zify
  rw [this]; push_cast at e; exact e

theorem varpi_pow_dvd_pi_pow (z : Fl p) {a b : ℕ} (h : (p - 1) * a ≤ p * b) : varpi z ^ a ∣ piT z ^ b := by
  rw [varpi, ← pow_mul, ← iterateFrobeniusEquiv_symm_sub_one_pow, ← pow_mul]
  exact pow_dvd_pow _ h

theorem pi_pow_dvd_varpi_pow (z : Fl p) {a b : ℕ} (h : p * b ≤ (p - 1) * a) : piT z ^ b ∣ varpi z ^ a := by
  rw [varpi, ← pow_mul, ← iterateFrobeniusEquiv_symm_sub_one_pow, ← pow_mul]
  exact pow_dvd_pow _ h

theorem isHat_add {z : Fl p} {F G : ℤ → Fl p} (hF : IsHat z F) (hG : IsHat z G) :
    IsHat z (F + G) ∧ IsHat z (F - G) := by
  refine ⟨fun k => ((hF k).union (hG k)).subset fun n hn => ?_, fun k => ((hF k).union (hG k)).subset fun n hn => ?_⟩
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (dvd_add h.1 h.2)
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (dvd_sub h.1 h.2)

theorem eSer_add {z : Fl p} {F G : ℤ → Fl p} (hF : IsFixedFieldSeries z F) (hG : IsFixedFieldSeries z G) :
    IsFixedFieldSeries z (F + G) ∧ IsFixedFieldSeries z (F - G) :=
  ⟨⟨(isHat_add hF.1 hG.1).1, fun n => add_mem (hF.2 n) (hG.2 n)⟩,
    ⟨(isHat_add hF.1 hG.1).2, fun n => sub_mem (hF.2 n) (hG.2 n)⟩⟩

theorem eSer_completedCircleAction₂ {z : Fl p} (hz : IsZeta z) (g : Γ p) {F : ℤ → Fl p} (hF : IsFixedFieldSeries z F) :
    IsFixedFieldSeries z (completedCircleAction z g F) := by
  refine ⟨fun k => (hF.1 k).subset fun n hn h => hn ?_, fun n => mul_mem (galoisAction_mem_OE g (hF.2 n)) (ratio_zpow_mem_OE₂ hz g n)⟩
  exact (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF h).mul_right _

theorem eSer_completedCircleMulXPow₂ {z : Fl p} (hz : IsZeta z) (k : ℕ) {F : ℤ → Fl p} (hF : IsFixedFieldSeries z F) :
    IsFixedFieldSeries z (completedCircleMulXPow z k F) := by
  refine ⟨fun j => ((hF.1 j).image fun n => n + (k : ℤ)).subset fun n hn => ?_,
    fun n => mul_mem (pow_mem (varpi_mem_OE₂ hz) k) (hF.2 _)⟩
  exact ⟨n - k, fun h => hn (h.mul_left _), by ring⟩

theorem eSer_smul {z : Fl p} (j : ℕ) {F : ℤ → Fl p} (hF : IsFixedFieldSeries z F) : IsFixedFieldSeries z ((j : Fl p) • F) :=
  ⟨fun k => (hF.1 k).subset fun n hn h => hn (by simpa using h.mul_left (j : Fl p)),
    fun n => by simpa using mul_mem (natCast_mem _ j) (hF.2 n)⟩

theorem completedCircleAction_coeff {z : Fl p} (g : Γ p) (F : ℤ → Fl p) (n : ℤ) : ∃ q : ℤ,
    completedCircleAction z g F n * varpi z ^ rX p n =
      σF g (F n * varpi z ^ rX p n) * (((ratio z g ^ p) ^ q : (Fl p)ˣ) : Fl p) := by
  obtain ⟨-, q, hq⟩ := rX_lt_and_dvd_add (p := p) n
  refine ⟨q, ?_⟩
  have e : (((ratio z g ^ p) ^ q : (Fl p)ˣ) : Fl p) =
      (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) * (ratio z g : Fl p) ^ rX p n := by
    rw [← zpow_natCast (ratio z g) p, ← zpow_mul, ← hq, zpow_add, Units.val_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [e, map_mul, map_pow]
  conv_lhs => rw [completedCircleAction, ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec z g, mul_pow]
  ring

theorem completedCircleMulXPow_coeff (z : Fl p) (k : ℕ) (F : ℤ → Fl p) (n : ℤ) : ∃ s : ℕ,
    completedCircleMulXPow z k F n * varpi z ^ rX p n =
      F (n - k) * varpi z ^ rX p (n - k) * piT z ^ ((p - 1) * s) := by
  obtain ⟨s, hs⟩ := exists_add_rX_eq_rX_sub_add_mul (p := p) n k
  refine ⟨s, ?_⟩
  rw [← varpi_pow_mul, mul_assoc, ← pow_add, ← hs, pow_add]
  unfold completedCircleMulXPow; ring

theorem vSer_completedCircleAction {z : Fl p} (hz : IsZeta z) (g : Γ p) {F : ℤ → Fl p} (hF : IsScaledCoefficientSeries z F) :
    IsScaledCoefficientSeries z (completedCircleAction z g F) := by
  refine ⟨eSer_completedCircleAction₂ hz g hF.1, fun n => ?_⟩
  obtain ⟨q, e⟩ := completedCircleAction_coeff (z := z) g F n
  unfold ScaledCoefficientMem; rw [e]
  exact inV_mul hz (ArtinGaloisProofs.stab178.inV_galoisAction hz g (hF.2 n)) (inV_ratio_pow_prime_zpow hz g q)

theorem vSer'_completedCircleAction {z : Fl p} (hz : IsZeta z) (hst : @Stab178 p _) (g : Γ p) {F : ℤ → Fl p} (hF : IsFractionalCoefficientSeries z F) :
    IsFractionalCoefficientSeries z (completedCircleAction z g F) := by
  refine ⟨eSer_completedCircleAction₂ hz g hF.1, fun n => ?_⟩
  obtain ⟨q, e⟩ := completedCircleAction_coeff (z := z) g F n
  unfold XV'; rw [e]
  exact inV'_mul_inV hz ((hst z hz g _).2 (hF.2 n)) (inV_ratio_pow_prime_zpow hz g q)

theorem vSer_completedCircleMulXPow {z : Fl p} (hz : IsZeta z) (k : ℕ) {F : ℤ → Fl p} (hF : IsScaledCoefficientSeries z F) :
    IsScaledCoefficientSeries z (completedCircleMulXPow z k F) := by
  refine ⟨eSer_completedCircleMulXPow₂ hz k hF.1, fun n => ?_⟩
  obtain ⟨s, e⟩ := completedCircleMulXPow_coeff z k F n
  unfold ScaledCoefficientMem; rw [e]
  exact inV_mul hz (hF.2 _) (inV_pow hz (inV_pi z) _)

theorem vSer'_completedCircleMulXPow {z : Fl p} (hz : IsZeta z) (k : ℕ) {F : ℤ → Fl p} (hF : IsFractionalCoefficientSeries z F) :
    IsFractionalCoefficientSeries z (completedCircleMulXPow z k F) := by
  refine ⟨eSer_completedCircleMulXPow₂ hz k hF.1, fun n => ?_⟩
  obtain ⟨s, e⟩ := completedCircleMulXPow_coeff z k F n
  unfold XV'; rw [e]
  exact inV'_mul_inV hz (hF.2 _) (inV_pow hz (inV_pi z) _)

theorem vSer_div {z : Fl p} (hz : IsZeta z) (k : ℕ) {F : ℤ → Fl p} (hF : IsScaledCoefficientSeries z F) (hd : VarpiPowDvdCoeff z k F) :
    ∃ G, IsScaledCoefficientSeries z G ∧ completedCircleMulXPow z k G = F := by
  choose c hc using hd
  have e : completedCircleMulXPow z k (fun m => c (m + k)) = F := by
    funext n; unfold completedCircleMulXPow; simp only [sub_add_cancel]; exact (hc n).symm
  refine ⟨fun m => c (m + k), ⟨⟨fun j => ?_, fun m => ?_⟩, fun m => ?_⟩, e⟩
  · refine ((hF.1.1 (k + j)).image fun n => n - (k : ℤ)).subset fun m hm => ⟨m + k, fun h => hm ?_, by ring⟩
    rw [pow_add, hc] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz))).1 h
  · exact mem_OE_of_mul_mem (pow_ne_zero k (ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz)) (pow_mem (varpi_mem_OE₂ hz) k) (hc (m + k) ▸ hF.1.2 _)
  · obtain ⟨s, hs⟩ := completedCircleMulXPow_coeff z k (fun m => c (m + k)) (m + k)
    rw [e, add_sub_cancel_right, mul_comm] at hs
    unfold ScaledCoefficientMem
    refine inV_of_pi_pow_mul hz ((p - 1) * s) ?_
    rw [mul_comm (piT z ^ _), ← hs, mul_comm]
    exact hF.2 _

theorem split_all {z : Fl p} (hz : IsZeta z) (ha : @AxSenTateSplitDivisibility p _) {x : Fl p} (hx : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) :
    ∃ v v', InV z v ∧ MemFractionalPowerSpan z v' ∧ x = v + v' ∧ ∀ k, piT z ^ k ∣ x → piT z ^ k ∣ v ∧ piT z ^ k ∣ v' := by
  classical
  by_cases h0 : x = 0
  · exact ⟨0, 0, inV_zero z, inV'_zero z, by simp [h0], fun k _ => ⟨dvd_zero _, dvd_zero _⟩⟩
  have hex : ∃ k, ¬ piT z ^ k ∣ x := by
    by_contra h
    push Not at h
    exact h0 (eq_zero_of_pi hz h)
  have hk0 : Nat.find hex ≠ 0 := fun h => by simpa [h] using Nat.find_spec hex
  obtain ⟨v, v', hv, hv', e, d, d'⟩ :=
    ha z hz x hx (Nat.find hex - 1) (not_not.1 (Nat.find_min hex (by omega)))
  refine ⟨v, v', hv, hv', e, fun k hk => ?_⟩
  have : k ≤ Nat.find hex - 1 := by
    by_contra h
    exact Nat.find_spec hex ((pow_dvd_pow _ (by omega)).trans hk)
  exact ⟨(pow_dvd_pow _ this).trans d, (pow_dvd_pow _ this).trans d'⟩

theorem split_coeff {z : Fl p} (hz : IsZeta z) (ha : @AxSenTateSplitDivisibility p _) {y : Fl p} (hy : y ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p))
    {r : ℕ} (hr : r < p) :
    ∃ a a', a ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) ∧ a' ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) ∧ InV z (a * varpi z ^ r) ∧ MemFractionalPowerSpan z (a' * varpi z ^ r) ∧
      varpi z * y = a + a' ∧ ∀ k, varpi z ^ (2 * (k + p)) ∣ y → varpi z ^ k ∣ a ∧ varpi z ^ k ∣ a' := by
  obtain ⟨v, v', hv, hv', e, hd⟩ :=
    split_all hz ha (x := varpi z ^ (r + 1) * y) (mul_mem (pow_mem (varpi_mem_OE₂ hz) _) hy)
  have hr1 : piT z ^ r ∣ varpi z ^ (r + 1) * y := by
    refine (pi_pow_dvd_varpi_pow z ?_).mul_right _
    obtain ⟨t, rfl⟩ : ∃ t, p = r + 1 + t := ⟨p - (r + 1), by omega⟩
    rw [show r + 1 + t - 1 = r + t by omega]; nlinarith
  have hle : (p - 1) * r ≤ p * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨a, ha'⟩ := (varpi_pow_dvd_pi_pow z hle).trans (hd r hr1).1
  obtain ⟨a', ha''⟩ := (varpi_pow_dvd_pi_pow z hle).trans (hd r hr1).2
  have hne : varpi z ^ r ≠ 0 := pow_ne_zero _ (ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz)
  refine ⟨a, a', mem_OE_of_mul_mem hne (pow_mem (varpi_mem_OE₂ hz) _) (ha' ▸ mem_OE_of_inV hz hv),
    mem_OE_of_mul_mem hne (pow_mem (varpi_mem_OE₂ hz) _) (ha'' ▸ mem_tiltIntegers_of_memFractionalPowerSpan hz hv'), ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [mul_comm, ← ha']; exact hv
  · rw [mul_comm, ← ha'']; exact hv'
  · refine mul_left_cancel₀ hne ?_
    rw [mul_add, ← ha', ← ha'', ← e, pow_succ, mul_assoc]
  · have h1 : piT z ^ (k + r) ∣ varpi z ^ (r + 1) * y := by
      refine ((pi_of_varpi (k := k + r) ?_)).mul_left _
      exact (pow_dvd_pow _ (by omega)).trans hk
    have h2 := hd _ h1
    have hle' : (p - 1) * (k + r) ≤ p * (k + r) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h3 := (varpi_pow_dvd_pi_pow z hle').trans h2.1
    have h4 := (varpi_pow_dvd_pi_pow z hle').trans h2.2
    rw [add_comm k r, pow_add, ha'] at h3
    rw [add_comm k r, pow_add, ha''] at h4
    exact ⟨(mul_dvd_mul_iff_left hne).1 h3, (mul_dvd_mul_iff_left hne).1 h4⟩

theorem vSer_split {z : Fl p} (hz : IsZeta z) (ha : @AxSenTateSplitDivisibility p _) {F : ℤ → Fl p} (hF : IsFixedFieldSeries z F) :
    ∃ FV FV', IsScaledCoefficientSeries z FV ∧ IsFractionalCoefficientSeries z FV' ∧ completedCircleMulXPow z 1 F = FV + FV' := by
  choose a a' h1 h2 h3 h4 h5 h6 using fun n : ℤ =>
    split_coeff hz ha (hF.2 (n - 1)) (rX_lt_and_dvd_add (p := p) n).1
  have hfin : ∀ k : ℕ, ((fun n : ℤ => n + 1) '' {n | ¬ varpi z ^ (2 * (k + p)) ∣ F n}).Finite :=
    fun k => (hF.1 _).image _
  refine ⟨a, a', ⟨⟨fun k => (hfin k).subset fun n hn => ?_, h1⟩, h3⟩,
    ⟨⟨fun k => (hfin k).subset fun n hn => ?_, h2⟩, h4⟩, ?_⟩
  · exact ⟨n - 1, fun h => hn (h6 n k h).1, by ring⟩
  · exact ⟨n - 1, fun h => hn (h6 n k h).2, by ring⟩
  · funext n
    simp only [completedCircleMulXPow, Pi.add_apply, pow_one, Nat.cast_one]
    exact h5 n

theorem splitS2 (ha : @AxSenTateSplitDivisibility p _) (hst : @Stab178 p _) : @SplitS2 p _ := by
  intro z hz _
  refine ⟨fun F hF => vSer_split hz ha hF, fun F G hF hG => ⟨⟨(eSer_add hF.1 hG.1).1, fun n => ?_⟩,
      ⟨(eSer_add hF.1 hG.1).2, fun n => ?_⟩⟩,
    fun F G hF hG => ⟨⟨(eSer_add hF.1 hG.1).1, fun n => ?_⟩, ⟨(eSer_add hF.1 hG.1).2, fun n => ?_⟩⟩,
    fun g F hF => vSer_completedCircleAction hz g hF, fun g F hF => vSer'_completedCircleAction hz hst g hF,
    fun k F hF => vSer_completedCircleMulXPow hz k hF, fun k F hF => vSer'_completedCircleMulXPow hz k hF,
    fun j F hF => ⟨eSer_smul j hF.1, fun n => ?_⟩, fun j F hF => ⟨eSer_smul j hF.1, fun n => ?_⟩,
    fun k F hF hd => vSer_div hz k hF hd⟩
  · unfold ScaledCoefficientMem; rw [Pi.add_apply, add_mul]; exact inV_add hz (hF.2 n) (hG.2 n)
  · unfold ScaledCoefficientMem; rw [Pi.sub_apply, sub_mul]; exact inV_sub hz (hF.2 n) (hG.2 n)
  · unfold XV'; rw [Pi.add_apply, add_mul]; exact inV'_add (hF.2 n) (hG.2 n)
  · unfold XV'; rw [Pi.sub_apply, sub_mul]; exact inV'_sub (hF.2 n) (hG.2 n)
  · unfold ScaledCoefficientMem; rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact inV_mul hz (inV_natCast z j) (hF.2 n)
  · unfold XV'; rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm]
    exact inV'_mul_inV hz (hF.2 n) (inV_natCast z j)

end
end ArtinGaloisProofs.split178b2
