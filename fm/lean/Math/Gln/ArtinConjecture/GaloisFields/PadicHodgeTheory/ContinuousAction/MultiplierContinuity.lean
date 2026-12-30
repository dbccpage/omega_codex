import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.FixedFields
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.BinomialCongruences
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.CyclotomicLogarithm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Filter Topology
namespace ArtinGaloisProofs.ContinuousActionOnCompletion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem one_add_pow {S : Type} [CommRing S] (x : S) (hx : x ∣ (p : S)) (k : ℕ) :
    x ^ (k + 1) ∣ (1 + x) ^ (p ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (1 + x) ^ (p ^ (k + 1)) - 1 =
        (∑ i ∈ Finset.range p, ((1 + x) ^ (p ^ k)) ^ i) * ((1 + x) ^ (p ^ k) - 1) := by
      rw [geom_sum_mul, ← pow_mul, ← pow_succ]
    have e2 : x ∣ ∑ i ∈ Finset.range p, ((1 + x) ^ (p ^ k)) ^ i := by
      have : ∑ i ∈ Finset.range p, ((1 + x) ^ (p ^ k)) ^ i =
          (p : S) + ∑ i ∈ Finset.range p, (((1 + x) ^ (p ^ k)) ^ i - 1) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [this]
      refine dvd_add hx (Finset.dvd_sum fun i _ => ?_)
      have h1 : x ∣ (1 + x) ^ (p ^ k) - 1 := (dvd_pow_self x k.succ_ne_zero).trans ih
      exact h1.trans (by simpa using sub_dvd_pow_sub_pow ((1 + x) ^ (p ^ k)) 1 i)
    rw [e1, pow_succ, mul_comm (x ^ (k + 1)) x]
    exact mul_dvd_mul e2 ih

omit [Fact p.Prime] in
theorem pow_congr {S : Type} [CommRing S] (x : S) (hx : x ∣ (p : S)) (k A B : ℕ)
    (h : ((p ^ k : ℕ) : ℤ) ∣ (A : ℤ) - B) : x ^ k ∣ (1 + x) ^ A - (1 + x) ^ B := by
  have key : ∀ A B : ℕ, B ≤ A → ((p ^ k : ℕ) : ℤ) ∣ (A : ℤ) - B → x ^ k ∣ (1 + x) ^ A - (1 + x) ^ B := by
    intro A B hBA hd
    rw [← Nat.cast_sub hBA, Int.natCast_dvd_natCast] at hd
    obtain ⟨m, hm⟩ := hd
    have eA : A = B + p ^ k * m := by omega
    rw [eA, pow_add, pow_mul, ← mul_sub_one]
    refine Dvd.dvd.mul_left ?_ _
    have h1 : x ^ k ∣ (1 + x) ^ (p ^ k) - 1 := (pow_dvd_pow x k.le_succ).trans (one_add_pow x hx k)
    exact h1.trans (by simpa using sub_dvd_pow_sub_pow ((1 + x) ^ (p ^ k)) 1 m)
  rcases le_total B A with hBA | hAB
  · exact key A B hBA h
  · have := key B A hAB (by rw [← neg_sub]; exact (dvd_neg).2 h)
    rw [← neg_sub]; exact (dvd_neg).2 this

theorem appr_congr (a : ℤ_[p]) (N k : ℕ) (h : a - N ∈ Ideal.span {(p : ℤ_[p]) ^ k}) :
    ((p ^ k : ℕ) : ℤ) ∣ ((a.appr k : ℕ) : ℤ) - N := by
  have hm : ((((a.appr k : ℕ) : ℤ) - N : ℤ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    have e : ((((a.appr k : ℕ) : ℤ) - N : ℤ) : ℤ_[p]) = (a - N) - (a - (a.appr k : ℤ_[p])) := by
      push_cast; ring
    rw [e]
    exact sub_mem h (PadicInt.appr_spec k a)
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hm
  exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.1 hm

omit [Fact p.Prime] in
theorem eq_of_forall_mem {S : Type} [CommRing S] (x : S) [IsHausdorff (Ideal.span {x}) S] {a b : S}
    (h : ∀ k : ℕ, a - b ∈ Ideal.span {x} ^ k) : a = b := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus ‹_› (a - b) fun k => ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  exact h k

theorem th_mul (hp3 : 3 ≤ p) {S : Type} [CommRing S] (x : S) [IsHausdorff (Ideal.span {x}) S]
    (hx : x ∣ (p : S)) (th : Γ p → S) (hth : ∀ g k, th g - thetaTr p x g k ∈ Ideal.span {x} ^ k)
    (g h : Γ p) : th (g * h) = th g * th h := by
  refine eq_of_forall_mem x fun k => ?_
  have h1 := hth (g * h) k
  have h2 := hth g k
  have h3 := hth h k
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1 h2 h3 ⊢
  have h4 : x ^ k ∣ thetaTr p x (g * h) k - thetaTr p x g k * thetaTr p x h k := by
    rw [thetaTr, thetaTr, thetaTr, ← pow_add]
    refine pow_congr x hx k _ _ (appr_congr _ _ k ?_)
    rw [PadicLogarithmBounds.cyclotomicLog_mul hp3]
    have := add_mem (PadicInt.appr_spec k (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g)) (PadicInt.appr_spec k (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ h))
    convert this using 1
    push_cast; ring
  have e : th (g * h) - th g * th h = (th (g * h) - thetaTr p x (g * h) k) +
      (thetaTr p x (g * h) k - thetaTr p x g k * thetaTr p x h k) -
      (th g - thetaTr p x g k) * th h - thetaTr p x g k * (th h - thetaTr p x h k) := by ring
  rw [e]
  exact dvd_sub (dvd_sub (dvd_add h1 h4) (h2.mul_right _)) (h3.mul_left _)

theorem epsNear_nhds (m : ℕ) (hm : 1 ≤ m) : ∀ᶠ h in 𝓝 (1 : Γ p), ArtinGalois.CyclotomicTiltDescent.EpsNear m h := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1m : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ m)
  have hU := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (L := Qp p) z
  refine Filter.mem_of_superset (hU.mem_nhds (MulAction.stabilizer _ z).one_mem) fun h hh => ?_
  have hfix : h z = z := hh
  have hs := cyclotomicCharacter.spec p h.toRingEquiv z hz.pow_eq_one
  change h z = z ^ (((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ h : ℤ_[p]ˣ) : ℤ_[p]).toZModPow m).val at hs
  rw [hfix] at hs
  have hv := hz.pow_inj h1m (ZMod.val_lt _) ((pow_one z).trans hs)
  have h1 : (((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ h : ℤ_[p]ˣ) : ℤ_[p]).toZModPow m) = 1 := (ZMod.val_eq_one h1m _).1 hv.symm
  change ((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ h : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ m}
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, h1, sub_self]

theorem eventually_logZ_mem_span_pow (m : ℕ) (hm : 2 ≤ m) :
    ∀ᶠ h in 𝓝 (1 : Γ p), ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ h ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
  filter_upwards [epsNear_nhds m (by omega)] with h hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hn : ‖((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ h : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hε
  have hpm : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) q1 hm
  have hl : ‖logEps h‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have := ArtinGaloisProofs.theta178.norm_padicLog₄ (hn.trans hpm)
    rw [show logEps h = padicLogarithm (((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ h : ℤ_[p]) : ℚ_[p])) from rfl, this]
    exact hn
  have h1 : ‖logEps h‖ ≤ 1 := hl.trans (hpm.trans (pow_le_one₀ (by positivity) q1))
  have e : ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ h = (⟨logEps h, h1⟩ : ℤ_[p]) := dif_pos h1
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow, e]
  exact hl

theorem th_cont (hp3 : 3 ≤ p) {S : Type} [CommRing S] (x : S) (hx : x ∣ (p : S))
    (th : Γ p → S) (hth : ∀ g k, th g - thetaTr p x g k ∈ Ideal.span {x} ^ k) (k : ℕ) (g₀ : Γ p) :
    ∀ᶠ g in 𝓝 g₀, th g - th g₀ ∈ Ideal.span {x} ^ k := by
  have hT : Tendsto (fun g => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have := (continuous_const_mul g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at this
  filter_upwards [hT.eventually (eventually_logZ_mem_span_pow (max k 2) (le_max_right _ _))] with g hg
  have hsub : Ideal.span {(p : ℤ_[p]) ^ max k 2} ≤ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [Ideal.span_singleton_le_span_singleton]; exact pow_dvd_pow _ (le_max_left _ _)
  have e1 : ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g = ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g₀ + ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ (g₀⁻¹ * g) := by
    rw [← PadicLogarithmBounds.cyclotomicLog_mul hp3, mul_inv_cancel_left]
  have h1 := hth g k
  have h2 := hth g₀ k
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1 h2 ⊢
  have h4 : x ^ k ∣ thetaTr p x g k - thetaTr p x g₀ k := by
    rw [thetaTr, thetaTr]
    refine pow_congr x hx k _ _ (appr_congr _ _ k ?_)
    rw [e1]
    have := add_mem (PadicInt.appr_spec k (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g₀)) (hsub hg)
    convert this using 1
    ring
  have e : th g - th g₀ = (th g - thetaTr p x g k) + (thetaTr p x g k - thetaTr p x g₀ k) -
      (th g₀ - thetaTr p x g₀ k) := by ring
  rw [e]
  exact dvd_sub (dvd_add h1 h4) h2

end
end ArtinGaloisProofs.ContinuousActionOnCompletion
