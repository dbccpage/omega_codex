import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.Statement

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open Finset IsUltrametricDist

universe u

section

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem ringEquiv_pow_succ_apply (g : Ω ≃+* Ω) (k : ℕ) (x : Ω) : (g ^ (k + 1)) x = g ((g ^ k) x) := by
  rw [pow_succ', RingAut.mul_apply]

theorem ringEquiv_pow_zero_apply (g : Ω ≃+* Ω) (x : Ω) : (g ^ 0) x = x := by
  rw [pow_zero]; rfl

theorem norm_ringEquiv_pow_apply (g : Ω ≃+* Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) (k : ℕ) (x : Ω) :
    ‖(g ^ k) x‖ = ‖x‖ := by
  induction k with
  | zero => rw [ringEquiv_pow_zero_apply]
  | succ k ih => rw [ringEquiv_pow_succ_apply, hg, ih]

theorem ringEquiv_pow_apply_mem_subfield (S : Subfield Ω) (g : Ω ≃+* Ω) (hS : ∀ x ∈ S, g x ∈ S) (k : ℕ) :
    ∀ x ∈ S, (g ^ k) x ∈ S := by
  induction k with
  | zero => intro x hx; rwa [ringEquiv_pow_zero_apply]
  | succ k ih => intro x hx; rw [ringEquiv_pow_succ_apply]; exact hS _ (ih x hx)

theorem iterate_sub_self_mem_and_norm_le (S : Subfield Ω) (g : Ω ≃+* Ω) (hS : ∀ x ∈ S, g x ∈ S) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hb : isNormBoundOn (S : Set Ω) (fun x => g x - x) ρ) (k : ℕ) :
    ∀ x ∈ S, (fun y => g y - y)^[k] x ∈ S ∧ ‖(fun y => g y - y)^[k] x‖ ≤ ρ ^ k * ‖x‖ := by
  induction k with
  | zero => intro x hx; simp [hx]
  | succ k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    rw [Function.iterate_succ_apply']
    refine ⟨S.sub_mem (hS _ h1) h1, ?_⟩
    calc ‖g ((fun y => g y - y)^[k] x) - (fun y => g y - y)^[k] x‖
        ≤ ρ * ‖(fun y => g y - y)^[k] x‖ := hb _ h1
      _ ≤ ρ * (ρ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left h2 hρ
      _ = ρ ^ (k + 1) * ‖x‖ := by ring

def ringEquivAddEnd (g : Ω ≃+* Ω) : AddMonoid.End Ω := g.toAddEquiv.toAddMonoidHom

theorem ringEquivAddEnd_apply (g : Ω ≃+* Ω) (x : Ω) : ringEquivAddEnd g x = g x := rfl

theorem addMonoidEnd_sum_apply {ι : Type*} (s : Finset ι) (f : ι → AddMonoid.End Ω) (x : Ω) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl

theorem addMonoidEnd_mul_apply (A B : AddMonoid.End Ω) (x : Ω) : (A * B) x = A (B x) := rfl

theorem addMonoidEnd_mul_natCast_apply (A : AddMonoid.End Ω) (n : ℕ) (x : Ω) :
    (A * (n : AddMonoid.End Ω)) x = n • A x := by
  rw [addMonoidEnd_mul_apply, AddMonoid.End.natCast_apply, map_nsmul]

theorem ringEquivAddEnd_pow_apply (g : Ω ≃+* Ω) (k : ℕ) (x : Ω) : ((ringEquivAddEnd g) ^ k) x = (g ^ k) x := by
  induction k with
  | zero => rw [ringEquiv_pow_zero_apply, pow_zero]; rfl
  | succ k ih =>
    rw [ringEquiv_pow_succ_apply, pow_succ', ← ih]; rfl

theorem ringEquivAddEnd_sub_one_pow_apply (g : Ω ≃+* Ω) (k : ℕ) (x : Ω) :
    ((ringEquivAddEnd g - 1) ^ k) x = (fun y => g y - y)^[k] x := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

theorem norm_prime_choose_le_inv₂ (p : ℕ) (hp : p.Prime) (hpΩ : ‖(p : Ω)‖ = (p : ℝ)⁻¹) (k : ℕ)
    (hk0 : k ≠ 0) (hkp : k < p) : ‖((p.choose k : ℕ) : Ω)‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨q, hq⟩ := hp.dvd_choose_self hk0 hkp
  rw [hq, Nat.cast_mul, norm_mul, hpΩ]
  have := norm_natCast_le_one Ω q
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  nlinarith

theorem sum_add_one_pow_eq_sum_pow_mul_choose {R : Type*} [Ring R] (h : R) (n : ℕ) :
    ∑ i ∈ range n, (h + 1) ^ i = ∑ k ∈ range n, h ^ k * ((n.choose (k + 1) : ℕ) : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, (Commute.one_right h).add_pow]
    have hc : ∀ k, (((n + 1).choose (k + 1) : ℕ) : R) = (n.choose k : R) + (n.choose (k + 1) : R) := by
      intro k; rw [Nat.choose_succ_succ', Nat.cast_add]
    simp_rw [hc, mul_add, sum_add_distrib, one_pow, mul_one]
    rw [sum_range_succ (fun k => h ^ k * ((n.choose (k + 1) : ℕ) : R)) n]
    simp [Nat.choose_succ_self]
    abel

end

theorem cyclicTowerPowEstimate_thm : cyclicTowerPowEstimate.{u} := by
  intro Ω _ _ p hp hpΩ S g hg hS ρ hρ0 hρ1 hb x hx
  set G := ringEquivAddEnd g
  have hexp : (g ^ p) x - x =
      ∑ m ∈ range p, (p.choose (m + 1)) • (fun y => g y - y)^[m + 1] x := by
    have h1 : G ^ p = ∑ m ∈ range (p + 1), (G - 1) ^ m * 1 ^ (p - m) * ((p.choose m : ℕ) : AddMonoid.End Ω) := by
      rw [← (Commute.one_right (G - 1)).add_pow, sub_add_cancel]
    have h2 := congrArg (fun T : AddMonoid.End Ω => T x) h1
    simp only [ringEquivAddEnd_pow_apply, G] at h2
    rw [h2, addMonoidEnd_sum_apply, sum_range_succ']
    simp only [one_pow, mul_one, addMonoidEnd_mul_natCast_apply,
      ringEquivAddEnd_sub_one_pow_apply, Nat.choose_zero_right, one_smul, Function.iterate_zero, id]
    abel
  show ‖(g ^ p) x - x‖ ≤ _
  rw [hexp]
  have hM : 0 ≤ max (ρ ^ p) (p : ℝ)⁻¹ * ‖x‖ := by positivity
  refine norm_sum_le_of_forall_le_of_nonneg hM ?_
  intro m hm
  rw [mem_range] at hm
  obtain ⟨_, hy⟩ := iterate_sub_self_mem_and_norm_le S g hS ρ hρ0 hb (m + 1) x hx
  rw [nsmul_eq_mul, norm_mul]
  rcases Nat.lt_or_ge (m + 1) p with h | h
  · have hc := norm_prime_choose_le_inv₂ p hp hpΩ (m + 1) (Nat.succ_ne_zero m) h
    have hρm : ρ ^ (m + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
    calc ‖((p.choose (m + 1) : ℕ) : Ω)‖ * ‖(fun y => g y - y)^[m + 1] x‖
        ≤ (p : ℝ)⁻¹ * (ρ ^ (m + 1) * ‖x‖) := by gcongr
      _ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
          have : ρ ^ (m + 1) * ‖x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x]
          gcongr
      _ ≤ max (ρ ^ p) (p : ℝ)⁻¹ * ‖x‖ := by gcongr; exact le_max_right _ _
  · have hmp : m + 1 = p := by omega
    rw [hmp, Nat.choose_self, Nat.cast_one, norm_one, one_mul]
    rw [hmp] at hy
    calc _ ≤ ρ ^ p * ‖x‖ := hy
      _ ≤ max (ρ ^ p) (p : ℝ)⁻¹ * ‖x‖ := by gcongr; exact le_max_left _ _

theorem norm_ringEquiv_pow_sub_self_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (g : Ω ≃+* Ω)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (S : Set Ω) (σ : ℝ) (hσ : 0 ≤ σ) (hb : isNormBoundOn S (fun x => g x - x) σ)
    (w : Ω) (hw : w ∈ S) (m : ℕ) : ‖(g ^ m) w - w‖ ≤ σ * ‖w‖ := by
  induction m with
  | zero => rw [ringEquiv_pow_zero_apply, sub_self, norm_zero]; positivity
  | succ m ih =>
    have e : (g ^ (m + 1)) w - w = g ((g ^ m) w - w) + (g w - w) := by
      rw [ringEquiv_pow_succ_apply, map_sub]; ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hg]; exact ih
    · exact hb w hw

theorem cyclicTowerNormEstimate_thm : cyclicTowerNormEstimate.{u} := by
  intro Ω _ _ p S g hg σ hσ0 hσ1 hb w hw
  induction p with
  | zero => simp; positivity
  | succ m ih =>
    rw [prod_range_succ, pow_succ]
    have hd := norm_ringEquiv_pow_sub_self_le g hg (S : Set Ω) σ hσ0 hb w hw m
    have e : (∏ i ∈ range m, (g ^ i) w) * (g ^ m) w - w ^ m * w =
        ((∏ i ∈ range m, (g ^ i) w) - w ^ m) * (g ^ m) w + w ^ m * ((g ^ m) w - w) := by ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_ringEquiv_pow_apply g hg]
      calc _ ≤ σ * ‖w‖ ^ m * ‖w‖ := by gcongr
        _ = σ * ‖w‖ ^ (m + 1) := by ring
    · rw [norm_mul, norm_pow]
      calc _ ≤ ‖w‖ ^ m * (σ * ‖w‖) := by gcongr
        _ = σ * ‖w‖ ^ (m + 1) := by ring

theorem cyclicTowerFrobeniusEstimate_thm : cyclicTowerFrobeniusEstimate.{u} := by
  intro Ω _ _ p hp hpΩ g hg w
  have key := add_pow_prime_eq' hp (g w - w) w
  rw [sub_add_cancel] at key
  have e : (g w - w) ^ p - (g (w ^ p) - w ^ p) = -((p : Ω) *
      ∑ k ∈ Ioo 0 p, (g w - w) ^ k * w ^ (p - k) * ((p.choose k / p : ℕ) : Ω)) := by
    rw [map_pow, key]; ring
  rw [e, norm_neg, norm_mul, hpΩ]
  have hw1 : ‖g w - w‖ ≤ ‖w‖ := by
    rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le (hg w).le (norm_neg w).le)
  gcongr
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro k hk
  rw [mem_Ioo] at hk
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hc := norm_natCast_le_one Ω (p.choose k / p)
  calc ‖g w - w‖ ^ k * ‖w‖ ^ (p - k) * ‖((p.choose k / p : ℕ) : Ω)‖
      ≤ ‖w‖ ^ k * ‖w‖ ^ (p - k) * 1 := by gcongr
    _ = ‖w‖ ^ p := by rw [mul_one, ← pow_add]; congr 1; omega

theorem norm_sum_range_pow_apply_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ) (hp : p.Prime)
    (hpΩ : ‖(p : Ω)‖ = (p : ℝ)⁻¹) (S : Subfield Ω) (g : Ω ≃+* Ω) (hS : ∀ x ∈ S, g x ∈ S)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hb : isNormBoundOn (S : Set Ω) (fun x => g x - x) σ) :
    ∀ x ∈ S, ‖∑ i ∈ range p, (g ^ i) x‖ ≤ max σ (p : ℝ)⁻¹ * ‖x‖ := by
  intro x hx
  set G := ringEquivAddEnd g
  have h1 := sum_add_one_pow_eq_sum_pow_mul_choose (G - 1) p
  rw [sub_add_cancel] at h1
  have h2 := congrArg (fun T : AddMonoid.End Ω => T x) h1
  simp only [addMonoidEnd_sum_apply, ringEquivAddEnd_pow_apply, addMonoidEnd_mul_natCast_apply,
    ringEquivAddEnd_sub_one_pow_apply, G] at h2
  rw [h2]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro k hk
  rw [mem_range] at hk
  obtain ⟨_, hy⟩ := iterate_sub_self_mem_and_norm_le S g hS σ hσ0 hb k x hx
  rw [nsmul_eq_mul, norm_mul]
  rcases Nat.lt_or_ge (k + 1) p with h | h
  · have hc := norm_prime_choose_le_inv₂ p hp hpΩ (k + 1) (Nat.succ_ne_zero k) h
    have hσk : σ ^ k ≤ 1 := pow_le_one₀ hσ0 hσ1
    calc _ ≤ (p : ℝ)⁻¹ * (σ ^ k * ‖x‖) := by gcongr
      _ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
          have : σ ^ k * ‖x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x]
          gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hkp : k + 1 = p := by omega
    rw [hkp, Nat.choose_self, Nat.cast_one, norm_one, one_mul]
    have hk0 : k ≠ 0 := by have := hp.two_le; omega
    calc _ ≤ σ ^ k * ‖x‖ := hy
      _ ≤ σ * ‖x‖ := by gcongr; exact pow_le_of_le_one hσ0 hσ1 hk0
      _ ≤ _ := by gcongr; exact le_max_left _ _

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations
