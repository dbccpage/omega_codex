import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.NewtonPolygonLifts
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.CompleteQuotient
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section pa
variable {p : ℕ} {B : Type} [CommRing B]

theorem mem_powMulIdeal_iff {k : ℕ} {𝔞 : Ideal B} {x : B} : x ∈ pa p k 𝔞 ↔ ∃ a ∈ 𝔞, (p : B) ^ k * a = x := by
  unfold pa; exact Ideal.mem_span_singleton_mul

theorem pa_antitone (𝔞 : Ideal B) {j k : ℕ} (h : j ≤ k) : pa p k 𝔞 ≤ pa p j 𝔞 :=
  Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))

theorem powMulIdeal_mul_le (𝔞 : Ideal B) (j k : ℕ) : pa p j 𝔞 * pa p k 𝔞 ≤ pa p (j + k) 𝔞 := by
  unfold pa
  calc Ideal.span {(p : B) ^ j} * 𝔞 * (Ideal.span {(p : B) ^ k} * 𝔞)
      = Ideal.span {(p : B) ^ (j + k)} * (𝔞 * 𝔞) := by
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]; ring
    _ ≤ Ideal.span {(p : B) ^ (j + k)} * 𝔞 := Ideal.mul_mono_right Ideal.mul_le_left

theorem pa_le_ideal (𝔞 : Ideal B) (k : ℕ) : pa p k 𝔞 ≤ 𝔞 := Ideal.mul_le_right

theorem mul_mem_powMulIdeal (𝔞 : Ideal B) (j k : ℕ) (x y : B) (hx : x ∈ pa p j 𝔞) (hy : y ∈ pa p k 𝔞) :
    x * y ∈ pa p (j + k) 𝔞 := powMulIdeal_mul_le 𝔞 j k (Ideal.mul_mem_mul hx hy)

theorem pow_mul_mem_powMulIdeal (𝔞 : Ideal B) (j k : ℕ) (x : B) (hx : x ∈ pa p k 𝔞) :
    (p : B) ^ j * x ∈ pa p (j + k) 𝔞 := by
  obtain ⟨a, ha, rfl⟩ := mem_powMulIdeal_iff.1 hx
  exact mem_powMulIdeal_iff.2 ⟨a, ha, by ring⟩
end pa

section ring
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

def FiltrationIdeal₂ (k : ℕ) : Ideal S.B.R := 𝔟 ⊔ pa p k S.𝔞

theorem filtrationIdeal_antitone {j k : ℕ} (h : j ≤ k) : FiltrationIdeal₂ S 𝔟 k ≤ FiltrationIdeal₂ S 𝔟 j :=
  sup_le_sup_left (pa_antitone _ h) _

theorem Ik_mul_Ik_le {k l : ℕ} (h : l ≤ k + k) : FiltrationIdeal₂ S 𝔟 k * FiltrationIdeal₂ S 𝔟 k ≤ FiltrationIdeal₂ S 𝔟 l := by
  unfold FiltrationIdeal₂
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · exact Ideal.mul_le_left.trans le_sup_left
  · exact Ideal.mul_le_left.trans le_sup_left
  · exact Ideal.mul_le_right.trans le_sup_left
  · exact (powMulIdeal_mul_le _ k k).trans ((pa_antitone _ h).trans le_sup_right)

abbrev TransitionKernel (k l : ℕ) : Ideal (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l) := (FiltrationIdeal₂ S 𝔟 k).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l))

theorem Jk_mul_Jk_eq_bot {k l : ℕ} (h : l ≤ k + k) : TransitionKernel S 𝔟 k l * TransitionKernel S 𝔟 k l = ⊥ := by
  unfold TransitionKernel
  rw [← Ideal.map_mul, eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact Ik_mul_Ik_le S 𝔟 h hx

theorem p_mem_max : (p : S.B.R) ∈ IsLocalRing.maximalIdeal S.B.R := by
  have hc := S.mod.ringComplete
  have := hc.loc
  have hne : Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} ≠ ⊤ := by
    intro h; rw [h] at this
    exact (IsLocalRing.toNontrivial (R := S.B.R ⧸ (⊤ : Ideal S.B.R))).exists_pair_ne.elim
      fun a ha => ha.elim fun b hab => hab (Subsingleton.elim a b)
  have hm : (p : S.B.R) ^ (2 * S.ν + 1) ∈ IsLocalRing.maximalIdeal S.B.R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; exact hne (Ideal.span_singleton_eq_top.2 hu)
  exact (IsLocalRing.maximalIdeal.isMaximal S.B.R).isPrime.mem_of_pow_mem _ hm

theorem Ik_ne_top_of_one_le (h𝔟 : 𝔟 ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) : FiltrationIdeal₂ S 𝔟 k ≠ ⊤ := by
  have h1 : 𝔟 ≤ IsLocalRing.maximalIdeal S.B.R := IsLocalRing.le_maximalIdeal h𝔟
  have h2 : pa p k S.𝔞 ≤ IsLocalRing.maximalIdeal S.B.R := by
    refine (pa_antitone S.𝔞 hk).trans (Ideal.mul_le_left.trans ?_)
    rw [pow_one, Ideal.span_singleton_le_iff_mem]; exact p_mem_max S
  intro h
  have := sup_le h1 h2
  unfold FiltrationIdeal₂ at h; rw [h] at this
  exact (IsLocalRing.maximalIdeal.isMaximal S.B.R).ne_top (top_le_iff.1 this)

theorem span_prime_pow_ne_top : Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} ≠ ⊤ := by
  have hc := S.mod.ringComplete
  have := hc.loc
  intro h; rw [h] at this
  exact (IsLocalRing.toNontrivial (R := S.B.R ⧸ (⊤ : Ideal S.B.R))).exists_pair_ne.elim
    fun a ha => ha.elim fun b hab => hab (Subsingleton.elim a b)

theorem complete_baseRing : IsCompleteNoetherianLocal₅ p S.B.R where
  noeth := inferInstance
  loc := inferInstance
  isAdicComplete₂ := by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact S.B.complete
  fin := by
    have hc := S.mod.ringComplete
    have hle : Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} ≤ IsLocalRing.maximalIdeal S.B.R :=
      Ideal.span_singleton_le_iff_mem _ |>.2 (Ideal.pow_mem_of_mem _ (p_mem_max S) _ (by omega))
    have h1 := hc.fin
    rw [← jac_quot _ (span_prime_pow_ne_top S), IsLocalRing.ringJacobson_eq_maximalIdeal] at h1
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact Finite.of_equiv _ (DoubleQuot.quotQuotEquivQuotOfLE hle).toEquiv
  ch := by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact p_mem_max S

theorem isComplete_baseRing_quotient_level (h𝔟 : 𝔟 ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) : IsCompleteNoetherianLocal₅ p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k) :=
  completeLocal_quotient (complete_baseRing S) _ (Ik_ne_top_of_one_le S 𝔟 h𝔟 hk)

theorem tf (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k : ℕ} {x : S.B.R}
    (h : (p : S.B.R) ^ k * x ∈ 𝔟) : x ∈ 𝔟 := by
  have h1 : ((p : OE S.E) ^ k) • (Ideal.Quotient.mk 𝔟 x) = 0 := by
    rw [Algebra.smul_def, map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk 𝔟), ← map_pow,
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  have hp : ((p : OE S.E) ^ k) ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg (fun o : OE S.E => (o : Ql p)) h0
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at this
    exact (Fact.out : p.Prime).ne_zero this
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 hp
  · exact Ideal.Quotient.eq_zero_iff_mem.1 h2

end ring
end ArtinGaloisProofs.LiftingIterationStep
