import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.CosetComponents.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h h' : ℕ}

def sh_O (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) : Subring (LeafSeriesFractionField 0 CC) where
  carrier := {x | ∃ K, NLe β r x K}
  zero_mem' := ⟨0, NLe_zero⟩
  one_mem' := ⟨_, by simpa using NLe_of_HLe (HLe_C (r := r) (additiveForm_apply_zero hβ) (1 : CC))⟩
  add_mem' := fun ⟨_, hK⟩ ⟨_, hL⟩ => ⟨_, NLe_add hr hK hL⟩
  mul_mem' := fun ⟨_, hK⟩ ⟨_, hL⟩ => ⟨_, NLe_mul hr hβ hK hL⟩
  neg_mem' := fun ⟨_, hK⟩ => ⟨_, NLe_neg hK⟩

def sh_e (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (a : Fin h → ℤ_[p]) : LeafSeriesFractionField 0 CC := ik (ex fun i => β i a)

structure localisationDirectSumComponents (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (β' : Fin 1 → (Fin h' → ℤ_[p]) → CC) (r : Fin 1 → ℝ)
    (Q : Finset (Fin h → ℤ_[p])) : Prop where
  dec : ∀ x K, NLe β r x K → ∃ u : (Fin h → ℤ_[p]) → LeafSeriesFractionField 0 CC, (∀ q ∈ Q, NLe β' r (u q) K) ∧
    x = ∑ q ∈ Q, sh_e β q * u q
  uni : ∀ u v : (Fin h → ℤ_[p]) → LeafSeriesFractionField 0 CC, (∀ q ∈ Q, ∃ K, NLe β' r (u q) K) → (∀ q ∈ Q, ∃ K, NLe β' r (v q) K) →
    ∑ q ∈ Q, sh_e β q * u q = ∑ q ∈ Q, sh_e β q * v q → ∀ q ∈ Q, u q = v q
  auxiliaryTransform : ∀ (u v : (Fin h → ℤ_[p]) → LeafSeriesFractionField 0 CC) (z : Fin h → ℤ_[p]), (∀ q ∈ Q, ∃ K, NLe β' r (u q) K) →
    (∀ q ∈ Q, ∃ K, NLe β' r (v q) K) → ∑ q ∈ Q, sh_e β q * u q = sh_e β z * ∑ q ∈ Q, sh_e β q * v q →
    ∀ q0 ∈ Q, ∀ q ∈ Q, β 0 q + β 0 z = β 0 q0 → u q0 = v q

theorem localisationDirectSumComponents_of_coset_reps [CompleteSpace CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin h → ℤ_[p]) → CC)
    (β' : Fin 1 → (Fin h' → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (Q : Finset (Fin h → ℤ_[p])) (hio : ∀ x, ‖io x‖ = ‖x‖)
    (hl : ∀ a, β 0 a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β 0 (Pi.single l 1))
    (hl' : ∀ a, β' 0 a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β' 0 (Pi.single l 1))
    (hG : Gen β r) (hsub : ∀ a', ∃ a, β' 0 a' = β 0 a)
    (hsm : ∀ a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → ∃ a', β 0 a = β' 0 a')
    (hQ : ∀ a, ∃ q ∈ Q, ∃ a', β 0 a = β 0 q + β' 0 a')
    (hQu : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ a', β 0 q = β 0 q' + β' 0 a' → q = q') : localisationDirectSumComponents β β' r Q := by
  classical
  obtain ⟨pr, h1, h2, -, h4⟩ := Comp.holomorphicCosetDecomposition_holds CC io h h' β β' r Q hio hl hl' hG hsub hsm hQ hQu
  have z0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.eq_zero i
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hβ := beta_add_of_lin (m := 0) (β := β) io (fun i a => by rw [z0 i]; exact hl a)
  have hβ' := beta_add_of_lin (m := 0) (β := β') io (fun i a => by rw [z0 i]; exact hl' a)
  have uni0 : ∀ u : (Fin h → ℤ_[p]) → LeafSeriesFractionField 0 CC, (∀ q ∈ Q, ∃ K, NLe β' r (u q) K) →
      ∑ q ∈ Q, sh_e β q * u q = 0 → ∀ q ∈ Q, u q = 0 := by
    intro u hu h0
    choose! K a g e hg using hu
    have hN : ∀ q ∈ Q, ∃ g' ∈ HolomorphicFunctions β' r, u q * sK 0 CC ^ (∑ q ∈ Q, a q) = ik g' := fun q hq => by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hq)
      obtain ⟨e1, e2⟩ := NLe_shift hr (e q hq) (hg q hq) c
      exact ⟨_, ⟨_, e2⟩, hc ▸ e1⟩
    choose! g' hg' e' using hN
    have := h4 g' hg' (toFraction_injective₂ (by
      rw [map_sum, map_zero, ← zero_mul (sK 0 CC ^ (∑ q ∈ Q, a q)), ← h0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q hq => by rw [map_mul, ← e' q hq, mul_assoc]; rfl))
    intro q hq
    have e2 := e' q hq
    rw [this q hq, map_zero] at e2
    exact (mul_eq_zero.mp e2).resolve_right (pow_ne_zero _ fractionCoord_ne_zero)
  have uni : ∀ u v : (Fin h → ℤ_[p]) → LeafSeriesFractionField 0 CC, (∀ q ∈ Q, ∃ K, NLe β' r (u q) K) →
      (∀ q ∈ Q, ∃ K, NLe β' r (v q) K) →
      ∑ q ∈ Q, sh_e β q * u q = ∑ q ∈ Q, sh_e β q * v q → ∀ q ∈ Q, u q = v q := fun u v hu hv e q hq =>
    sub_eq_zero.1 (uni0 (fun q => u q - v q) (fun q hq => (sh_O β' r hr hβ').sub_mem (hu q hq) (hv q hq))
      (by simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self]) q hq)
  refine ⟨?_, uni, ?_⟩
  · rintro x K ⟨a, g, e, hg⟩
    have hs : sK 0 CC ^ a ≠ 0 := pow_ne_zero _ fractionCoord_ne_zero
    refine ⟨fun q => ik (pr q g) / sK 0 CC ^ a, fun q hq => ⟨a, pr q g, div_mul_cancel₀ _ hs, h1 q hq g _ hg⟩, ?_⟩
    rw [eq_div_of_mul_eq hs e, h2 g ⟨_, hg⟩, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, mul_div_assoc, ← h2 g ⟨_, hg⟩]; rfl
  · intro u v z hu hv e q0 hq0 q hq hz
    choose τ hτ a' ha' using hQ
    have he : ∀ b, sh_e β' b ∈ sh_O β' r hr hβ' := fun b =>
      ⟨1, NLe_of_HLe (by simpa using HLe_ex (β := β') (fun _ => b) (gaussLe_one₂ r))⟩
    have key := uni u (fun c => ∑ b ∈ Q.filter (fun b => τ (b + z) = c), sh_e β' (a' (b + z)) * v b) hu
      (fun c _ => (sh_O β' r hr hβ').sum_mem fun b hb =>
        (sh_O β' r hr hβ').mul_mem (he _) (hv b (Finset.mem_filter.1 hb).1)) (by
      rw [e, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := Q) (t := Q) (g := fun b => τ (b + z))
        (fun b _ => hτ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← mul_assoc, ← mul_assoc, ← (Finset.mem_filter.1 hb).2]
      simp only [sh_e, ← map_mul, expSeries_mul_expSeries]
      congr 3
      funext i
      rw [z0 i, Pi.add_apply, Pi.add_apply, ← ha', hβ, add_comm]) q0 hq0
    have t0 : τ (q + z) = q0 := (hQu q0 hq0 _ (hτ _) (a' (q + z)) (by rw [← ha', hβ, hz])).symm
    have a0 : β' 0 (a' (q + z)) = 0 := by
      have := ha' (q + z)
      rw [t0, hβ, hz] at this
      linear_combination -this
    rw [key, Finset.sum_eq_single_of_mem q (Finset.mem_filter.2 ⟨hq, t0⟩)]
    · have : (fun i => β' i (a' (q + z))) = 0 := funext fun i => by rw [z0 i]; exact a0
      rw [sh_e, this, expSeries_zero_eq_one, map_one, one_mul]
    · intro b hb hne
      refine absurd (hQu b (Finset.mem_filter.1 hb).1 q hq (a' (b + z)) ?_) hne
      have := ha' (b + z)
      rw [(Finset.mem_filter.1 hb).2, hβ, ← hz] at this
      linear_combination this

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
