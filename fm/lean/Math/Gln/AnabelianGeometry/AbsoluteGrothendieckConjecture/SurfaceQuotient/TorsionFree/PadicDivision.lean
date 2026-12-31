import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def padicIntDivPrimePow (a : ℕ) (v : ℤ_[p]) : ℤ_[p] := if h : ∃ z, v = (p : ℤ_[p]) ^ a * z then h.choose else 0

theorem padicInt_prime_pow_ne_zero (a : ℕ) : (p : ℤ_[p]) ^ a ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem divPrimePow_eq_of_eq_mul {a : ℕ} {v z : ℤ_[p]} (h : v = (p : ℤ_[p]) ^ a * z) : padicIntDivPrimePow p a v = z := by
  have h' : ∃ z, v = (p : ℤ_[p]) ^ a * z := ⟨z, h⟩
  unfold padicIntDivPrimePow
  rw [dif_pos h']
  exact mul_left_cancel₀ (padicInt_prime_pow_ne_zero p a) (h'.choose_spec.symm.trans h)

theorem prime_pow_mul_divPrimePow {a : ℕ} {v : ℤ_[p]} (h : ∃ z, v = (p : ℤ_[p]) ^ a * z) :
    (p : ℤ_[p]) ^ a * padicIntDivPrimePow p a v = v := by
  obtain ⟨z, hz⟩ := h
  rw [divPrimePow_eq_of_eq_mul p hz, hz]

theorem continuousOn_divPrimePow {X : Type} [TopologicalSpace X] {a : ℕ} {f : X → ℤ_[p]} {s : Set X}
    (hf : ContinuousOn f s) (hd : ∀ x ∈ s, ∃ z, f x = (p : ℤ_[p]) ^ a * z) :
    ContinuousOn (fun x => padicIntDivPrimePow p a (f x)) s := by
  have hc : Continuous fun z : ℤ_[p] => (p : ℤ_[p]) ^ a * z := continuous_const.mul continuous_id
  have he := hc.isClosedEmbedding (mul_right_injective₀ (padicInt_prime_pow_ne_zero p a))
  rw [he.isInducing.continuousOn_iff]
  exact hf.congr fun x hx => prime_pow_mul_divPrimePow p (hd x hx)

theorem continuous_padicInt_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  have hlc : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun y hy => ?_⟩
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  exact hlc.continuous

theorem exists_eq_prime_mul_of_toZMod_eq_zero {v : ℤ_[p]} (h : PadicInt.toZMod v = 0) : ∃ z, v = (p : ℤ_[p]) * z := by
  have h1 : v ∈ IsLocalRing.maximalIdeal ℤ_[p] := by rw [← PadicInt.ker_toZMod]; exact h
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h1
  obtain ⟨z, hz⟩ := h1
  exact ⟨z, by rw [← hz, mul_comm]⟩

theorem exists_not_prime_pow_dvd_of_ne_zero {v : ℤ_[p]} (hv : v ≠ 0) : ∃ a : ℕ, ¬ ∃ z, v = (p : ℤ_[p]) ^ a * z := by
  refine ⟨v.valuation + 1, fun ⟨z, hz⟩ => ?_⟩
  have hs := PadicInt.unitCoeff_spec hv
  have e1 : ((PadicInt.unitCoeff hv : ℤ_[p])) * (p : ℤ_[p]) ^ v.valuation =
      ((p : ℤ_[p]) * z) * (p : ℤ_[p]) ^ v.valuation := by
    rw [← hs]
    refine hz.trans ?_
    ring
  have e2 := mul_right_cancel₀ (padicInt_prime_pow_ne_zero p v.valuation) e1
  have hu : IsUnit ((p : ℤ_[p]) * z) := e2 ▸ (PadicInt.unitCoeff hv).isUnit
  exact PadicInt.p_nonunit (isUnit_of_mul_isUnit_left hu)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
