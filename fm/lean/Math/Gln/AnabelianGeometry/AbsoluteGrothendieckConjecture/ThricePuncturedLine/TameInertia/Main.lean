import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.FrobeniusTameRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.FrobeniusCyclotomicCharacter

namespace AbsoluteGrothendieck.ThricePuncturedLine

theorem tameInertia_of_residueAction (l : ℕ) [Fact l.Prime] (hR : Res_Cut) : Tame_Cut l := by
  intro q O hq hl hO
  obtain ⟨φ, hφ, hf⟩ := exists_frobenius_mem_decomposition hR hq O hO
  refine ⟨fun τ hτ => Units.ext ?_, φ, cyclotomicChar_eq_of_frobenius_congr hq hl hO hf, fun τ hτ => conj_mem_inertia_of_mem_decomposition hφ hτ, fun c hc τ hτ => ?_⟩
  · have := cyclotomicChar_eq_of_frobenius_congr (l := l) hq hl hO (σ := τ) (a := 1) (fun z hz => by rw [pow_one]; exact hτ.2 z hz)
    simpa using this
  · have h1 := (Inr O).pow_mem hτ q
    have h2 := (Inr O).mul_mem (conj_mem_inertia_of_mem_decomposition hφ hτ) ((Inr O).inv_mem h1)
    have h3 := hc.2 _ h2 _ h1
    rw [inv_mul_cancel_right, padicChar_eq_zero_of_isWildInertiaElement hq hl hO hc h2 (isWildInertiaElement_frobenius_conj_mul_pow_inv hφ hf hτ), zero_add, padicChar_map_pow hc hτ] at h3
    exact h3

end AbsoluteGrothendieck.ThricePuncturedLine
