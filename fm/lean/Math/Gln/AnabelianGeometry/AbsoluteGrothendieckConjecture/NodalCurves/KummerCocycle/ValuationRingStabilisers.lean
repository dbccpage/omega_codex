import Mathlib

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {F K : Type} [Group F] [Field K]

def stabilizesValuationSubring (ac : F →* RingAut K) (O : ValuationSubring K) (d : F) : Prop := ∀ z : K, z ∈ O ↔ ac d z ∈ O

theorem stabilizesValuationSubring_conj_iff (ac : F →* RingAut K) {O1 O2 : ValuationSubring K} {d : F}
    (h : ∀ z : K, z ∈ O1 ↔ ac d z ∈ O2) (d' : F) : stabilizesValuationSubring ac O2 d' ↔ stabilizesValuationSubring ac O1 (d⁻¹ * d' * d) := by
  have hm : ∀ (a b : F) (z : K), ac (a * b) z = ac a (ac b z) := fun a b z => by rw [map_mul]; rfl
  constructor
  · intro h2 z
    rw [h, h, hm, hm, ← hm d d⁻¹, mul_inv_cancel, map_one]
    exact h2 (ac d z)
  · intro h1 z
    obtain ⟨z0, rfl⟩ := (ac d).surjective z
    have e : ac d' (ac d z0) = ac d (ac (d⁻¹ * d' * d) z0) := by
      rw [← hm, ← hm]
      congr 2
      group
    rw [← h, e, ← h]
    exact h1 z0

def movedValuationSubring (ac : F →* RingAut K) (O : ValuationSubring K) (t : F) : ValuationSubring K :=
  O.comap ((ac t : K ≃+* K) : K →+* K)

theorem mem_movedValuationSubring_iff (ac : F →* RingAut K) (O : ValuationSubring K) (t : F) (z : K) :
    z ∈ movedValuationSubring ac O t ↔ ac t z ∈ O := Iff.rfl

theorem mv_st (ac : F →* RingAut K) (O : ValuationSubring K) (t d : F) :
    stabilizesValuationSubring ac (movedValuationSubring ac O t) d ↔ stabilizesValuationSubring ac O (t * d * t⁻¹) := by
  rw [stabilizesValuationSubring_conj_iff ac (fun z => mem_movedValuationSubring_iff ac O t z) (t * d * t⁻¹)]
  simp [mul_assoc]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
