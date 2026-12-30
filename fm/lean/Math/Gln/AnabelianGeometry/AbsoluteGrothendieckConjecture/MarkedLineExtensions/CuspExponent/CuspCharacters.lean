import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.InertiaOnRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.CuspNormalisers

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k}
  {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] {ι : Kb k →+* Ω}
  {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N}

omit [TopologicalSpace E] [IsTopologicalGroup E] [Algebra K Ω] in
theorem le_ker_of_compatible_action (hpr : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (e : E), π γ = (e : E ⧸ N) → ∀ z : Kb k, ι (pr e z) = γ (ι z)) :
    N ≤ pr.ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  refine AlgEquiv.ext fun z => ι.injective ?_
  rw [hpr 1 u (by rw [map_one]; exact ((QuotientGroup.eq_one_iff u).2 hu).symm) z]
  simp

variable {M : ℕ+} {n : ℕ} {x : Fin n → E}

theorem cy_sup_le_ker (hm : Mark pr x) (hNk : N ≤ pr.ker) (c : Fin n) : ClosedCyclicSubgroup₂ (x c) ⊔ N ≤ pr.ker :=
  sup_le (closedCyclic_le_of_isClosed (ker_closed hm.cont) (hm.mem c)) hNk

theorem character_eq_mul_of_mem_closedCyclic_sup (hm : Mark pr x) (hNk : N ≤ pr.ker) (hk : KilledByCharacters pr N M) {c : Fin n} {la : E → ZMod M}
    (hla : IsCharacterModOn pr.ker M la) (h1 : la (x c) = 1) {e : E} (he : e ∈ ClosedCyclicSubgroup₂ (x c) ⊔ N) :
    ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l e = la e * l (x c) := by
  intro l hl
  have h2 : e ∈ ((ClosedCyclicSubgroup₂ (x c) ⊔ N : Subgroup E) : Set E) := he
  rw [Subgroup.mul_normal] at h2
  obtain ⟨a, ha, b, hb, rfl⟩ := h2
  have haF : a ∈ pr.ker := closedCyclic_le_of_isClosed (ker_closed hm.cont) (hm.mem c) ha
  have hs := isCharacterModOn_sub_mul hl hla (l (x c))
  have h0 := ker_character_eq_zero_on_closedCyclic hm hs (hm.mem c) (by simp only [h1, mul_one, sub_self]) a ha
  rw [hl.2 a haF b (hNk hb), hla.2 a haF b (hNk hb), hk l hl b hb, hk la hla b hb, add_zero, add_zero]
  rw [sub_eq_zero] at h0
  rw [h0, mul_comm]

theorem character_eq_zero_on_cy_sup (hm : Mark pr x) (hNk : N ≤ pr.ker) (hk : KilledByCharacters pr N M) {c : Fin n} {l : E → ZMod M}
    (hl : IsCharacterModOn pr.ker M l) (h0 : l (x c) = 0) {e : E} (he : e ∈ ClosedCyclicSubgroup₂ (x c) ⊔ N) : l e = 0 := by
  have h2 : e ∈ ((ClosedCyclicSubgroup₂ (x c) ⊔ N : Subgroup E) : Set E) := he
  rw [Subgroup.mul_normal] at h2
  obtain ⟨a, ha, b, hb, rfl⟩ := h2
  have haF : a ∈ pr.ker := closedCyclic_le_of_isClosed (ker_closed hm.cont) (hm.mem c) ha
  rw [hl.2 a haF b (hNk hb), hk l hl b hb, add_zero]
  exact ker_character_eq_zero_on_closedCyclic hm hl (hm.mem c) h0 a ha

theorem inertia_image_eq_conj {O : ValuationSubring Ω} {f z : E} (hO : Onto pr K N π O f z) {γ : Ω ≃ₐ[RatFunc K] Ω}
    (hγ : Ine K O γ) : ∃ e ∈ ClosedCyclicSubgroup₂ z ⊔ N, π γ = ((f * e * f⁻¹ : E) : E ⧸ N) := by
  refine ⟨f⁻¹ * Quotient.out (π γ) * f, (hO.2 _).1 ⟨γ, hγ, ?_⟩, ?_⟩ <;>
  · rw [show f * (f⁻¹ * Quotient.out (π γ) * f) * f⁻¹ = Quotient.out (π γ) by group]
    exact (QuotientGroup.out_eq' _).symm

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
