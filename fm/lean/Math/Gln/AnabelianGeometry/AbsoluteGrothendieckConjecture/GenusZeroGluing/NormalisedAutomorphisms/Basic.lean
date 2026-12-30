import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.AdicPowers

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open Topology
noncomputable section
variable {l : ℕ} [Fact l.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]

theorem scalarAut_continuous (q : ScalarAutGroup l F) : Continuous q.1.1 := q.2.1
theorem scalarAut_actsByScalarOnHoms (q : ScalarAutGroup l F) : ActsByScalarOnHoms l q.1.1 (q.1.2 : ℤ_[l]) := q.2.2

def normalisedAuts (e0 e1 : Multiplicative ℤ_[l] →* F) (lam : F → ℤ_[l]) (he0 : Continuous e0) (he1 : Continuous e1)
    (hl : IsHom l ⊤ lam) : Subgroup (ScalarAutGroup l F) where
  carrier := {q | q.1.1 (e0 (Multiplicative.ofAdd 1)) = e0 (Multiplicative.ofAdd (q.1.2 : ℤ_[l])) ∧
    ∃ g : F, lam g = 0 ∧ q.1.1 (e1 (Multiplicative.ofAdd 1)) = g * e1 (Multiplicative.ofAdd (q.1.2 : ℤ_[l])) * g⁻¹}
  one_mem' := ⟨rfl, 1, isHom_map_one hl, by
    show e1 _ = 1 * e1 (Multiplicative.ofAdd ((1 : ℤ_[l]ˣ) : ℤ_[l])) * 1⁻¹
    rw [Units.val_one]; group⟩
  mul_mem' := fun {a c} ha hc => by
    obtain ⟨ha0, g, hg, ha1⟩ := ha
    obtain ⟨hc0, g', hg', hc1⟩ := hc
    have A0 := aut_padic_power_eq_conj a.1.1 (scalarAut_continuous a) e0 e0 he0 he0 1 (a.1.2 : ℤ_[l]) (by rw [ha0]; group)
    have A1 := aut_padic_power_eq_conj a.1.1 (scalarAut_continuous a) e1 e1 he1 he1 g _ ha1
    refine ⟨?_, a.1.1 g' * g, ?_, ?_⟩
    · show a.1.1 (c.1.1 _) = e0 (Multiplicative.ofAdd ((a.1.2 * c.1.2 : ℤ_[l]ˣ) : ℤ_[l]))
      rw [hc0, A0, Units.val_mul]; group
    · rw [isHom_top_map_mul hl, scalarAut_actsByScalarOnHoms a lam hl, hg, hg']; ring
    · show a.1.1 (c.1.1 _) = _ * e1 (Multiplicative.ofAdd ((a.1.2 * c.1.2 : ℤ_[l]ˣ) : ℤ_[l])) * _
      rw [hc1, map_mul, map_mul, A1, Units.val_mul, map_inv]; group
  inv_mem' := fun {a} ha => by
    obtain ⟨ha0, g, hg, ha1⟩ := ha
    have A0 := aut_padic_power_eq_conj a.1.1 (scalarAut_continuous a) e0 e0 he0 he0 1 (a.1.2 : ℤ_[l]) (by rw [ha0]; group) ((a.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l])
    have A1 := aut_padic_power_eq_conj a.1.1 (scalarAut_continuous a) e1 e1 he1 he1 g _ ha1 ((a.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l])
    rw [Units.mul_inv] at A0 A1
    refine ⟨?_, (a.1.1⁻¹ g)⁻¹, ?_, ?_⟩
    · show a.1.1⁻¹ _ = e0 (Multiplicative.ofAdd ((a.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l]))
      apply a.1.1.injective
      rw [MulAut.apply_inv_self, A0]; group
    · have := scalarAut_actsByScalarOnHoms a⁻¹ lam hl g
      change lam (a.1.1⁻¹ g) = _ at this
      rw [isHom_map_inv₂ hl, this, hg, mul_zero, neg_zero]
    · show a.1.1⁻¹ _ = _ * e1 (Multiplicative.ofAdd ((a.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l])) * _
      apply a.1.1.injective
      simp only [map_mul, map_inv, inv_inv, MulAut.apply_inv_self]
      rw [A1]; group

theorem inner_eq_one_of_normalised {r : ℕ} {b : Fin (r + 2) → F} (hF : Fre l b) [TotallyDisconnectedSpace F]
    (e0 e1 : Multiplicative ℤ_[l] →* F) (he0 : Continuous e0) (he1 : Continuous e1)
    (h01 : e0 (Multiplicative.ofAdd 1) = b 0) (h11 : e1 (Multiplicative.ofAdd 1) = b 1)
    {lam : F → ℤ_[l]} (hl : IsHom l ⊤ lam) (hl0 : lam (b 0) = 1) (hl1 : lam (b 1) = 0)
    (β : MulAut F) (u : ℤ_[l]ˣ) (hsc : ActsByScalarOnHoms l β u) (g0 g w : F) (hg0 : lam g0 = 0) (hg : lam g = 0)
    (hβ1 : β (b 1) = g0 * e1 (Multiplicative.ofAdd (u : ℤ_[l])) * g0⁻¹)
    (hw0 : w * β (b 0) * w⁻¹ = β (b 0))
    (hw1 : w * β (b 1) * w⁻¹ = g * e1 (Multiplicative.ofAdd (u : ℤ_[l])) * g⁻¹) : w = 1 := by
  set E := e1 (Multiplicative.ofAdd (u : ℤ_[l]))
  set w' := β⁻¹ w
  have hw'0 : w' * b 0 = b 0 * w' := by
    apply β.injective
    simp only [map_mul, w', MulAut.apply_inv_self]
    exact mul_inv_eq_iff_eq_mul.mp hw0
  obtain ⟨s, hs⟩ := eq_padic_power_of_commute_basis hF 0 e0 he0 h01 hw'0
  set z := g⁻¹ * w * g0
  have hzE : z * E = E * z := by
    have h1 : z * E * z⁻¹ = E := by
      calc z * E * z⁻¹ = g⁻¹ * (w * (g0 * E * g0⁻¹) * w⁻¹) * g := by simp only [z]; group
        _ = E := by rw [← hβ1, hw1]; group
    exact mul_inv_eq_iff_eq_mul.mp h1
  set y := β⁻¹ g0 * β⁻¹ z * (β⁻¹ g0)⁻¹
  have hy : y * b 1 = b 1 * y := by
    apply β.injective
    simp only [y, map_mul, map_inv, MulAut.apply_inv_self, hβ1]
    calc g0 * z * g0⁻¹ * (g0 * E * g0⁻¹) = g0 * (z * E) * g0⁻¹ := by group
      _ = g0 * (E * z) * g0⁻¹ := by rw [hzE]
      _ = g0 * E * g0⁻¹ * (g0 * z * g0⁻¹) := by group
  obtain ⟨t, ht⟩ := eq_padic_power_of_commute_basis hF 1 e1 he1 h11 hy
  have hly : lam y = 0 := by rw [ht, isHom_one_parameter_linear lam hl e1 he1, h11, hl1, mul_zero]
  have hlz : lam z = 0 := by
    have := hsc lam hl (β⁻¹ z)
    rw [MulAut.apply_inv_self] at this
    rw [this, ← isHom_top_map_conj hl (β⁻¹ g0)]
    change (u : ℤ_[l]) * lam y = 0
    rw [hly, mul_zero]
  have hlw : lam w = 0 := by
    rw [← hlz]; simp only [z]; rw [isHom_top_map_mul hl, isHom_top_map_mul hl, isHom_map_inv₂ hl, hg, hg0]; ring
  have hlw' : lam w = (u : ℤ_[l]) * s := by
    have := hsc lam hl w'
    rw [MulAut.apply_inv_self] at this
    rw [this, hs, isHom_one_parameter_linear lam hl e0 he0, h01, hl0, mul_one]
  rw [hlw] at hlw'
  have hs0 : s = 0 := (Units.mul_right_eq_zero u).mp hlw'.symm
  have : w' = 1 := by rw [hs, hs0, ofAdd_zero, map_one]
  calc w = β w' := by simp only [w', MulAut.apply_inv_self]
    _ = 1 := by rw [this, map_one]

end
end AbsoluteGrothendieck.GenusZeroProLGluing
