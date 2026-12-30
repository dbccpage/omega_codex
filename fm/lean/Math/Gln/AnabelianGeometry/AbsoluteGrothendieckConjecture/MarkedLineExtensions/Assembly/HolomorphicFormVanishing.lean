import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.LogarithmicDerivative

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem as_pole {KK : Type} [Field KK] (j : F →+* KK) {g y : F} (hg : g = 0 ∨ ∀ b : Place k F, 0 ≤ formOrder₂ b g)
    (hy : dx k F y = 1) (O : ValuationSubring KK) (hO : ∀ c : k, j (algebraMap k F c) ∈ O)
    (h : j y ∈ O.nonunits ∨ j y ∉ O) : j g * j y ∈ O.nonunits := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact zero_ne_one hy
  have hjy : j y ≠ 0 := (map_ne_zero j).2 hy0
  by_cases hg0 : g = 0
  · rw [hg0, map_zero, zero_mul]; exact O.nonunits.zero_mem
  have hg1 := hg.resolve_left hg0
  have h1 : j y⁻¹ ∉ O ∨ j y ∉ O := h.imp (fun h => by
    rw [map_inv₀]; exact (O.mem_nonunits_iff_or.1 h).resolve_left hjy) id
  have hne : O.comap j ≠ ⊤ := fun e => by
    rcases h1 with h1 | h1 <;> exact h1 (ValuationSubring.mem_comap.1 (by rw [e]; trivial))
  let b : Place k F := ⟨O.comap j, fun c => ValuationSubring.mem_comap.2 (hO c), hne⟩
  have h2 : ord b y ≠ 0 := fun e => by
    rcases h1 with h1 | h1
    · exact h1 (ValuationSubring.mem_comap.1 ((mem_iff_ord b y⁻¹).2 (by rw [ord_inv, e]; rfl)))
    · exact h1 (ValuationSubring.mem_comap.1 ((mem_iff_ord b y).2 e.ge))
  have h3 := hg1 b
  rw [ordw_eq_ord_add_ordw_one b hg0, formOrder_one_eq_ord_sub_one b h2 hy] at h3
  have h4 : ¬ (g * y)⁻¹ ∈ b.1 := by
    rw [mem_iff_ord, ord_inv, ord_mul b hg0 hy0]; omega
  rw [← map_mul, O.mem_nonunits_iff_or]
  right
  rw [← map_inv₀]
  exact fun h5 => h4 (ValuationSubring.mem_comap.2 h5)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
