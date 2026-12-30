import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.SimplePoleFunctions

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem q0_ex (hg : gen k F = 0) (Pi : Place k F) : ∃ f : F, hasOnlySimplePoleAt Pi f := by
  classical
  set D : Dv k F := Finsupp.single Pi 1 with hDdef
  obtain ⟨-, -, hrr, -⟩ := riemannRochTheorem_holds k F D
  have hle := dim_riemannRoch_le_deg_add_one (D := D) (by rw [deg_single]; norm_num)
  rw [deg_single] at hrr hle
  rw [hg] at hrr
  have h2 : 2 ≤ dm k (LL D) := by omega
  by_contra hno
  have hD : ∀ V, V ≠ Pi → D V = 0 := fun V hV => by simp [D, Ne.symm hV]
  have hDPi : D Pi = 1 := by simp [D]
  have hsub : Submodule.span k (LL D) ≤ Submodule.span k {(1 : F)} := by
    rw [Submodule.span_le]
    intro f hf
    rcases hf with rfl | hf
    · exact Submodule.zero_mem _
    · have hreg : ∀ V : Place k F, 0 ≤ ord V f := by
        by_contra hc
        push_neg at hc
        obtain ⟨V, hV⟩ := hc
        have hVP : V = Pi := by
          by_contra hVP
          have := hf V; rw [hD V hVP] at this; omega
        subst hVP
        apply hno
        refine ⟨f, ?_, fun U hU => by have := hf U; rw [hD U hU] at this; omega⟩
        have := hf V; rw [hDPi] at this; omega
      obtain ⟨c, rfl⟩ := const_of_regular hreg
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h3 := Submodule.finrank_mono hsub
  rw [finrank_span_singleton one_ne_zero] at h3
  have : dm k (LL D) = Module.finrank k (Submodule.span k (LL D)) := rfl
  omega

theorem q0_val_mul {V : Place k F} (c : k) {z : F} (hz : V.1.valuation z < 1) :
    V.1.valuation (algebraMap k F c * z) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.1.valuation_le_one ⟨_, V.2.1 c⟩)) hz

theorem q0_t (hg : gen k F = 0) {Pi P0 P1 : Place k F} (h01 : P0 ≠ P1) (h0 : P0 ≠ Pi) (h1 : P1 ≠ Pi) :
    ∃ t : F, hasOnlySimplePoleAt Pi t ∧ P0.1.valuation t < 1 ∧ P1.1.valuation (t - 1) < 1 := by
  obtain ⟨f, hf⟩ := q0_ex hg Pi
  obtain ⟨a0, ha0⟩ := exists_value_thm P0 ((mem_iff_ord P0 f).2 (hf.2 P0 h0))
  obtain ⟨a1, ha1⟩ := exists_value_thm P1 ((mem_iff_ord P1 f).2 (hf.2 P1 h1))
  have hne : a1 - a0 ≠ 0 := fun h => h01 (simplePole_zero_unique (simplePole_sub_const hf a0) ha0 (by rwa [sub_eq_zero.1 h] at ha1))
  refine ⟨algebraMap k F (a1 - a0)⁻¹ * (f - algebraMap k F a0), simplePole_const_mul (simplePole_sub_const hf a0) (inv_ne_zero hne),
    q0_val_mul _ ha0, ?_⟩
  have hc1 : algebraMap k F (a1 - a0)⁻¹ * (algebraMap k F a1 - algebraMap k F a0) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
  have : algebraMap k F (a1 - a0)⁻¹ * (f - algebraMap k F a0) - 1 =
      algebraMap k F (a1 - a0)⁻¹ * (f - algebraMap k F a1) := by linear_combination hc1
  rw [this]
  exact q0_val_mul _ ha1

theorem q0_uniq {Pi P0 P1 : Place k F} (h01 : P0 ≠ P1) {t s : F} (ht : hasOnlySimplePoleAt Pi t) (ht0 : P0.1.valuation t < 1)
    (ht1 : P1.1.valuation (t - 1) < 1) (hs : ∀ V, V ≠ Pi → 0 ≤ ord V s) (hsPi : -1 ≤ ord Pi s)
    (hs0 : P0.1.valuation s < 1) (hs1 : P1.1.valuation (s - 1) < 1) : s = t := by
  have hu0 : P0.1.valuation (s - t) < 1 := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs0 ht0)
  have hu1 : P1.1.valuation (s - t) < 1 := by
    rw [show s - t = (s - 1) - (t - 1) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs1 ht1)
  have hge : ∀ V : Place k F, ∀ n : ℤ, n ≤ ord V s → n ≤ ord V t → s - t = 0 ∨ n ≤ ord V (s - t) :=
    fun V n h1 h2 => by
      rw [sub_eq_add_neg]
      exact ord_add_ge V (Or.inr h1) (Or.inr (by rw [ord_neg]; exact h2))
  by_cases hreg : ∀ V : Place k F, 0 ≤ ord V (s - t)
  · obtain ⟨c, hc⟩ := const_of_regular hreg
    rw [hc] at hu0
    rcases (val_lt_one_iff P0 _).1 hu0 with h | h
    · rw [h] at hc; exact sub_eq_zero.1 hc
    · rw [ord_const] at h; omega
  · exfalso
    push_neg at hreg
    obtain ⟨V, hV⟩ := hreg
    have hne : s - t ≠ 0 := fun h => by rw [h, ord_zero] at hV; omega
    have hVP : V = Pi := by
      by_contra hVP
      rcases hge V 0 (hs V hVP) (ht.2 V hVP) with h | h
      · exact hne h
      · omega
    subst hVP
    have hQ : hasOnlySimplePoleAt V (s - t) := ⟨by
      rcases hge V (-1) hsPi (by rw [ht.1]) with h | h
      · exact absurd h hne
      · omega, fun U hU => (hge U 0 (hs U hU) (ht.2 U hU)).resolve_left hne⟩
    exact h01 (simplePole_zero_unique hQ hu0 hu1)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
