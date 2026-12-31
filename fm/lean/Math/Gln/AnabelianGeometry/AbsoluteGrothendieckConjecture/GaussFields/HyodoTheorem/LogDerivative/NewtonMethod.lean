import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

section Newton

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def ultrametricClosedUnitBallSubring₂ (CC : Type*) [NontriviallyNormedField CC] [IsUltrametricDist CC] : Subring CC where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem norm_add_eq_left_of_norm_lt {x y : CC} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · have h1 : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
      rwa [add_neg_cancel_right] at this
    rw [norm_neg] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

theorem eval_mem_subfield_of_coeff_mem₂ (K : Subfield CC) (Q : Polynomial CC) (hQ : ∀ n, Q.coeff n ∈ K) {z : CC}
    (hz : z ∈ K) : Q.eval z ∈ K := by
  rw [Polynomial.eval_eq_sum_range]
  exact K.sum_mem (fun i _ => K.mul_mem (hQ i) (K.pow_mem hz i))

theorem derivative_coeff_mem_subfield (K : Subfield CC) (Q : Polynomial CC) (hQ : ∀ n, Q.coeff n ∈ K)
    (n : ℕ) : Q.derivative.coeff n ∈ K := by
  rw [Polynomial.coeff_derivative]
  exact K.mul_mem (hQ _) (K.add_mem (natCast_mem K n) K.one_mem)

theorem taylor_remainder_unitBall_poly (P : Polynomial CC) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) {a h : CC} (ha : ‖a‖ ≤ 1)
    (hh : ‖h‖ ≤ 1) :
    ‖P.eval (a + h) - P.eval a - P.derivative.eval a * h‖ ≤ ‖h‖ ^ 2 ∧
      ‖P.derivative.eval (a + h) - P.derivative.eval a‖ ≤ ‖h‖ ∧
      ‖P.eval a‖ ≤ 1 ∧ ‖P.derivative.eval a‖ ≤ 1 := by
  classical
  have hc : (↑P.coeffs : Set CC) ⊆ ultrametricClosedUnitBallSubring₂ CC := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hP n
  set P₀ := P.toSubring (ultrametricClosedUnitBallSubring₂ CC) hc
  have hmap : P₀.map (ultrametricClosedUnitBallSubring₂ CC).subtype = P := Polynomial.map_toSubring _ _ hc
  let a₀ : ultrametricClosedUnitBallSubring₂ CC := ⟨a, ha⟩
  let h₀ : ultrametricClosedUnitBallSubring₂ CC := ⟨h, hh⟩
  have hev : ∀ (Q : Polynomial (ultrametricClosedUnitBallSubring₂ CC)) (z : ultrametricClosedUnitBallSubring₂ CC),
      (Q.map (ultrametricClosedUnitBallSubring₂ CC).subtype).eval (z : CC) = ((Q.eval z : ultrametricClosedUnitBallSubring₂ CC) : CC) := by
    intro Q z
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (ultrametricClosedUnitBallSubring₂ CC).subtype z
  have hea : ∀ Q : Polynomial (ultrametricClosedUnitBallSubring₂ CC),
      (Q.map (ultrametricClosedUnitBallSubring₂ CC).subtype).eval a = ((Q.eval a₀ : ultrametricClosedUnitBallSubring₂ CC) : CC) :=
    fun Q => hev Q a₀
  have heah : ∀ Q : Polynomial (ultrametricClosedUnitBallSubring₂ CC),
      (Q.map (ultrametricClosedUnitBallSubring₂ CC).subtype).eval (a + h) = ((Q.eval (a₀ + h₀) : ultrametricClosedUnitBallSubring₂ CC) : CC) :=
    fun Q => hev Q (a₀ + h₀)
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P₀ a₀ h₀
  obtain ⟨z, hz⟩ := Polynomial.evalSubFactor (Polynomial.derivative P₀) (a₀ + h₀) a₀
  have hder : P.derivative = (Polynomial.derivative P₀).map (ultrametricClosedUnitBallSubring₂ CC).subtype := by
    rw [← hmap, Polynomial.derivative_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : P.eval (a + h) - P.eval a - P.derivative.eval a * h = (k : CC) * h ^ 2 := by
      rw [hder, ← hmap, heah, hea, hea, hk]
      push_cast
      ring
    rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) k.2
  · have e : P.derivative.eval (a + h) - P.derivative.eval a = (z : CC) * h := by
      rw [hder, heah, hea]
      have hz' := congrArg (fun w : ultrametricClosedUnitBallSubring₂ CC => (w : CC)) hz
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, AddMemClass.coe_add] at hz'
      rw [hz']
      show (z : CC) * ((a + h) - a) = z * h
      ring
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) z.2
  · rw [← hmap, hea]; exact (P₀.eval a₀).2
  · rw [hder, hea]; exact ((Polynomial.derivative P₀).eval a₀).2

variable [CompleteSpace CC]

theorem exists_root_newton_of_norm_lt_sq (P : Polynomial CC) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) (a : CC) (ha : ‖a‖ ≤ 1)
    (hlt : ‖P.eval a‖ < ‖P.derivative.eval a‖ ^ 2) (K : Subfield CC) (hK : ∀ n, P.coeff n ∈ K)
    (haK : a ∈ K) :
    ∃ r : CC, P.eval r = 0 ∧ ‖r - a‖ ≤ ‖P.eval a‖ / ‖P.derivative.eval a‖ ∧
      r ∈ closure (K : Set CC) := by
  set c := ‖P.eval a‖ with hcdef
  set d := ‖P.derivative.eval a‖ with hddef
  have hc0 : 0 ≤ c := norm_nonneg _
  have hd0 : 0 < d := by
    rcases (norm_nonneg (P.derivative.eval a)).lt_or_eq with h | h
    · exact h
    · rw [← hddef] at h; rw [← h] at hlt; simp at hlt; linarith
  have hd1 : d ≤ 1 := (taylor_remainder_unitBall_poly P hP ha (by simp : ‖(0 : CC)‖ ≤ 1)).2.2.2
  set t := c / d ^ 2 with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [htdef, div_lt_one (by positivity)]; exact hlt
  let N : CC → CC := fun z => z - P.eval z / P.derivative.eval z
  let s : ℕ → CC := fun n => N^[n] a
  have hs : ∀ n, s (n + 1) = s n - P.eval (s n) / P.derivative.eval (s n) := fun n => by
    show N^[n + 1] a = _
    rw [Function.iterate_succ_apply']
  have inv : ∀ n, ‖s n‖ ≤ 1 ∧ ‖P.derivative.eval (s n)‖ = d ∧ ‖P.eval (s n)‖ ≤ c * t ^ n ∧
      ‖s n - a‖ ≤ c / d ∧ s n ∈ K := by
    intro n
    induction n with
    | zero =>
      have hs0 : s 0 = a := rfl
      rw [hs0]
      exact ⟨ha, rfl, by rw [pow_zero, mul_one], by rw [sub_self, norm_zero]; positivity, haK⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      set z := s n
      set hstep := -(P.eval z / P.derivative.eval z) with hhdef
      have hdz : P.derivative.eval z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h2; linarith
      have hnh : ‖hstep‖ = ‖P.eval z‖ / d := by rw [hhdef, norm_neg, norm_div, h2]
      have hPz : ‖P.eval z‖ ≤ c := h3.trans (mul_le_of_le_one_right hc0 (pow_le_one₀ ht0 ht1.le))
      have hhc : ‖hstep‖ ≤ c / d := by rw [hnh]; exact div_le_div_of_nonneg_right hPz hd0.le
      have hcd : c / d < d := by
        rw [div_lt_iff₀ hd0]; nlinarith
      have hh1 : ‖hstep‖ ≤ 1 := hhc.trans (hcd.le.trans hd1)
      have hsn : s (n + 1) = z + hstep := by rw [hs, hhdef, sub_eq_add_neg]
      obtain ⟨T1, T2, -, -⟩ := taylor_remainder_unitBall_poly P hP h1 hh1
      have hlin : P.eval z + P.derivative.eval z * hstep = 0 := by
        rw [hhdef, mul_neg, mul_comm, div_mul_cancel₀ (P.eval z) hdz, add_neg_cancel]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsn]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hh1)
      · rw [hsn, ← h2]
        have := norm_add_eq_left_of_norm_lt (x := P.derivative.eval z)
          (y := P.derivative.eval (z + hstep) - P.derivative.eval z)
          (by rw [h2]; exact lt_of_le_of_lt T2 (hhc.trans_lt hcd))
        rwa [add_sub_cancel] at this
      · rw [hsn]
        have e : P.eval (z + hstep) =
            P.eval (z + hstep) - P.eval z - P.derivative.eval z * hstep := by
          linear_combination hlin
        rw [e]
        refine T1.trans ?_
        rw [hnh, div_pow]
        have hsq : ‖P.eval z‖ ^ 2 ≤ ‖P.eval z‖ * c := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hPz (norm_nonneg _)
        calc ‖P.eval z‖ ^ 2 / d ^ 2 ≤ ‖P.eval z‖ * c / d ^ 2 :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = ‖P.eval z‖ * t := by rw [htdef]; ring
          _ ≤ c * t ^ n * t := mul_le_mul_of_nonneg_right h3 ht0
          _ = c * t ^ (n + 1) := by ring
      · rw [hsn, add_sub_right_comm]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h4 hhc)
      · rw [hs]
        exact K.sub_mem h5 (K.div_mem (eval_mem_subfield_of_coeff_mem₂ K P hK h5)
          (eval_mem_subfield_of_coeff_mem₂ K _ (derivative_coeff_mem_subfield K P hK) h5))
  have hinc : ∀ n, dist (s n) (s (n + 1)) ≤ (c / d) * t ^ n := by
    intro n
    rw [dist_eq_norm, hs, sub_sub_cancel, norm_div, (inv n).2.1, div_mul_eq_mul_div, mul_comm c]
    rw [mul_comm (t ^ n) c]
    exact div_le_div_of_nonneg_right (inv n).2.2.1 hd0.le
  have hcs : CauchySeq s := cauchySeq_of_le_geometric t (c / d) ht1 hinc
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcs
  have hPr : Filter.Tendsto (fun n => P.eval (s n)) Filter.atTop (nhds (P.eval r)) :=
    (P.continuous.tendsto r).comp hr
  have hP0 : Filter.Tendsto (fun n => P.eval (s n)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => (inv n).2.2.1)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul c
  refine ⟨r, tendsto_nhds_unique hPr hP0, ?_, ?_⟩
  · have hclosed : IsClosed {z : CC | ‖z - a‖ ≤ c / d} :=
      isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    exact hclosed.mem_of_tendsto hr (Filter.Eventually.of_forall fun n => (inv n).2.2.2.1)
  · exact mem_closure_of_tendsto hr (Filter.Eventually.of_forall fun n => (inv n).2.2.2.2)

end Newton

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
