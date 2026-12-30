import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GeometricIntegral.Shells

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

def ShiftedNormBall (v : Pl k) (m : ℤ) (i : ℕ) : Set (kv v) := {x | ‖x‖ ≤ q v ^ (m + i)}

theorem monotone_Bl (hq : 2 ≤ q v) (m : ℤ) : Monotone (ShiftedNormBall v m) := fun i j hij x hx =>
  le_trans hx (zpow_le_zpow_right₀ (by linarith : (1 : ℝ) ≤ q v) (by omega))

theorem measurableSet_shiftedNormBall (m : ℤ) (i : ℕ) : MeasurableSet (ShiftedNormBall v m i) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

theorem iUnion_Bl_eq_univ (hq : 2 ≤ q v) (m : ℤ) : ⋃ i, ShiftedNormBall v m i = Set.univ := by
  have hq0 : 0 < q v := by linarith
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (‖x‖ / q v ^ m) (by linarith : 1 < q v)
  refine ⟨i, ?_⟩
  show ‖x‖ ≤ q v ^ (m + i)
  rw [zpow_add₀ hq0.ne', zpow_natCast]
  rw [div_lt_iff₀ (zpow_pos hq0 m)] at hi
  linarith

def tt (v : Pl k) (m : ℤ) (i : ℕ) : ℝ := Nat.casesOn i (q v ^ m) fun j => q v ^ (m + j + 1) - q v ^ (m + j)
def cc (A B Y : ℂ) (i : ℕ) : ℂ := Nat.casesOn i A fun j => B * Y ^ (j + 1)

theorem tt_succ (hq : 2 ≤ q v) (m : ℤ) (j : ℕ) : tt v m (j + 1) = q v ^ m * (1 - (q v)⁻¹) * q v * q v ^ j := by
  have hq0 : q v ≠ 0 := by linarith
  show q v ^ (m + j + 1) - q v ^ (m + j) = _
  rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_one]
  field_simp

theorem core (hq : 2 ≤ q v) (h1 : normalizedLocalHaarMeasure v {x | ‖x‖ ≤ 1} = 1) (hc : MeasureScalingHypothesis v) (f : kv v → ℂ) (Y : ℂ) (hY : ‖q v * Y‖ < 1)
    (A B : ℂ) (m : ℤ) (hA : ∀ y, ‖y‖ ≤ q v ^ m → f y = A)
    (hB : ∀ (y : (kv v)ˣ) (j : ℕ), od y.val = -(m + j + 1) → f y.val = B * Y ^ (j + 1)) :
    Integrable f (normalizedLocalHaarMeasure v) ∧
      ∫ y, f y ∂normalizedLocalHaarMeasure v = (q v : ℂ) ^ m * (A + B * (1 - (q v : ℂ)⁻¹) * (q v * Y / (1 - q v * Y))) := by
  have hq0 : 0 < q v := by linarith
  have hmono := monotone_Bl hq m
  have hsucc : ∀ j : ℕ, disjointed (ShiftedNormBall v m) (j + 1) = ShiftedNormBall v m (j + 1) \ ShiftedNormBall v m j := fun j => hmono.disjointed_succ (not_isMax j)
  have ht : ∀ i, 0 ≤ tt v m i := by
    rintro (_ | j)
    · exact (zpow_pos hq0 m).le
    · exact sub_nonneg.2 (zpow_le_zpow_right₀ (by linarith) (by omega))
  have hμ : ∀ i, normalizedLocalHaarMeasure v (disjointed (ShiftedNormBall v m) i) = ENNReal.ofReal (tt v m i) := by
    rintro (_ | j)
    · rw [disjointed_zero]; show normalizedLocalHaarMeasure v {x | ‖x‖ ≤ q v ^ (m + (0 : ℕ))} = ENNReal.ofReal (q v ^ m)
      rw [ball hq h1 hc]; simp
    · rw [hsucc, measure_sdiff (hmono (Nat.le_succ j)) (measurableSet_shiftedNormBall m j).nullMeasurableSet]
      · show normalizedLocalHaarMeasure v {x | ‖x‖ ≤ q v ^ (m + (j + 1 : ℕ))} - normalizedLocalHaarMeasure v {x | ‖x‖ ≤ q v ^ (m + j)} = ENNReal.ofReal (q v ^ (m + j + 1) - q v ^ (m + j))
        rw [ball hq h1 hc, ball hq h1 hc, ENNReal.ofReal_sub _ (zpow_pos hq0 _).le]
        push_cast; rw [add_assoc]
      · show normalizedLocalHaarMeasure v {x | ‖x‖ ≤ q v ^ (m + j)} ≠ ⊤
        rw [ball hq h1 hc]; exact ENNReal.ofReal_ne_top
  have hf : ∀ i, ∀ x ∈ disjointed (ShiftedNormBall v m) i, f x = cc A B Y i := by
    rintro (_ | j) x hx
    · rw [disjointed_zero] at hx
      exact hA x (by simpa [ShiftedNormBall] using hx)
    · rw [hsucc] at hx
      obtain ⟨y, rfl, hy⟩ := exists_unit_od_eq_of_mem_shell hq hc (m + j) x (by have := hx.1; simp only [ShiftedNormBall] at this; push_cast at this; rw [← add_assoc] at this; exact this) hx.2
      exact hB y j hy
  have hs : Summable fun i => ‖cc A B Y i‖ * tt v m i := by
    rw [← summable_nat_add_iff 1]
    have : (fun j : ℕ => ‖cc A B Y (j + 1)‖ * tt v m (j + 1)) =
        fun j : ℕ => (‖B‖ * ‖Y‖ * (q v ^ m * (1 - (q v)⁻¹) * q v)) * ‖q v * Y‖ ^ j := by
      funext j
      rw [tt_succ hq]; show ‖B * Y ^ (j + 1)‖ * _ = _
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hY).mul_left _
  obtain ⟨hi, hS⟩ := pure_sum (normalizedLocalHaarMeasure v) (disjointed (ShiftedNormBall v m)) (fun i => .disjointed (measurableSet_shiftedNormBall m) i)
    (disjoint_disjointed _) (by rw [iUnion_disjointed, iUnion_Bl_eq_univ hq]) (tt v m) ht hμ (cc A B Y) f hf hs
  refine ⟨hi, hS.unique ?_⟩
  have hg := (hasSum_geometric_of_norm_lt_one hY).mul_left (B * Y * ((q v : ℂ) ^ m * (1 - (q v : ℂ)⁻¹) * q v))
  have e : (fun j : ℕ => cc A B Y (j + 1) * (tt v m (j + 1) : ℝ)) =
      fun j : ℕ => B * Y * ((q v : ℂ) ^ m * (1 - (q v : ℂ)⁻¹) * q v) * (q v * Y) ^ j := by
    funext j
    rw [tt_succ hq]; show B * Y ^ (j + 1) * _ = _
    push_cast; ring
  rw [← e] at hg
  replace hg := (hasSum_nat_add_iff (f := fun i => cc A B Y i * (tt v m i : ℝ)) 1).1 hg
  have hv : (q v : ℂ) ^ m * (A + B * (1 - (q v : ℂ)⁻¹) * (q v * Y / (1 - q v * Y))) =
      B * Y * ((q v : ℂ) ^ m * (1 - (q v : ℂ)⁻¹) * q v) * (1 - q v * Y)⁻¹ +
        ∑ i ∈ Finset.range 1, cc A B Y i * (tt v m i : ℝ) := by
    rw [Finset.sum_range_one]
    show _ = _ + A * ((q v ^ m : ℝ) : ℂ)
    push_cast; ring
  rw [hv]; exact hg

end GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
