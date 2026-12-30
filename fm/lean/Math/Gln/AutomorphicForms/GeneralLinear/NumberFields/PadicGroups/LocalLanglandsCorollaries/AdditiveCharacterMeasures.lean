import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal

noncomputable section
namespace GeneralLinearForms.LocalBijection.CharacterLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ μ' : Measure F} {ψ ψ' : AddChar F ℂ} {δ δ' : Fˣ}

theorem on_ball (H : WeightedShifting.IsSelfDual μ ψ δ) (h : IsLocallyConstant ψ') {B : ℝ} (hB : 0 ≤ B) : ∃ b, ∀ a, ‖a‖ ≤ B → ψ' a = ψ (b * a) := by
  obtain ⟨ν, hν⟩ := WeightedShifting.TestFunctionsFourierInversion.expand H ψ' B h
  let U : AddSubmonoid F := ⟨⟨{a | ‖a‖ ≤ B}, fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)⟩, by simpa using hB⟩
  let res (χ : AddChar F ℂ) : Multiplicative U →* ℂ := (χ.compAddMonoidHom U.subtype).toMonoidHom
  by_contra! hn
  refine (linearIndependent_monoidHom (Multiplicative U) ℂ).notMem_span_image (s := Set.range fun b => res (ψ.mulShift b)) (x := res ψ') ?_ ?_
  · rintro ⟨b, e⟩
    obtain ⟨a, ha, k⟩ := hn b
    exact k (DFunLike.congr_fun e (.ofAdd ⟨a, ha⟩)).symm
  · have : (res ψ' : Multiplicative U → ℂ) = ∑ b ∈ ν.support, ν b • (res (ψ.mulShift b) : Multiplicative U → ℂ) := funext fun a => by
      rw [Finset.sum_apply]
      exact (hν _ a.toAdd.2).trans (Finset.sum_congr rfl fun b _ => congrArg (fun x => ν b * ψ x) (mul_comm _ b))
    rw [this]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨b, rfl⟩, rfl⟩)

theorem exists_shift (H : WeightedShifting.IsSelfDual μ ψ δ) (H' : WeightedShifting.IsSelfDual μ' ψ' δ') : ∃ c : Fˣ, ψ' = ψ.mulShift c.val := by
  let S (k : ℕ) : Set F := {b | ∀ a, ‖a‖ ≤ ‖δ'.val‖ + k → ψ' a = ψ (b * a)}
  have cl k : IsClosed (S k) := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq continuous_const (H.continuous.comp (by fun_prop))
  have d0 := norm_pos_iff.2 δ'.ne_zero
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (fun k b h a ha => h a (ha.trans (by push_cast; linarith)))
    (fun k => on_ball H H'.locallyConstant (by positivity)) ((isCompact_closedBall (0 : F) (‖δ.val‖ / ‖δ'.val‖)).of_isClosed_subset (cl 0) fun b h => by
      rw [mem_closedBall_zero_iff, le_div_iff₀ d0, ← norm_mul]
      refine (H.ker _).1 fun x hx => ?_
      rw [mul_left_comm, ← h _ (by rw [norm_mul]; push_cast; nlinarith), (H'.ker _).2 le_rfl x hx]) cl
  have e a : ψ' a = ψ (b * a) := (exists_nat_ge ‖a‖).elim fun k hk => Set.mem_iInter.1 hb k a (by linarith)
  obtain ⟨x, hx⟩ := H'.exists_ne
  exact ⟨.mk0 b fun h => hx (by simp [e, h]), AddChar.ext _ _ e⟩

omit [IsUltrametricDist F] in
theorem measure_eq {c : Fˣ} (H : WeightedShifting.IsSelfDual μ ψ δ) (H' : WeightedShifting.IsSelfDual μ' (ψ.mulShift c.val) δ') : ∃ r : ℝ≥0, (r : ℝ) = √‖c.val‖ ∧ μ' = r • μ := by
  have d0 := norm_pos_iff.2 δ'.ne_zero
  have c0 := norm_pos_iff.2 c.ne_zero
  have d : ‖δ.val‖ = ‖c.val‖ * ‖δ'.val‖ := by
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' c0, ← norm_div]
      refine (H'.ker _).1 fun x hx => ?_
      rw [AddChar.mulShift_apply, mul_left_comm, mul_div_cancel₀ _ c.ne_zero, (H.ker _).2 le_rfl x hx]
    · rw [← norm_mul]
      refine (H.ker _).1 fun x hx => ?_
      rw [mul_left_comm]
      exact (H'.ker _).2 le_rfl x hx
  have := H.haar
  have := H'.haar
  have e := Measure.isAddLeftInvariant_eq_smul μ' μ
  refine ⟨_, ?_, e⟩
  have b := H'.ball 1
  rw [e, measureReal_nnreal_smul_apply, H.ball, d, Real.sqrt_mul c0.le] at b
  have := Real.sqrt_pos.2 d0
  have := Real.sqrt_pos.2 c0
  simp only [Units.val_one, norm_one] at b
  field_simp at b
  exact b
end

theorem pi_smul {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (r : ℝ≥0) (j : ℕ) : (Measure.pi fun _ : Fin j => r • μ) = r ^ j • Measure.pi fun _ : Fin j => μ := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]
theorem matrixMeasure_smul {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (r : ℝ≥0) (j m : ℕ) : muM (r • μ) j m = r ^ (m * j) • muM μ j m := by
  rw [muM, pi_smul, pi_smul, pow_mul]; rfl

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}
variable (v) in
def Mono (u : ℂ → ℂ) : Prop := ∃ a ≠ (0 : ℂ), ∃ k : ℤ, ∀ s, u s = a * qs v s ^ k
theorem residueCardPow_ne_zero (s : ℂ) : qs v s ≠ 0 := fun h => Cell.q0 ((cpow_eq_zero_iff _ _).1 h).1
theorem Mono.mem {u} (h : Mono v u) : u ∈ laurent v := by
  obtain ⟨a, -, k, e⟩ := h
  rw [funext e]
  exact (laurent v).smul_mem a (Submodule.subset_span ⟨k, rfl⟩)
theorem Mono.ne {u} (h : Mono v u) (s) : u s ≠ 0 := by
  obtain ⟨a, a0, k, e⟩ := h
  exact e s ▸ mul_ne_zero a0 (zpow_ne_zero _ (residueCardPow_ne_zero s))
theorem Mono.inv {u} (h : Mono v u) : Mono v u⁻¹ := by
  obtain ⟨a, a0, k, e⟩ := h
  exact ⟨a⁻¹, inv_ne_zero a0, -k, fun s => by rw [Pi.inv_apply, e, mul_inv, _root_.zpow_neg]⟩
theorem mono_shift {a : ℂ} (h : a ≠ 0) (z : ℂ) (k : ℤ) : Mono v fun s => a * qs v (s - z) ^ k := ⟨a * qs v (-z) ^ k, mul_ne_zero h (zpow_ne_zero _ (residueCardPow_ne_zero _)), k, fun s => by
  beta_reduce
  rw [mul_assoc, ← mul_zpow, qs, qs, qs, ← cpow_add _ _ Cell.q0]; congr 3; ring⟩
theorem mono_abs {a : ℂ} (h : a ≠ 0) (z : ℂ) (c : (kv v)ˣ) : Mono v fun s => a * exp ((s - z) * Real.log ‖c.val‖) := by
  obtain ⟨J, hJ⟩ := norm_zpow c
  convert mono_shift (v := v) h z (-J) using 3 with s
  rw [hJ, qs, cpow_def_of_ne_zero Cell.q0, ← Complex.exp_int_mul, Real.log_zpow, ← Complex.ofReal_log (zero_lt_one.trans one_lt_q).le]
  congr 1
  push_cast; ring
variable [AdeleTopologyProperties K]
theorem Mono.mul_mem {u F} (h : Mono v u) (hF : F ∈ laurent v) : u * F ∈ laurent v := (s_laurent K v).mul _ h.mem _ hF
theorem Mono.span {u} (h : Mono v u) {S S' : Set (ℂ → ℂ)} (e : Submodule.span ℂ S = laurent v) (a : ∀ F ∈ S', F ∈ laurent v) (b : ∀ F ∈ S, u * F ∈ S') : Submodule.span ℂ S' = laurent v := by
  refine le_antisymm (Submodule.span_le.2 a) fun G hG => ?_
  have k : Submodule.span ℂ S ≤ (Submodule.span ℂ S').comap (LinearMap.mulLeft ℂ u) := Submodule.span_le.2 fun F hF => Submodule.subset_span (b F hF)
  have := k (e ▸ h.inv.mul_mem hG)
  rwa [Submodule.mem_comap, LinearMap.mulLeft_apply, show u * (u⁻¹ * G) = G from funext fun s => mul_inv_cancel_left₀ (h.ne s) _] at this

omit [AdeleTopologyProperties K] in
theorem isDet_mul {s s' : ℕ → ℂ} {d d' : ℂ} (h : s 0 = n) (h' : s' 0 = m) : BijectionDeterminantsTwists.IsDet s d → BijectionDeterminantsTwists.IsDet s' d' → BijectionDeterminantsTwists.IsDet (s * s') (d ^ m * d' ^ n) := by
  rintro ⟨β, a, rfl⟩ b
  obtain rfl : s = fun j => (β.map (· ^ j)).sum := funext fun j => (a j).symm
  obtain rfl : β.card = n := by simpa using h
  clear a h
  induction β using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons x β ih =>
    convert (b.mul x h').add ih using 1
    · funext j; simp [add_mul]
    · simp; ring

end GeneralLinearForms.LocalBijection.CharacterLc
