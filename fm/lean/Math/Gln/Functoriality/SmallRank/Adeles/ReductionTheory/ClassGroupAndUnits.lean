import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
theorem int_of {x : F} (hx : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    have := (mem_int_iff _).2 (hx v)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
theorem approx (t : (v : Pl F) → Fv F v) (h0 : ∀ v, t v ≠ 0) (h1 : ∀ᶠ v in cofinite, ‖t v‖ = 1) (v0 : Pl F) :
    ∃ z : F, (∀ v, ‖toV v z * t v‖ ≤ 1) ∧ ‖toV v0 z * t v0‖ = 1 := by
  classical
  let T : Finset (Pl F) := insert v0 (Filter.eventually_cofinite.1 h1).toFinset
  have s0 : 0 ≤ ∑ v ∈ T, ‖t v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨z, z1, z2⟩ := IteratedFiniteDifferences.strong_approx (fun v => (t v)⁻¹) (h1.mono fun v e => by simp [e]) T
    (ε := (1 + ∑ v ∈ T, ‖t v‖)⁻¹) (by positivity)
  have k : ∀ v ∈ T, ‖toV v z * t v‖ = 1 := fun v hv => by
    have a : ‖-(((t v)⁻¹ - toV v z) * t v)‖ < ‖(1 : Fv F v)‖ := by
      rw [norm_neg, norm_mul, norm_one]
      refine (mul_le_mul (z1 v hv) (Finset.single_le_sum (f := fun v => ‖t v‖) (fun _ _ => norm_nonneg _) hv)
        (norm_nonneg _) (by positivity)).trans_lt ?_
      rw [inv_mul_lt_iff₀ (by positivity)]; linarith
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm a.ne
    rw [max_eq_right a.le, norm_one] at this
    rw [← this]; congr 1; field_simp [h0 v]; ring
  refine ⟨z, fun v => ?_, k _ (Finset.mem_insert_self _ _)⟩
  by_cases hv : v ∈ T
  · exact (k v hv).le
  · have e : ‖t v‖ = 1 := by
      by_contra e; exact hv (Finset.mem_insert_of_mem (by simpa using e))
    rw [norm_mul, e, mul_one, ← sub_sub_cancel (t v)⁻¹ (toV v z)]
    exact norm_sub_le_of_le_local (by simp [e]) (z2 v hv)
theorem fin_part : ∃ j : 𝓞 F, j ≠ 0 ∧ ∀ t : (v : Pl F) → Fv F v, (∀ v, t v ≠ 0) → (∀ᶠ v in cofinite, ‖t v‖ = 1) →
    ∃ q : F, q ≠ 0 ∧ ∀ v, ‖toV v q * t v‖ ≤ 1 ∧ ‖toV v (j : F)‖ ≤ ‖toV v q * t v‖ := by
  classical
  choose J hJ using ClassGroup.mk0_surjective (R := 𝓞 F)
  choose j j1 j2 using fun c => Submodule.exists_mem_ne_zero_of_ne_bot (mem_nonZeroDivisors_iff_ne_zero.1 (J c).2)
  refine ⟨∏ c, j c, Finset.prod_ne_zero_iff.2 fun c _ => j2 c, fun t h0 h1 => ?_⟩
  obtain ⟨v0⟩ : Nonempty (Pl F) := inferInstance
  obtain ⟨r, r1, r2⟩ := approx (fun v => (t v)⁻¹) (fun v => inv_ne_zero (h0 v)) (h1.mono fun v e => by simp [e]) v0
  have r0 : r ≠ 0 := fun e => by simp [e] at r2
  let t' : (v : Pl F) → Fv F v := fun v => (toV v r * (t v)⁻¹)⁻¹
  have t0 : ∀ v, t' v ≠ 0 := fun v => inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 r0) (inv_ne_zero (h0 v)))
  have t1 : ∀ v, 1 ≤ ‖t' v‖ := fun v => by
    rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 (mul_ne_zero ((_root_.map_ne_zero _).2 r0) (inv_ne_zero (h0 v))))).2 (r1 v)
  have t2 : ∀ᶠ v in cofinite, ‖t' v‖ = 1 := by
    have a := (algebraMap F (FiniteAdeleRing (𝓞 F) F) r).2
    have b := (algebraMap F (FiniteAdeleRing (𝓞 F) F) r⁻¹).2
    filter_upwards [a, b, h1] with v a b c
    have a : ‖toV v r‖ ≤ 1 := (mem_int_iff _).1 a
    have b : ‖toV v r⁻¹‖ ≤ 1 := (mem_int_iff _).1 b
    rw [map_inv₀, norm_inv] at b
    have := le_antisymm a ((inv_le_one₀ (norm_pos_iff.2 ((_root_.map_ne_zero _).2 r0))).1 b)
    simp [t', this, c]
  let I : Ideal (𝓞 F) :=
    { carrier := {x | ∀ v, ‖toV v (x : F) * t' v‖ ≤ 1}
      zero_mem' := fun v => by simp
      add_mem' := fun {a b} ha hb v => by
        rw [show ((a + b : 𝓞 F) : F) = a + b from rfl, map_add, add_mul]; exact norm_add_le_of_le_local (ha v) (hb v)
      smul_mem' := fun c a ha v => by
        rw [show ((c • a : 𝓞 F) : F) = c * a from rfl, map_mul, mul_assoc, norm_mul]
        exact mul_le_one₀ (norm_toCompletion_integer_le_one c) (norm_nonneg _) (ha v) }
  have hz : ∀ v, ∃ z ∈ I, ‖toV v (z : F) * t' v‖ = 1 := fun v => by
    obtain ⟨z, z1, z2⟩ := approx t' t0 t2 v
    obtain ⟨a, rfl⟩ := int_of (x := z) fun v => by
      have := z1 v
      rw [norm_mul] at this
      exact (le_mul_of_one_le_right (norm_nonneg _) (t1 v)).trans this
    exact ⟨a, z1, z2⟩
  have I0 : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 fun e => by
    obtain ⟨z, z1, z2⟩ := hz v0
    rw [e] at z1
    simp [(Submodule.mem_bot _).1 z1] at z2
  set c := ClassGroup.mk0 ⟨I, I0⟩
  obtain ⟨x, y, x0, y0, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (hJ c).symm
  obtain ⟨i, i1, i2⟩ := Ideal.mem_span_singleton_mul.1 (e ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) (j1 c))
  have i0 : i ≠ 0 := fun e => mul_ne_zero y0 (j2 c) (by rw [← i2, e, mul_zero])
  have ee : ∀ v, toV v ((i : F) / r) * t v = toV v (i : F) * t' v := fun v => by
    simp only [t', map_div₀, mul_inv, inv_inv]; ring
  refine ⟨i / r, div_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 i0) r0, fun v => ⟨ee v ▸ i1 v, ?_⟩⟩
  obtain ⟨z, z1, z2⟩ := hz v
  obtain ⟨m, -, m2⟩ := Ideal.mem_span_singleton_mul.1 (e ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) z1)
  have e3 : z * j c = i * m := mul_left_cancel₀ x0 (by rw [← mul_assoc, ← m2, ← mul_assoc, i2]; ring)
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem j (Finset.mem_univ c)
  generalize ∏ c, j c = jj at hd ⊢
  have e5 : z * jj = i * (m * d) := by rw [hd, ← mul_assoc, e3, mul_assoc]
  generalize m * d = md at e5
  have e6 : toV v (z : F) * toV v (jj : F) = toV v (i : F) * toV v (md : F) := by
    have := congrArg ((toV v).comp (algebraMap (𝓞 F) F)) e5
    rw [map_mul, map_mul] at this
    exact this
  have e4 : toV v (z : F) * t' v * toV v (jj : F) = toV v (i : F) * t' v * toV v (md : F) := by
    linear_combination t' v * e6
  have : ‖toV v (jj : F)‖ = ‖toV v (i : F) * t' v‖ * ‖toV v (md : F)‖ := by
    rw [← norm_mul, ← e4, norm_mul, z2, one_mul]
  rw [this, ee]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_toCompletion_integer_le_one _)
open NumberField.Units NumberField.Units.dirichletUnitTheorem in
theorem unit_part [IsTotallyReal F] : ∃ R : ℝ, ∀ y : InfinitePlace F → ℝ, ∃ (u : (𝓞 F)ˣ) (τ : ℝ),
    ∀ w : InfinitePlace F, |Real.log (w ((u : 𝓞 F) : F)) + y w - τ| ≤ R := by
  classical
  obtain ⟨R, hR, h⟩ := CellEstimates.dir_lattice (F := F)
  refine ⟨R + Fintype.card {w : InfinitePlace F // w ≠ w₀} * R, fun y => ?_⟩
  set τ := (∑ w, y w) / Fintype.card (InfinitePlace F) with hτ
  obtain ⟨u, hu⟩ := h fun w => y w.1 - τ
  refine ⟨u, τ, ?_⟩
  set f : InfinitePlace F → ℝ := fun w => Real.log (w ((u : 𝓞 F) : F)) + y w - τ with hf
  have h1 : ∀ w : {w : InfinitePlace F // w ≠ w₀}, |f w.1| ≤ R := by
    intro w
    have := (norm_le_pi_norm _ w).trans hu
    rw [Pi.add_apply, logEmbedding_component, IsTotallyReal.mult_eq, Real.norm_eq_abs] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [hf, Nat.cast_one, one_mul]
    change _ = _ + Real.log (w.1 ((u : 𝓞 F) : F))
    ring
  have h2 : ∑ w, f w = 0 := by
    have := sum_mult_mul_log u
    simp only [IsTotallyReal.mult_eq, Nat.cast_one, one_mul] at this
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ∑ w : InfinitePlace F, Real.log (w ((u : 𝓞 F) : F)) = 0 from this, hτ]
    field_simp
    ring
  intro w
  change |f w| ≤ _
  by_cases hw : w = w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h2
    have : f w₀ = -∑ w : {w : InfinitePlace F // w ≠ w₀}, f w.1 := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ R fun w _ => h1 w).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    linarith
  · have := h1 ⟨w, hw⟩
    have h3 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace F // w ≠ w₀} * R := by positivity
    linarith
end LocalHarmonicAnalysis.Red
