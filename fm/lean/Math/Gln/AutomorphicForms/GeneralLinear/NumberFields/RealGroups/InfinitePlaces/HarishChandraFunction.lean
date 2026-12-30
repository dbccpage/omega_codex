import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraFunctionLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Pointwise

namespace GeneralLinearForms.Link.A.Theta
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi

open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR GeneralLinearForms.Main.Top in
theorem lf : ∃ Kp : ∀ n, Subgroup (GL (Fin n) ℂ), (∀ n o, o ∈ Kp n ↔ IsUnitaryGL o) ∧ LF (Measure.addHaar : Measure ℂ) (dd ℂ) Kp := by
  have h1 := archimedean_rankin_selberg_iwasawa
  let Kp : ∀ n, Subgroup (GL (Fin n) ℂ) := fun n =>
    { carrier := {o | IsUnitaryGL o}
      one_mem' := (h1 ℂ n).2.1
      mul_mem' := fun a b => ((h1 ℂ n).2.2.1 _ a).2.2.2 _ b
      inv_mem' := fun a => ((h1 ℂ n).2.2.1 _ a).2.2.1 }
  refine ⟨Kp, fun _ _ => Iff.rfl, inferInstance, Module.finrank_pos, measure_singleton 0, s_ArchimedeanWhittakerIntegrals_St_sc ℂ _ inferInstance, ⟨2, by simp⟩, fun n => ?_,
    fun n => ⟨(h1 ℂ n).1, fun κ hκ => ⟨((h1 ℂ n).2.2.1 κ hκ).1, ((h1 ℂ n).2.2.1 κ hκ).2.1⟩⟩, fun n => (h1 ℂ n).2.2.2.1, fun n g => ?_, fun n σ g hg => ?_,
    fun n κ hκ => unitary_blockEmbedding_succ κ hκ⟩
  · obtain ⟨a, -, b, c⟩ := s_ArchimedeanRankinSelberg_St_lin ℂ Measure.addHaar inferInstance n n
    exact ⟨a, b, c⟩
  · obtain ⟨x, x', a, b, c⟩ := car g
    exact ⟨x, a, x', b, c⟩
  · show g.val * g.valᴴ = 1
    rw [hg, conjTranspose_permMatrix, ← permMatrix_mul]
    simp

end GeneralLinearForms.Link.A.Theta

namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.Main.Top Theta

theorem s_theta : St_theta := by
  intro m
  obtain ⟨Kp, hK, L⟩ := lf
  obtain ⟨Ξ, h1, h2, h3, h4⟩ := xi' reductionTheory_matrix_holds s_GodementJacquet_St_nu L m
  have z0 : ∀ g : GL (Fin (m + 1)) ℂ, 0 < AdaptedFunctions.sz g := fun g => one_pos.trans_le (sz1 g)
  refine ⟨Ξ, h1, h2, fun ε e0 e1 => ⟨fun ν Ω hν hΩ => ?_, ?_⟩⟩
  · obtain ⟨C, C0, hC⟩ := h4 ν Ω hν hΩ
    obtain ⟨c, c0, hc⟩ := sz_prod Ω hΩ
    refine ⟨C.toReal * c ^ ε, by positivity, fun x y => ?_⟩
    have zx := z0 x
    have zy := z0 y
    calc _ ≤ ∫⁻ z in Ω, ENNReal.ofReal (Ξ (x * z * y)) * ENNReal.ofReal (c ^ ε * (AdaptedFunctions.sz x ^ ε * AdaptedFunctions.sz y ^ ε)) ∂ν := by
          refine setLIntegral_mono' hΩ.measurableSet fun z hz => ?_
          rw [← ENNReal.ofReal_mul (h1.pos _), ← Real.mul_rpow zx.le zy.le, ← Real.mul_rpow c0.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (z0 _).le (hc x y z hz) e0.le) (h1.pos _))
      _ ≤ C * ENNReal.ofReal (Ξ x * Ξ y) * ENNReal.ofReal (c ^ ε * (AdaptedFunctions.sz x ^ ε * AdaptedFunctions.sz y ^ ε)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_left (hC x y) _
      _ = _ := by
          rw [mul_assoc C, ← ENNReal.ofReal_mul (mul_nonneg (h1.pos _) (h1.pos _)), mul_assoc C.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal C0]
          congr 2
          unfold XiTimesSizePower; ring
  · obtain ⟨C, C0, hC⟩ := h3 (1 - ε) (by linarith) (by linarith)
    set c : ℝ := 1 + 2 * ((m + 1 : ℕ) : ℝ) ^ 4 with hc
    have c0 : 0 < c := by positivity
    have key : ∀ g t, IsUnitaryCartanDecomposition g t → XiTimesSizePower Ξ ε g ≤ C * c ^ ε * E t ^ (1 - 2 * ε) := by
      rintro _ t ⟨ht, x, x', hx, hx', rfl⟩
      have hx := (hK _ _).2 hx
      have hx' := (hK _ _).2 hx'
      have E0 := E_pos t
      have a2 := Real.rpow_le_rpow (z0 _).le (sz_cartan_le_div ((L.cpt _).2 x hx).1 ((L.cpt _).2 x' hx').1 t ht) e0.le
      refine (mul_le_mul (hC x hx x' hx' t) a2 (Real.rpow_nonneg (z0 _).le _) (by positivity)).trans (le_of_eq ?_)
      rw [Real.div_rpow c0.le E0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul E0.le, div_eq_mul_inv (c ^ ε), ← Real.rpow_neg E0.le, mul_mul_mul_comm, ← Real.rpow_add E0]
      congr 2
      rw [ArchimedeanWhittaker.dd, Complex.finrank_real_complex]; push_cast; ring
    refine ⟨C * c ^ ε, by positivity, fun g t h => ⟨key g t h, ?_⟩⟩
    obtain ⟨ht, x, x', hx, hx', rfl⟩ := h
    rw [← E_inv t]
    refine key _ _ ⟨?_, x'⁻¹, x⁻¹, (hK _ _).1 (inv_mem ((hK _ _).2 hx')), (hK _ _).1 (inv_mem ((hK _ _).2 hx)), ?_⟩
    · simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, Finset.prod_inv_distrib, ht, inv_one]
    · have : dg t⁻¹ = (dg t)⁻¹ := Units.ext rfl
      rw [this]; group

end GeneralLinearForms.Link.A
