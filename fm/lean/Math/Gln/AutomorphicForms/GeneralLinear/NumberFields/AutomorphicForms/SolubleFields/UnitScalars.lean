import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.LevelSubgroup

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Scalar
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂
open GeneralLinearForms.Proofs₂.RationalCentre₂ (map_blockScalar)
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Pl k}

theorem scalarUnit_val_apply {R : Type} [CommRing R] (t : Rˣ) (a b : Fin r) : (blockScalarDiagonal r t : GL (Fin r) R).val a b = if a = b then t.val else 0 := by
  simp [blockScalarDiagonal, diagonal_apply]

theorem scalarGL_one₅ {R : Type} [CommRing R] : (blockScalarDiagonal r 1 : GL (Fin r) R) = 1 :=
  Units.ext (Matrix.ext fun a b => by rw [scalarUnit_val_apply, Units.val_one, Units.val_one, one_apply])

theorem inJ (δ t : (u.adicCompletion k)ˣ) (h : ‖t.val‖ = 1) : InJ u δ t.val (blockScalarDiagonal r t : GL (Fin r) _) := ⟨h, fun a b => by
  have := zpow_pos (norm_pos_iff.2 δ.ne_zero) ((b.val : ℤ) - a.val)
  rw [scalarUnit_val_apply]
  split_ifs with h1 h2 h2
  · exact absurd h2 h1.ne
  · simpa using this.le
  · simp
  · simpa using this⟩

theorem chi_scalarGL_eq_one (B : St_base) (hr : 2 ≤ r) (δ ϖ t : (u.adicCompletion k)ˣ) : chi u δ ϖ t.val (blockScalarDiagonal r t : GL (Fin r) _) = 1 := by
  rw [chi, sup, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, zero_div, LocalWhittakerTest.ev_zero, LocalWhittakerTest.psi_zero B.psi]
  all_goals
    refine fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [scalarUnit_val_apply]
    split_ifs with h1 h2
    · subst h2; omega
    all_goals simp

theorem scalarGL_mem_maximalCompact (C : AdelicGLComponentProperties k r) (t : (u.adicCompletion k)ˣ) (h : ‖t.val‖ = 1) : blockScalarDiagonal r t ∈ KO u r := (C.ko u _).2 fun a b => by
  have e : (blockScalarDiagonal r t : GL (Fin r) _).inv a b = (blockScalarDiagonal r t⁻¹ : GL (Fin r) _).val a b := rfl
  rw [e, scalarUnit_val_apply, scalarUnit_val_apply]
  split_ifs <;> simp [h]

theorem unit [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) (hr : 2 ≤ r) {F : G k r → ℂ} (hF : E.Typed F) (z : (Ad k)ˣ) (h0 : pinf z.val = 1)
    (h : ∀ v, ‖pv v z.val‖ = 1) (g : G k r) : F (blockScalarDiagonal r z * g) = F g := by
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  obtain ⟨X, ξ, L⟩ := s_type E r hr
  have e : ∀ v, gv v (blockScalarDiagonal r z : G k r) = blockScalarDiagonal r (Units.map (pv v).toMonoidHom z) := fun v => map_blockScalar (pv v) r r _ _ rfl
  have j : InJ E.u E.δ (Units.map (pv E.u).toMonoidHom z).val (gv E.u (blockScalarDiagonal r z : G k r)) := by rw [e]; exact inJ _ _ (h _)
  have m : (blockScalarDiagonal r z : G k r) ∈ X := (L.mem _).2 ⟨(map_blockScalar pinf r r z 1 h0).trans scalarGL_one₅, ⟨_, j⟩, fun v _ => by rw [e]; exact scalarGL_mem_maximalCompact (B.cmp k r) _ (h v)⟩
  rw [FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, (L.typed F).1 hF _ m, L.val _ _ j, e, chi_scalarGL_eq_one B hr, one_mul]

theorem pinf_algebraMap_rat (b : AdeleComponentProperties k) (c : ℚ) : pinf (algebraMap k (Ad k) c) = algebraMap ℝ (EE k) c := by
  rw [(b.alg _).1]
  exact RingHom.congr_fun (RingHom.ext_rat ((mixedEmbedding k).comp (Rat.castHom k)) ((algebraMap ℝ (EE k)).comp (Rat.castHom ℝ))) c
end Scalar

theorem s_scalar {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) : St_scalar E := by
  intro f τ z c t hn hf ht hc g
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have b := B.bas k
  have z0 : ∀ v : Pl k, ‖(c : v.adicCompletion k)‖ ≠ 0 := fun v => by rw [← hc]; exact norm_ne_zero_iff.2 (z.isUnit.map (pv v)).ne_zero
  have c0 : c ≠ 0 := by rintro rfl; simpa using z0 E.u
  have t0 : t ≠ 0 := by rintro rfl; exact (z.isUnit.map pinf).ne_zero (by rw [ht, map_zero])
  obtain ⟨c', hp, hc'⟩ : ∃ c' : ℚ, 0 < t / c' ∧ ∀ v : Pl k, ‖(c' : v.adicCompletion k)‖ = ‖(c : v.adicCompletion k)‖ := by
    rcases (div_ne_zero t0 (Rat.cast_ne_zero.2 c0 : (c : ℝ) ≠ 0)).lt_or_gt with h | h
    · exact ⟨-c, by rw [Rat.cast_neg, div_neg]; linarith, fun v => by rw [Rat.cast_neg, norm_neg]⟩
    · exact ⟨c, h, fun _ => rfl⟩
  have c1 : c' ≠ 0 := by rintro rfl; simp at hp
  have d0 : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  let γ : kˣ := Units.mk0 (c' : k) (Rat.cast_ne_zero.2 c1)
  let a : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom γ
  let x : ℝ := Real.log (t / c') * Module.finrank ℚ k
  obtain ⟨w, rfl⟩ : ∃ w, z = a * (zr k x * w) := ⟨(zr k x)⁻¹ * (a⁻¹ * z), by simp⟩
  have w0 : pinf w.val = 1 := by
    have a0 : pinf a.val = algebraMap ℝ (EE k) c' := Scalar.pinf_algebraMap_rat b c'
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, a0, ((B.ln k).zr x).2.1, mul_div_cancel_right₀ _ d0, Real.exp_log hp, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ (Rat.cast_ne_zero.2 c1)] at ht
    exact ((Ne.isUnit t0).map (algebraMap ℝ (EE k))).mul_left_cancel (ht.trans (mul_one _).symm)
  have w1 : ∀ v, ‖pv v w.val‖ = 1 := fun v => by
    have av : pv v a.val = c' := ((b.alg _).2.1 v).trans (map_ratCast _ c')
    have := hc v
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, av, ((B.ln k).zr x).2.2, one_mul, norm_mul, hc'] at this
    exact mul_left_cancel₀ (z0 v) (this.trans (mul_one _).symm)
  rw [Proofs₂.CuspConvolutionDiagonalElements.partialScalar_mul_units, Proofs₂.CuspConvolutionDiagonalElements.partialScalar_mul_units, mul_assoc, mul_assoc,
    ← Proofs₂.RationalCentre₂.map_blockScalar (algebraMap k (Ad k)) f.n f.n γ a rfl, f.cusp.inv, hf.1]
  exact star_injective (Scalar.unit E hn hf.2.1 w w0 w1 g)

end GeneralLinearForms.OneLevel
