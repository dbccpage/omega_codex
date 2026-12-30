import Gln.GaussianModel.AllRanks.Zeta.Main
import Gln.GaussianModel.AllRanks.ThetaLift.ZeroDifferences
import Gln.GaussianModel.AllRanks.Column.AdelicTestFunctions
import Gln.GaussianModel.AllRanks.CuspForms.ProductTestFunctions
import Gln.GaussianModel.AllRanks.CuspForms.RankOne
import Gln.GaussianModel.AllRanks.CuspForms.Tempered

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open Grand.Jacquet FormsOfAllRanks
open Grand.Column (lift bruhat_lift)
open scoped ComplexConjugate
variable {n : ℕ} [HasField n] {S : Finset (Place (Fld n))} {α : Place (Fld n) → Fin (frank n) → ℂ} {f : GA (frank n) (Fld n) → ℂ} {L : ℂ → ℂ} {z : ℂ}

theorem ne_zero_on_edge (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (h : IsPartialLFunction₂ S α L) (e : z.re = (frank n + 1) / 2) : L z ≠ 0 := fun zero => by
  obtain ⟨T, sub, f, c, d, one⟩ := ((eventually_ge_atTop S).and (c.eventually_decays ne)).exists
  have (F : Edge.Mat (frank n) (frank n) (Fld n) → ℂ) := (h.mono sub).isZero (F := F) (s := z) two c (by linarith) (mul_eq_zero_of_left zero _)
  rw [show frank n - conj z = z - 1 from Complex.ext (by simp; linarith) (by simp)] at this
  exact Edge.not_zeros two (isCuspForm_iff.2 ⟨fun e => by simp [e] at one, c.1⟩) ((decays_iff c.left).1 d)
    (T.eventually_cofinite_notMem.mono fun p o => (c.satake p o).1) (fun F b => (this F b).1) fun F b => (this F b).2

theorem ne_zero_on_right (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (h : IsPartialLFunction₂ S α L) (l : frank n / 2 < z.re) : L z ≠ 0 := by
  obtain r | r | r := lt_trichotomy z.re ((frank n + 1) / 2)
  exacts [fun e => (h.nonempty_zeroWithTestFunctions two c ne l r e).elim fun t => (t.nonempty_zero two).elim none.false, ne_zero_on_edge two c ne h r, h.ne_zero r]

theorem exists_zeta_ne (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (off : z.re ≠ frank n / 2) : ∃ F, zeta (lift F) f z ≠ 0 := by
  wlog l : frank n / 2 < z.re generalizing α f z
  · have l : frank n / 2 < (frank n - z).re := by simp; linarith [off.lt_or_gt.resolve_right l]
    obtain ⟨F, h⟩ := this c.dual (fun e => ne (funext fun g => congrFun e (dual g))) l.ne' l
    rw [zeta_dual two (bruhat_lift F) c.1.dual, show tilde (lift F) = _ from funext (Column.hat_lift F), sub_sub_cancel] at h
    exact ⟨_, h⟩
  obtain ⟨L, h⟩ := exists_isPartialLFunction two c ne (c.tempered ne)
  obtain ⟨g, nz⟩ := Function.ne_iff.1 ne
  obtain ⟨F, ⟨φ, p⟩, u, k, b⟩ := exists_bad_ne c nz z
  obtain ⟨F, rfl⟩ := p.exists_lift
  have := mul_ne_zero (ne_zero_on_right none two c ne h l) b
  rw [← h.op_narrow two c (bruhat_lift F) u k, op_eq_zeta two (bruhat_lift F) c.1] at this
  refine ⟨Test.slide (resGL n g⁻¹) 1 F, ?_⟩
  rw [funext (Column.lift_slide F g⁻¹)]
  exact right_ne_zero_of_mul this

theorem zeta_lift_add (c : IsCusp f) (F G) : zeta (lift (F + G)) f z = zeta (lift F) f z + zeta (lift G) f z := by
  have i (F) := c.integrable (integrable_kernel (bruhat_lift F) z) measurable_id'
  rw [zeta, zeta, zeta, ← integral_add (i F) (i G)]
  refine congrArg _ (funext fun x => ?_)
  have (F G : Test (Fin n × Fin (frank n)) ℂ) (X) : lift (F + G) X = lift F X + lift G X := rfl
  simp only [kernel, mirror, tilde, Column.hat_lift, Column.tate, map_add, this]
  split_ifs <;> ring

theorem integrand_eq (f : Statement.Eigenform (frank n) (Fld n)) (F s) : f.integrand F s = fun g => Edge.power (s + (frank n - 1) / 2) g * lift (toTest F) g.1 * f.φ g :=
  funext fun g => by
    rw [show lift (toTest F) g.1 = toTest F (columnsEquiv fun i j => g i j) from
      (Column.lift_apply ..).trans (congrArg (toTest F) (funext fun p => Column.cols_apply g.1 p.1 p.2)), toTest_adele, power_eq, mul_rotate]
    rfl

theorem exists_euler (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (f : Statement.Eigenform (frank n) (Fld n)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 := by
  have c := isForm_of_eigenform f
  obtain ⟨L, h⟩ := exists_isPartialLFunction two c f.cusp.1 (c.tempered f.cusp.1)
  refine ⟨fun s => L (s + (frank n - 1) / 2), h.entire.comp (by fun_prop), fun s l => ?_, fun s l => ne_zero_on_right none two c f.cusp.1 h (by simp; linarith)⟩
  beta_reduce
  rw [h.eq _ (by simp; linarith), add_sub_cancel_right]
  exact (SteinbergForms.Analysis.Standard.hasProd_euler h.tempered l).congr_fun fun p => by simp only [Statement.Eigenform.factor, Complex.cpow_neg, div_eq_mul_inv]

theorem exists_integrals (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (f : Statement.Eigenform (frank n) (Fld n))
    (μ : Measure (GA (frank n) (Fld n))) (_ : μ.IsHaarMeasure) : ∃ Z : Statement.TestFunction (frank n) (Fld n) → ℂ → ℂ, (∀ F, Differentiable ℂ (Z F)) ∧
    (∀ F (s : ℂ), frank n < s.re → Integrable (f.integrand F s) μ ∧ Z F s = ∫ g, f.integrand F s g ∂μ) ∧ ∀ ρ : ℂ, (∀ F, Z F ρ = 0) → ρ.re = 1 / 2 := by
  have c := isForm_of_eigenform f
  obtain ⟨k, p, e⟩ : ∃ k : NNReal, 0 < k ∧ μ = k • .haar := ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure .., Measure.isMulLeftInvariant_eq_smul ..⟩
  refine ⟨fun F s => k • zeta (lift (toTest F)) f.φ (s + (frank n - 1) / 2),
    fun F => ((differentiable_zeta (bruhat_lift _) c.1.1 c.1.2).fun_comp (by fun_prop)).fun_const_smul k, fun F s l => ?_, fun ρ h => by_contra fun off => ?_⟩
  · have : (2 : ℝ) ≤ frank n := mod_cast two
    replace l : frank n < (s + (frank n - 1) / 2).re := by simp; linarith
    beta_reduce
    rw [integrand_eq, e, integral_smul_nnreal_measure, zeta_eq two (bruhat_lift _) c.1 l]
    exact ⟨(c.1.integrable (integrable_power (bruhat_lift _).rapid l) measurable_id').smul_measure_nnreal, rfl⟩
  · obtain ⟨F, ne⟩ := exists_zeta_ne none two c f.cusp.1 (z := ρ + (frank n - 1) / 2) (by contrapose off; simp at off; linarith)
    refine ne (test_induction (P := fun F => zeta (lift F) f.φ (ρ + (frank n - 1) / 2) = 0) ?_ (fun F G a b => by rw [zeta_lift_add c.1, a, b, add_zero])
      (fun F => (smul_eq_zero_iff_right p.ne').1 (h F)) F)
    simpa using zeta_lift_add (z := ρ + (frank n - 1) / 2) c.1 0 0

variable (none : ∀ (n : ℕ) [HasField n], 2 ≤ frank n → IsEmpty (Zeta.Zero n))
include none

theorem riemannHypothesis_of : Statement.RiemannHypothesis := fun E _ _ k two =>
  letI := HasField.of E k (by omega)
  exists_euler (none (k * Module.finrank ℚ E) two) two

theorem criticalLine_of : Statement.CriticalLine := by
  rintro E _ _ k two f _ ⟨e⟩
  obtain rfl : _ = RamanujanBound.Cusp.instMeasurableSpaceGA k E := e
  let _ := HasField.of E k (by omega)
  exact exists_integrals (none (k * Module.finrank ℚ E) two) two f

end Grand.Cusp
