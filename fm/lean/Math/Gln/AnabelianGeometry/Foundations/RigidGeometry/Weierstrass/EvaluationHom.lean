import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.EvaluationMul
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

def TateAlgebraSubring (k : FinitePadicSubfield l) : Subring (PowerSeries ℂ_[l]) where
  carrier := {f | (∀ n, PowerSeries.coeff n f ∈ k.1) ∧ Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0)}
  mul_mem' := fun ha hb => ⟨coeff_mul_mem_field k ha.1 hb.1, tendsto_coeff_mul_zero ha.2 hb.2⟩
  one_mem' := ⟨fun n => by rw [PowerSeries.coeff_one]; split_ifs; exact k.1.one_mem; exact k.1.zero_mem,
    (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [PowerSeries.coeff_one, if_neg (by omega)])⟩
  add_mem' := fun ha hb => ⟨fun n => by rw [map_add]; exact k.1.add_mem (ha.1 n) (hb.1 n),
    by simpa using ha.2.add hb.2⟩
  zero_mem' := ⟨fun n => by rw [map_zero]; exact k.1.zero_mem, by simpa using tendsto_const_nhds⟩
  neg_mem' := fun ha => ⟨fun n => by rw [map_neg]; exact k.1.neg_mem (ha.1 n), by simpa using ha.2.neg⟩

variable {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

def TateAlgebraEvalHom₂ [IsUltrametricDist K] [CompleteSpace K] (k : FinitePadicSubfield l) {t : K} (ht : ‖t‖ ≤ 1) :
    TateAlgebraSubring k →+* K where
  toFun f := PowerSeriesEvalAt C t f.1
  map_one' := powerSeriesEvalAt_one C t
  map_mul' f g := powerSeriesEvalAt_mul C ht f.2.2 g.2.2
  map_zero' := by simp [PowerSeriesEvalAt]
  map_add' f g := powerSeriesEvalAt_add C ht f.2.2 g.2.2

theorem tateAlgebraEvalHom_apply [IsUltrametricDist K] [CompleteSpace K] (k : FinitePadicSubfield l) {t : K} (ht : ‖t‖ ≤ 1)
    (f : TateAlgebraSubring k) : TateAlgebraEvalHom₂ C k ht f = PowerSeriesEvalAt C t f.1 := rfl
end

theorem norm_ex_parameter_le_one {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
    {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C) : ‖X.ex M.t‖ ≤ 1 := by
  have ht1 : ∀ i, M.t ∈ M.V i := fun i => by
    have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
    have := hG.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at this
    exact ((M.V i).valuation_le_one_iff _).1 this.le
  exact (C.nr _ 1 zero_le_one).2 (fun j n => ((X.xp.2.2 M.t).2.2.2 j).1.1 (ht1 _) n)
end PadicSections.G.LocalCurveModels
