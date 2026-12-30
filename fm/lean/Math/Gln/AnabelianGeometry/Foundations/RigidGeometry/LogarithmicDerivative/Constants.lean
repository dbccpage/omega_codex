import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.CoordinateUnit
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem doubleSeries_h_eq_zero_of_mem_A (W : DoubleSeries S S') (x : W.K) (hx : x ∈ W.C.A) : W.C.h x = 0 := by
  have hax : W.C.a x = x := ((W.C.sp x).2.2.2.1).mp hx
  have hbx : W.C.b x = 0 := by rw [← hax]; exact (W.C.sp x).2.2.2.2.2.2.2.1
  rw [h_eq_sub_a_sub_b, hax, hbx]; ring
theorem doubleSeries_h_eq_zero_of_mem_B (W : DoubleSeries S S') (x : W.K) (hx : x ∈ W.C.B) : W.C.h x = 0 := (((W.C.sp x).2.2.2.2.1).mp hx).1

theorem psi_const₂ (W : DoubleSeries S S') (t : ℂ_[l]) : W.ψ (S'.C.c t) = W.C.c (S.C.c t) := by
  apply boundedLaurentRing_ext W.C.toLr
  funext j n
  rw [W.ok.2, S'.C.cs, W.C.cs]
  split_ifs
  · rfl
  · exact map_zero _

theorem doubleSeries_psi_mem_A (W : DoubleSeries S S') (x : S'.K) (hx : x ∈ S'.C.A) : W.ψ x ∈ W.C.A := by
  have hcc : Continuous S.C.c := AddMonoidHomClass.continuous_of_bound S.C.c 1 fun s => by
    rw [one_mul]; exact norm_cover_const_le S s
  have hι' : S'.C.ι = (IntegerSubring₃ k).subtype := S'.V.md.1
  have hιW : ∀ o, W.C.ι o = S.C.c (o : ℂ_[l]) := fun o => by rw [W.ok.1]; rfl
  refine ((W.C.ft _).1).mpr fun j n => ?_
  have hs := (((S'.C.ft x).1).mp hx j n).map S.C.c hcc
  simp only [Function.comp_def, map_mul, map_sub] at hs
  convert hs using 1
  · funext p
    rw [hιW, hι']
    show W.C.co (W.ψ x) p.1 _ * _ = _
    rw [W.ok.2]; rfl
  · rw [W.ok.2, W.ok.2]
    split_ifs
    · rfl
    · simp

theorem doubleSeries_h_const_mul (h3 : L3) (W : DoubleSeries S S') (s : S.K) (x : W.K) : W.C.h (W.C.c s * x) = W.C.c s * W.C.h x :=
  ((h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.1 s x).2.2

theorem const_mem_doubleSeries_A (h3 : L3) (W : DoubleSeries S S') (s : S.K) : W.C.c s ∈ W.C.A :=
  ((h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.1 s 1).1
end
end PadicSections.G.LocalCurveModels
