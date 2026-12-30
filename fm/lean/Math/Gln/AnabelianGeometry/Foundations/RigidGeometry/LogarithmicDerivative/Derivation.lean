import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.LeibnizRule
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem de_add₂ (h1 : L1) (S : Sv P r) (x y : S.K) : S.C.de (x + y) = S.C.de x + S.C.de y :=
  ((h1 r ℂ_[l] S.K S.C.toLr).2.1 x y).2.1
theorem de_mul (h1 : L1) (S : Sv P r) (x y : S.K) : S.C.de (x * y) = x * S.C.de y + y * S.C.de x :=
  ((h1 r ℂ_[l] S.K S.C.toLr).2.1 x y).1
theorem norm_cover_deriv_le (h1 : L1) (S : Sv P r) (x : S.K) : ‖S.C.de x‖ ≤ ‖x‖ :=
  ((h1 r ℂ_[l] S.K S.C.toLr).2.1 x x).2.2.1

def CoverDerivAddHom (h1 : L1) (S : Sv P r) : S.K →+ S.K where
  toFun := S.C.de
  map_zero' := by
    have := de_add₂ h1 S 0 0
    rw [add_zero] at this
    linear_combination -this
  map_add' := de_add₂ h1 S

theorem continuous_coverDerivAddHom (h1 : L1) (S : Sv P r) : Continuous (CoverDerivAddHom h1 S) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
    show ‖S.C.de x‖ ≤ 1 * ‖x‖
    rw [one_mul]; exact norm_cover_deriv_le h1 S x

def CoeffDerivation₃ (h1 : L1) (S : Sv P r) (W : DoubleSeries S S') : W.K →+ W.K := CoeffwiseAddHom W.C.toLr (CoverDerivAddHom h1 S) (norm_cover_deriv_le h1 S)

theorem coeff_coeffDerivation₃ (h1 : L1) (W : DoubleSeries S S') (x : W.K) (j : Fin (r' + 1)) (n : ℤ) :
    W.C.co (CoeffDerivation₃ h1 S W x) j n = S.C.de (W.C.co x j n) := by
  show W.C.co (CoeffwiseMap₂ W.C.toLr (CoverDerivAddHom h1 S) x) j n = _
  rw [coeff_coeffwiseMap W.C.toLr _ (norm_cover_deriv_le h1 S)]; rfl

theorem coeffDerivation_mul₃ (h1 : L1) (W : DoubleSeries S S') (x y : W.K) :
    CoeffDerivation₃ h1 S W (x * y) = x * CoeffDerivation₃ h1 S W y + y * CoeffDerivation₃ h1 S W x :=
  coeffwiseMap_leibniz W.C.toLr (CoverDerivAddHom h1 S) (norm_cover_deriv_le h1 S) (continuous_coverDerivAddHom h1 S) (de_mul h1 S) x y

theorem coeffDerivation_const (h1 : L1) (W : DoubleSeries S S') (s : S.K) : CoeffDerivation₃ h1 S W (W.C.c s) = W.C.c (S.C.de s) := by
  apply boundedLaurentRing_ext W.C.toLr
  funext j n
  rw [coeff_coeffDerivation₃, W.C.cs, W.C.cs]
  split_ifs
  · rfl
  · exact (CoverDerivAddHom h1 S).map_zero

theorem coeffDerivation_psi (h1 : L1) (W : DoubleSeries S S') (x : S'.K) : CoeffDerivation₃ h1 S W (W.ψ x) = 0 := by
  apply boundedLaurentRing_ext W.C.toLr
  funext j n
  rw [coeff_coeffDerivation₃, W.ok.2 x j n, laurent_deriv_const, map_zero]; rfl

theorem coeffDerivation_a_and_h (h1 : L1) (h3 : L3) (W : DoubleSeries S S') (x : W.K) :
    CoeffDerivation₃ h1 S W (W.C.a x) = W.C.a (CoeffDerivation₃ h1 S W x) ∧ CoeffDerivation₃ h1 S W (W.C.h x) = W.C.h (CoeffDerivation₃ h1 S W x) := by
  have hL3 := h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C
  refine hL3.2.2.2 S.K W.K W.C (CoverDerivAddHom h1 S) (CoeffDerivation₃ h1 S W) (continuous_coverDerivAddHom h1 S) (fun c s => ?_)
    (fun x j i => coeff_coeffDerivation₃ h1 W x j i) x
  have hι : W.C.ι c = S.C.c (c : ℂ_[l]) := by rw [W.ok.1]; rfl
  show S.C.de (W.C.ι c * s) = W.C.ι c * S.C.de s
  rw [hι, de_mul h1 S, laurent_deriv_const, mul_zero, add_zero]

theorem coeffDerivation_mem_A (h1 : L1) (h3 : L3) (W : DoubleSeries S S') (x : W.K) (hx : x ∈ W.C.A) : CoeffDerivation₃ h1 S W x ∈ W.C.A := by
  have hax : W.C.a x = x := ((W.C.sp x).2.2.2.1).mp hx
  refine ((W.C.sp _).2.2.2.1).mpr ?_
  rw [← (coeffDerivation_a_and_h h1 h3 W x).1, hax]

theorem coeffDerivation_mem_B (h1 : L1) (W : DoubleSeries S S') (x : W.K) (hx : x ∈ W.C.B) : CoeffDerivation₃ h1 S W x ∈ W.C.B := by
  have h0 := ((W.C.ft x).2.1).mp hx
  refine ((W.C.ft _).2.1).mpr ?_
  funext p
  show W.C.co (CoeffDerivation₃ h1 S W x) p.1 (-((p.2 : ℤ) + 1)) = 0
  rw [coeff_coeffDerivation₃]
  have := congrFun h0 p
  simp only [po] at this
  rw [this]; exact (CoverDerivAddHom h1 S).map_zero
end
end PadicSections.G.LocalCurveModels
