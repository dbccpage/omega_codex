import Gln.GaussianModel.Cohomology.Motive.Main
import Gln.GaussianModel.Cohomology.Weil.Frobenius
import Gln.GaussianModel.Cohomology.Weil.Weights

noncomputable section

namespace GaussianCohomology.Weil

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive Module

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E X Y : Variety k} [E.Projective] [E.IsSmooth] [X.Projective] [X.IsSmooth]
  [Y.Projective] [Y.IsSmooth] {o : ClassSpace E R} {d q : ℕ} {g : X.G}

def appEven : CorrespondenceSpace X Y R →ₗ[ℝ] ClassSpace X R →ₗ[ℝ] ClassSpace Y R := (app : CorrespondenceSpace X Y R →L[ℝ] _).toLinearMap₁₂

variable (X R) in
def formEven : LinearMap.BilinForm ℝ (ClassSpace X R) := (dot : ClassSpace X R →L[ℝ] _).toLinearMap₁₂

variable (X o) in
def formOdd : LinearMap.BilinForm ℝ (oddPart X o) := (formEven R (E.prod X)).restrict _

@[simp] theorem appEven_apply (φ : CorrespondenceSpace X Y R) (x) : appEven φ x = app φ x := rfl

@[simp] theorem formEven_apply (x y) : formEven R X x y = x ⬝ y := rfl

@[simp] theorem formOdd_apply (u v) : formOdd X o u v = u.1 ⬝ v.1 := rfl

theorem logLine_pow (p : X.PureDim d) (g : X.G) : (logLine g : ClassSpace X R) ^ (d + 1) = 0 := by
  simpa only [chern_pow_eq_mul, mul_one, zero_apply] using congr($(chern_pow (R := R) g (Nat.lt_succ_of_le (ciSup_le' p.dim_le))) 1)

structure Acts {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (ρ : CorrespondenceSpace X X R →ₗ[ℝ] End ℝ V) : Prop where
  one : ρ (Δ X) = 1
  mul (ψ φ : CorrespondenceSpace X X R) : ρ (ψ ⊚ φ) = ρ ψ * ρ φ
  adjoint (φ : CorrespondenceSpace X X R) (x y : V) : B (ρ φ x) y = B x (ρ φᵀ y)

variable (X R) in
theorem acts_even : Acts (formEven R X) appEven := ⟨by ext; simp, fun _ _ => by ext; simp, fun φ x y => app_dot φ x y⟩

variable (X o) in
theorem acts_odd : Acts (formOdd X o) (appOdd o) := ⟨appOdd_Δ o, appOdd_comp o, fun φ x y => comp_dot x.1 φ y.1⟩

namespace Acts

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V} {ρ : CorrespondenceSpace X X R →ₗ[ℝ] End ℝ V} (A : Acts B ρ)
include A

theorem mult_pow (x : ClassSpace X R) (n : ℕ) : ρ (mult x) ^ n = ρ (mult (x ^ n)) := by induction n <;> simp [*, A.one, pow_succ, mult_mul, A.mul]

theorem nilpotent (p : X.PureDim d) (g : X.G) : ρ (mult (logLine g)) ^ (d + 1) = 0 := by simp [A.mult_pow, logLine_pow p]

theorem graph_pow (Φ : Map X X) [Φ.Linear] (n : ℕ) : ρ (graph Φ)ᵀ ^ n = ρ (graph (Φ.iter n))ᵀ := by
  induction n with
  | zero => exact A.one.symm.trans (congrArg ρ (show _ = (graph (.id X))ᵀ by simp))
  | succ n ih => rw [pow_succ', ih, ← A.mul, ← transpose_comp, graph_comp_graph]; rfl

theorem dilates {Φ : Map X X} [Φ.Linear] (h : Φ.IsFrobenius q) (nil : IsNilpotent (push Φ (1 : ClassSpace X R) - (q ^ d : ℕ))) (g : X.G) :
    IsSimilitudeModNilpotent B (ρ (mult (logLine g))) (ρ (graph Φ)ᵀ) q (q ^ d) := by
  have pos : (0 : ℝ) < q := mod_cast h.primePow.pos
  refine ⟨pos, pow_pos pos d, fun x => ?_, ρ (mult (push Φ (1 : ClassSpace X R) - (q ^ d : ℕ))), nil.imp fun n e => by rw [A.mult_pow, e]; simp, ?_, fun x y => ?_⟩
  · simpa [A.mul, h.deg_eq, logLine_nsmul] using congr(ρ ($(mult_comp_graph (logLine g : ClassSpace X R) Φ))ᵀ x)
  · rw [Commute, SemiconjBy, ← A.mul, ← A.mul, ← mult_mul, ← mult_mul, mul_comm]
  · rw [show ((q ^ d : ℕ) : ClassSpace X R) = (q ^ d : ℝ) • 1 by simp [Algebra.smul_def]]
    simp [A.adjoint, mult_push, A.mul, A.one]

end Acts

variable [Infinite k] [IsHard (lin R)] [AlgClosed R] (p : X.PureDim d) (a : X.Ample g)
include p a

variable (R) in
theorem hodge_even : Hodge (formEven R X) (appEven (mult (logLine g))) d := by
  have A := acts_even R X
  refine ⟨inferInstance, dot_comm, eq_zero_of_dot _, fun x y => by rw [A.adjoint, transpose_mult], A.nilpotent p g, ?_, ?_⟩ <;>
    simp only [A.mult_pow, appEven_apply, app_mult, formEven_apply]
  · exact fun {n i x} e z => (hodge_riemann p a z).1 ⟨i, by omega⟩
  · exact fun {n i x} e z => by simpa using (hodge_riemann p a z).2 i (by omega)

theorem hodge_odd (O : IsOrigin o) : Hodge (formOdd X o) (appOdd o (mult (logLine g))) (1 + d) := by
  have A := acts_odd X o
  obtain ⟨e, b, z⟩ := O.exists_ample (X := X)
  have H := hodge_even R (O.dim.prod p) (b.prod a)
  have c := map_pow_apply (f := (oddPart X o).subtype) (ω := appOdd o (mult (logLine g))) (q := 1)
    (ω' := appEven (mult (logLine (X := E.prod X) (e, g)))) fun u => by
      rw [appEven_apply, app_mult, logLine_prod]
      simp [add_mul, cross_eq_mul, mult_comp, z u u.2, -pull_logLine]
  simp only [one_pow, one_smul, Submodule.subtype_apply] at c
  refine ⟨O.finite_odd X, fun _ _ => dot_comm .., O.odd_eq_zero, fun x y => by rw [A.adjoint, transpose_mult],
    pow_eq_zero_of_le (by omega) (A.nilpotent p g), ?_, ?_⟩ <;> simp only [formOdd_apply, Subtype.ext_iff, c]
  exacts [H.odd, H.even]

end GaussianCohomology.Weil
