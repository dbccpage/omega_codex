import Gln.GaussianModel.Cohomology.Motive.Decomposition
import Mathlib.LinearAlgebra.Trace
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive Quaternion TensorProduct
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E X Y Z : Variety k} [E.Projective] [E.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth] (o : ClassSpace E R)

variable (X) in
def oddPart : Submodule ℝ (CorrespondenceSpace E X R) := (comp.flip (𝔥 o)).toLinearMap.eqLocus .id

variable {o} in
theorem mem_oddPart {u : CorrespondenceSpace E X R} : u ∈ oddPart X o ↔ u ⊚ 𝔥 o = u := .rfl
@[simp] theorem oddPart_comp (u : oddPart X o) : u.1 ⊚ 𝔥 o = u := u.2

def appOdd : CorrespondenceSpace X Y R →ₗ[ℝ] oddPart X o →ₗ[ℝ] oddPart Y o :=
  .mk₂ ℝ (fun φ u => ⟨φ ⊚ u.1, by simp [mem_oddPart]⟩) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem coe_appOdd (φ : CorrespondenceSpace X Y R) (u : oddPart X o) : appOdd o φ u = φ ⊚ u.1 := rfl
@[simp] theorem appOdd_Δ : appOdd o (Δ X) = 1 := by ext; simp
theorem appOdd_comp (ψ : CorrespondenceSpace Y Z R) (φ : CorrespondenceSpace X Y R) : appOdd o (ψ ⊚ φ) = appOdd o ψ ∘ₗ appOdd o φ := by ext; simp

theorem Motive.trace_mulLeft (q : ℍ[ℝ]) : LinearMap.trace ℝ _ (.mulLeft ℝ q) = 4 * q.re := by
  rw [← LinearMap.trace_conj' _ (show ℍ[ℝ] ≃ₗ[ℝ] Fin 4 → ℝ from QuaternionAlgebra.linearEquivTuple ..), LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ..),
    Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change (q * show ℍ[ℝ] from ⟨1, 0, 0, 0⟩).re + (q * show ℍ[ℝ] from ⟨0, 1, 0, 0⟩).imI + (q * show ℍ[ℝ] from ⟨0, 0, 1, 0⟩).imJ + (q * show ℍ[ℝ] from ⟨0, 0, 0, 1⟩).imK = _
  rw [re_mul, imI_mul, imJ_mul, imK_mul]; dsimp only; ring

namespace IsOrigin
variable {o} (O : IsOrigin o)
include O

variable (X) in
def right (a : CorrespondenceSpace E E R) : Module.End ℝ (oddPart X o) :=
  (comp.flip (a ⊚ 𝔥 o)).toLinearMap.restrict fun _ _ => by simp [mem_oddPart, O.isProj.idem]

@[simp] theorem coe_right (a : CorrespondenceSpace E E R) (u : oddPart X o) : O.right X a u = u.1 ⊚ a ⊚ 𝔥 o := rfl
theorem appOdd_right (a : CorrespondenceSpace E E R) (φ : CorrespondenceSpace X Y R) (u) : appOdd o φ (O.right X a u) = O.right Y a (appOdd o φ u) := by ext; simp

theorem exists_ample : ∃ g, E.Ample g ∧ ∀ u ∈ oddPart X o, pull (E.fst X) (logLine g) * u = 0 := O.primitive.imp fun g ⟨a, z⟩ => ⟨a, fun u h => by
  rw [← comp_mult, ← mem_oddPart.1 h]; simpa [O.isProj.symm] using congr(u ⊚ $zᵀ)⟩

variable [Infinite k] [IsHard (lin R)]

theorem app_odd {u : CorrespondenceSpace E X R} (h : u ⊚ 𝔥 o = u) (x) : app u x = 0 := by rw [← h]; simp [O.app_𝔥]
theorem app_transpose_odd {u : CorrespondenceSpace E X R} (h : u ⊚ 𝔥 o = u) (x) : app uᵀ x = 0 := by rw [← O.isProj.left h]; simp [O.app_𝔥]

theorem odd_eq_zero {u : oddPart X o} (h : ∀ v : oddPart X o, u.1 ⬝ v.1 = 0) : u = 0 := Subtype.ext <| eq_zero_of_dot _ fun v => by
  rw [← oddPart_comp, comp_dot', O.isProj.symm]
  exact h ⟨v ⊚ 𝔥 o, by simp [mem_oddPart, O.isProj.idem]⟩

theorem expand (D : Decomp X o) (x : ClassSpace X R) : ∑ i, (D.c i * D.x i ⬝ x) • D.x i = x := by
  simpa [O.app_odd (D.comp_𝔥 _), mul_smul] using congr(app $D.Δ_eq.symm x)

theorem expand_odd (D : Decomp X o) (u : oddPart X o) : ∑ i, D.d i • D.u i ⊚ (D.u i)ᵀ ⊚ u.1 = u := by
  simpa [O.app_transpose_odd] using congr($D.Δ_eq.symm ⊚ u.1)

variable [AlgClosed R]

theorem quaternions : ∃ j, Quaternions (𝔥 o) j := O.square.choose_spec.quaternions

variable (X) in
theorem exists_anticommute : ∃ I J : Module.End ℝ (oddPart X o), I * I = -1 ∧ J * J = -1 ∧ I * J = -(J * I) ∧
    ∀ φ, Commute I (appOdd o φ) ∧ Commute J (appOdd o φ) := by
  obtain ⟨j, Q⟩ := O.quaternions
  have r (q) : j q ⊚ 𝔥 o = j q := by rw [← Q.one, ← Q.mul, mul_one]
  obtain ⟨a, b, h, h', e⟩ : ∃ a b : ℍ[ℝ, -1, 0, -1], a * a = -1 ∧ b * b = -1 ∧ b * a = -(a * b) :=
    ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, by simp [QuaternionAlgebra.ext_iff]⟩
  obtain ⟨a, b, h, h', e⟩ : ∃ a b : ℍ[ℝ], a * a = -1 ∧ b * b = -1 ∧ b * a = -(a * b) := ⟨a, b, h, h', e⟩
  refine ⟨O.right X (j a), O.right X (j b), ?_, ?_, ?_, fun φ => ⟨?_, ?_⟩⟩ <;> ext <;> simp [r, ← Q.mul, h, h', e, Q.one]

theorem factor {u v : CorrespondenceSpace E X R} (hu : u ⊚ 𝔥 o = u) (hv : v ⊚ 𝔥 o = v) : ∃ (A : ℍ[ℝ] →ₗ[ℝ] oddPart X o) (B : oddPart X o →ₗ[ℝ] ℍ[ℝ]),
    appOdd o (u ⊚ vᵀ) = A ∘ₗ B ∧ LinearMap.trace ℝ _ (B ∘ₗ A) = -2 * trace (u ⊚ vᵀ) := by
  obtain ⟨j, Q⟩ := O.quaternions
  obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.injective)
  have back {w : CorrespondenceSpace E X R} (h : w ⊚ 𝔥 o = w) : j (l (vᵀ ⊚ w)) = vᵀ ⊚ w := by
    obtain ⟨q, e⟩ := Q.onto (vᵀ ⊚ w)
    rw [comp_assoc, h, ← comp_assoc, O.isProj.left hv] at e
    rw [← e]; exact congr(j ($hl q))
  have mem (q) : (u ⊚ j q) ⊚ 𝔥 o = u ⊚ j q := by rw [comp_assoc, ← Q.one, ← Q.mul, mul_one]
  have tr (q) : trace (j q) = -2 * q.re := by
    have := congr(trace (j $(show q + star q = (2 * q.re) • 1 by ext <;> simp [two_mul])))
    simp [Q.star, Q.one, O.trace_eq] at this; linarith
  refine ⟨((comp u).toLinearMap ∘ₗ j).codRestrict _ mem, l ∘ₗ (comp vᵀ).toLinearMap ∘ₗ Submodule.subtype _, ?_, ?_⟩
  · ext w; exact (comp_assoc ..).trans congr(u ⊚ $(back w.2)).symm
  convert trace_mulLeft (l (vᵀ ⊚ u)) using 1
  · congr 1; exact LinearMap.ext fun q => Q.injective ((back (mem q)).trans (by simp [Q.mul, back hu]))
  · linear_combination -2 * tr (l (vᵀ ⊚ u)) + 2 * congr(trace $(back hu)) + 2 * trace_comm u vᵀ

variable (X) in
theorem finite : FiniteDimensional ℝ (ClassSpace X R) :=
  have ⟨D⟩ := O.nonempty_decomp X
  .of_surjective (Fintype.linearCombination ℝ D.x) fun x => ⟨_, O.expand D x⟩

variable (X) in
theorem finite_odd : FiniteDimensional ℝ (oddPart X o) := have := O.finite (E.prod X); inferInstance

theorem trace_formula (φ : CorrespondenceSpace X X R) : trace φ = LinearMap.trace ℝ _ (app φ).toLinearMap - LinearMap.trace ℝ _ (appOdd o φ) / 2 := by
  have := O.finite X
  have := O.finite_odd X
  obtain ⟨D⟩ := O.nonempty_decomp X
  have even (x y : ClassSpace X R) : LinearMap.trace ℝ _ (app (x ⊠ y)).toLinearMap = x ⬝ y ∧ appOdd o (x ⊠ y) = 0 :=
    ⟨by rw [show (app (x ⊠ y)).toLinearMap = (dot x).toLinearMap.smulRight y by ext; simp]; simp, by ext; simp [O.app_transpose_odd]⟩
  have odd (i) : app (φ ⊚ D.u i ⊚ (D.u i)ᵀ) = 0 ∧ LinearMap.trace ℝ _ (appOdd o (φ ⊚ D.u i ⊚ (D.u i)ᵀ)) = -2 * trace (φ ⊚ D.u i ⊚ (D.u i)ᵀ) := by
    obtain ⟨A, B, e, t⟩ := O.factor (u := φ ⊚ D.u i) (by simp [D.comp_𝔥]) (D.comp_𝔥 i)
    exact ⟨by ext; simp [O.app_odd (D.comp_𝔥 i)], by rw [← comp_assoc, ← t, e, LinearMap.trace_comp_comm']⟩
  rw [← comp_Δ φ, D.Δ_eq]; simp [even, odd, Finset.sum_div, mul_div_assoc, neg_div]

end IsOrigin
end GaussianCohomology
