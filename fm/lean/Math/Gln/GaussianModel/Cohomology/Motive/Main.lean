import Gln.GaussianModel.Cohomology.Motive.Cohomology
import Gln.GaussianModel.Cohomology.Variety.Elliptic
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive Function
variable {k R S : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] {E X : Variety k} [E.Projective] [E.IsSmooth] [X.Projective] [X.IsSmooth] {o : ClassSpace E R}

variable (R) in
theorem Cubic.isOrigin (W : WeierstrassCurve k) [W.IsElliptic] : IsOrigin (ord R (Cubic.origin W).sheaf) where
  dim := Cubic.pureDim W
  ample := ⟨(1 : ℤ), ((ordinary_space k (Fin 3)).polarises.cut _).ample, by
    have key {g : (cubic W).G} (e : twist g 1 = 1 + (3 : ℝ) • ord R (origin W).sheaf) : ord R (origin W).sheaf ∣ logLine g :=
      .trans ⟨(3 : ℝ) • 1, by simpa [twist_origin, sub_eq_iff_eq_add'] using congr(twist (-g) $e)⟩ (dvd_logLine g)
    exact key (Cubic.twist_one W)⟩
  chi_one := Cubic.chi_one W
  chi_eq := chi_origin W
  sq := origin_mul_origin W
  mult_eq := by rw [mult_def, push_diagonal_origin]
  trace_Δ := by rw [trace_def, Δ_def, pull_push_diagonal, map_zero]

variable (k R) in
theorem exists_isOrigin : ∃ (E : Variety k) (_ : E.Projective) (_ : E.IsSmooth) (o : ClassSpace E R), IsOrigin o := by
  classical exact ⟨_, _, _, _, Cubic.isOrigin R (.ofJ (0 : k))⟩

@[simp] theorem map_𝔥 (e : R →ₒ[k] S) : map e.alg (𝔥 o) = 𝔥 (map e.alg o) := by simp [𝔥]

protected theorem IsOrigin.map (O : IsOrigin o) (e : R →ₒ[k] S) : IsOrigin (map e.alg o) where
  dim := O.dim
  ample := O.ample.imp fun _ h => ⟨h.1, by simpa using map_dvd (mapHom E e) h.2⟩
  chi_one := by rw [← ClassSpace.map_one e.alg, chi_map, O.chi_one]
  chi_eq := by simp [O.chi_eq]
  sq := by simpa using congr(map e.alg $O.sq)
  mult_eq := by simpa using congr(map e.alg $O.mult_eq)
  trace_Δ := by rw [← map_Δ e, trace_map, O.trace_Δ]

@[simps] protected def Decomp.map (D : Decomp X o) (e : R →ₒ[k] S) : Decomp X (map e.alg o) where
  x i := map e.alg (D.x i)
  c := D.c
  u i := map e.alg (D.u i)
  d := D.d
  dot_eq := by simp [D.dot_eq]
  comp_𝔥 i := by simpa using congr(map e.alg $(D.comp_𝔥 i))
  comp_eq i j := by simpa [apply_ite (map e.alg)] using congr(map e.alg $(D.comp_eq i j))
  Δ_eq := by simpa using congr(map e.alg $D.Δ_eq)

variable [Infinite k] [IsHard (lin R)]

theorem Decomp.bijective_map (D : Decomp X o) (O : IsOrigin o) (e : R →ₒ[k] S) : Bijective (map (X := X) e.alg) :=
  have := e.isHard
  ⟨map_injective X e, fun y => ⟨∑ i, (D.c i * map e.alg (D.x i) ⬝ y) • D.x i, by
    simp only [map_sum, map_smul]; exact (O.map e).expand (D.map e) y⟩⟩

variable [AlgClosed R]

instance ClassSpace.finiteDimensional : FiniteDimensional ℝ (ClassSpace X R) := have ⟨_, _, _, _, O⟩ := exists_isOrigin k R; O.finite X

variable (X) in
theorem ClassSpace.bijective_map (e : R →ₒ[k] S) : Bijective (map (X := X) e.alg) :=
  have ⟨_, _, _, _, O⟩ := exists_isOrigin k R
  (O.nonempty_decomp X).some.bijective_map O e

end GaussianCohomology
