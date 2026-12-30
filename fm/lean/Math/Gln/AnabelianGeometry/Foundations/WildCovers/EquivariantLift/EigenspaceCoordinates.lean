import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.EigenspaceDecomposition

open Matrix Finset

namespace PadicSections
namespace Y

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem rootOfUnityEigenProjection_mem (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n)
    (hζ : ζ ^ n = 1) (hD : D ^ n = 1) (u : Fin d → ι → K)
    (hsp : ∀ v, D *ᵥ v = ζ ^ a.val • v → v ∈ Submodule.span K (Set.range u)) (v : ι → K) :
    RootOfUnityEigenProjection n ζ D a *ᵥ v ∈ Submodule.span K (Set.range u) := by
  apply hsp
  rw [Matrix.mulVec_mulVec, mul_rootOfUnityEigenProjection n ζ D a hζ hD, Matrix.smul_mulVec]

noncomputable def EigenProjectionCoordinate (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n)
    (hζ : ζ ^ n = 1) (hD : D ^ n = 1) (u : Fin d → ι → K) (hli : LinearIndependent K u)
    (hsp : ∀ v, D *ᵥ v = ζ ^ a.val • v → v ∈ Submodule.span K (Set.range u)) (i : Fin d) :
    (ι → K) →ₗ[K] K :=
  ((Module.Basis.span hli).coord i).comp (LinearMap.codRestrict (Submodule.span K (Set.range u))
    (Matrix.toLin' (RootOfUnityEigenProjection n ζ D a)) (fun v => rootOfUnityEigenProjection_mem n ζ D a hζ hD u hsp v))

noncomputable def EigenlineProjection (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n)
    (hζ : ζ ^ n = 1) (hD : D ^ n = 1) (u : Fin d → ι → K) (hli : LinearIndependent K u)
    (hsp : ∀ v, D *ᵥ v = ζ ^ a.val • v → v ∈ Submodule.span K (Set.range u)) (i : Fin d) :
    Matrix ι ι K :=
  LinearMap.toMatrix' ((EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i).smulRight (u i))

section
variable (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n)
    (hζ : ζ ^ n = 1) (hD : D ^ n = 1) (u : Fin d → ι → K) (hli : LinearIndependent K u)
    (hsp : ∀ v, D *ᵥ v = ζ ^ a.val • v → v ∈ Submodule.span K (Set.range u))

theorem eigenProjectionCoordinate_apply (i : Fin d) (v : ι → K) :
    EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i v =
      (Module.Basis.span hli).repr ⟨RootOfUnityEigenProjection n ζ D a *ᵥ v, rootOfUnityEigenProjection_mem n ζ D a hζ hD u hsp v⟩ i :=
  rfl

theorem eigenlineProjection_mulVec (i : Fin d) (v : ι → K) :
    EigenlineProjection n ζ D a hζ hD u hli hsp i *ᵥ v = EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i v • u i := by
  unfold EigenlineProjection
  rw [LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply]

theorem eigenProjectionCoordinate_spec (v : ι → K) :
    ∑ i, EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i v • u i = RootOfUnityEigenProjection n ζ D a *ᵥ v := by
  have h := (Module.Basis.span hli).sum_repr
    ⟨RootOfUnityEigenProjection n ζ D a *ᵥ v, rootOfUnityEigenProjection_mem n ζ D a hζ hD u hsp v⟩
  have h2 := congrArg Subtype.val h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coe_span_apply] at h2
  simp only [eigenProjectionCoordinate_apply]
  exact h2

theorem sum_hp : ∑ i, EigenlineProjection n ζ D a hζ hD u hli hsp i = RootOfUnityEigenProjection n ζ D a := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [Matrix.sum_mulVec]
  simp_rw [eigenlineProjection_mulVec]
  exact eigenProjectionCoordinate_spec n ζ D a hζ hD u hli hsp v

theorem G_hp (G : Matrix ι ι K) (i : Fin d) (l : K) (hG : G *ᵥ u i = l • u i) :
    G * EigenlineProjection n ζ D a hζ hD u hli hsp i = l • EigenlineProjection n ζ D a hζ hD u hli hsp i := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, eigenlineProjection_mulVec, Matrix.mulVec_smul, hG, Matrix.smul_mulVec,
    eigenlineProjection_mulVec, smul_comm]

theorem eigenProjectionCoordinate_G (G : Matrix ι ι K) (l : Fin d → K) (hGD : G * D = D * G)
    (hG : ∀ j, G *ᵥ u j = l j • u j) (i : Fin d) (v : ι → K) :
    EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i (G *ᵥ v) =
      l i * EigenProjectionCoordinate n ζ D a hζ hD u hli hsp i v := by
  rw [eigenProjectionCoordinate_apply]
  have e : (⟨RootOfUnityEigenProjection n ζ D a *ᵥ (G *ᵥ v), rootOfUnityEigenProjection_mem n ζ D a hζ hD u hsp _⟩ :
      Submodule.span K (Set.range u)) =
      ∑ j, (l j * EigenProjectionCoordinate n ζ D a hζ hD u hli hsp j v) • Module.Basis.span hli j := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coe_span_apply]
    rw [Matrix.mulVec_mulVec, ← rootOfUnityEigenProjection_comm n ζ D G a hGD, ← Matrix.mulVec_mulVec,
      ← eigenProjectionCoordinate_spec n ζ D a hζ hD u hli hsp v, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hG, smul_smul, mul_comm]
  rw [e, Module.Basis.repr_sum_self]

theorem eigenlineProjection_G (G : Matrix ι ι K) (l : Fin d → K) (hGD : G * D = D * G)
    (hG : ∀ j, G *ᵥ u j = l j • u j) (i : Fin d) :
    EigenlineProjection n ζ D a hζ hD u hli hsp i * G = l i • EigenlineProjection n ζ D a hζ hD u hli hsp i := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, eigenlineProjection_mulVec, eigenProjectionCoordinate_G n ζ D a hζ hD u hli hsp G l hGD hG,
    Matrix.smul_mulVec, eigenlineProjection_mulVec, mul_smul]

theorem mul_eigenlineProjection_block_mul_eq_smul (G G' X : Matrix ι ι K) (l l' : Fin d → K) (hG'D : G' * D = D * G')
    (hG : ∀ j, G *ᵥ u j = l j • u j) (hG' : ∀ j, G' *ᵥ u j = l' j • u j) (i i' : Fin d) :
    G * (EigenlineProjection n ζ D a hζ hD u hli hsp i * X * EigenlineProjection n ζ D a hζ hD u hli hsp i') * G' =
      (l i * l' i') •
        (EigenlineProjection n ζ D a hζ hD u hli hsp i * X * EigenlineProjection n ζ D a hζ hD u hli hsp i') := by
  have e : G * (EigenlineProjection n ζ D a hζ hD u hli hsp i * X * EigenlineProjection n ζ D a hζ hD u hli hsp i') *
      G' = (G * EigenlineProjection n ζ D a hζ hD u hli hsp i) * X *
        (EigenlineProjection n ζ D a hζ hD u hli hsp i' * G') := by
    simp only [Matrix.mul_assoc]
  rw [e, G_hp n ζ D a hζ hD u hli hsp G i (l i) (hG i),
    eigenlineProjection_G n ζ D a hζ hD u hli hsp G' l' hG'D hG' i', Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

theorem rootOfUnityEigenProjection_split (X : Matrix ι ι K) :
    RootOfUnityEigenProjection n ζ D a * X * RootOfUnityEigenProjection n ζ D a =
      ∑ i, ∑ i', EigenlineProjection n ζ D a hζ hD u hli hsp i * X * EigenlineProjection n ζ D a hζ hD u hli hsp i' := by
  rw [← sum_hp n ζ D a hζ hD u hli hsp, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

end

end Y
end PadicSections
