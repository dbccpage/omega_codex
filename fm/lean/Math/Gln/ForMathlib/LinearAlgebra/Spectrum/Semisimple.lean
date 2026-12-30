import Gln.ForMathlib.LinearAlgebra.Nilpotent.Series

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Module.End.IsSemisimple.apply_eq_zero_of_apply_apply {f : Module.End K V}
    (hf : f.IsSemisimple) {v : V} (zero : f (f v) = 0) : f v = 0 := by
  have mem : v ∈ f.genEigenspace 0 (2 : ℕ) := mem_genEigenspace_nat.2 (by simpa [sq])
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by simp)] at mem
  simpa using mem

theorem Module.End.IsSemisimple.of_injective {f : End K V} {g : End K W} {T : V →ₗ[K] W}
    (injective : Function.Injective T) (eq : ∀ v, T (f v) = g (T v)) (hg : g.IsSemisimple) :
    f.IsSemisimple :=
  have : IsSemisimpleModule (Polynomial K) (AEval' g) := hg
  IsSemisimpleModule.of_injective (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x ↦ by simp [AEval'.X_smul_of, eq]) injective

theorem Matrix.isSemisimple_of_mul_eq_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι K}
    {N : Matrix κ κ K} {φ : Matrix ι κ K} (injective : Function.Injective φ.mulVec)
    (eq : M * φ = φ * N) (semisimple : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple N.mulVecLin :=
  .of_injective (T := φ.mulVecLin) injective (by simp [eq]) semisimple
