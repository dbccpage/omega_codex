import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section conj
variable {R R' M N : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]

theorem pow_conj' (φ : M ≃+ N) (u : M →ₗ[R] M) (v : N →ₗ[R'] N) (h : ∀ x, φ (u x) = v (φ x)) (k : ℕ) (x : M) :
    φ ((u ^ k) x) = (v ^ k) (φ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

theorem range_conj (φ : M ≃+ N) (u : M →ₗ[R] M) (v : N →ₗ[R'] N) (h : ∀ x, φ (u x) = v (φ x)) (y : N) :
    y ∈ LinearMap.range v ↔ φ.symm y ∈ LinearMap.range u := by
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨φ.symm x, φ.injective ?_⟩
    rw [h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  · rintro ⟨x, hx⟩
    refine ⟨φ x, ?_⟩
    rw [← h, hx, AddEquiv.apply_symm_apply]

theorem fittingInvertiblePart_conj (φ : M ≃+ N) (u : M →ₗ[R] M) (v : N →ₗ[R'] N) (h : ∀ x, φ (u x) = v (φ x)) (y : N) :
    y ∈ fittingInvertiblePart v ↔ φ.symm y ∈ fittingInvertiblePart u := by
  simp only [fittingInvertiblePart, Submodule.mem_iInf]
  exact forall_congr' fun k => range_conj φ (u ^ k) (v ^ k) (pow_conj' φ u v h k) y

theorem ker_pow_mono {K : Type} [AddCommGroup K] [Module R K] (u : K →ₗ[R] K) :
    Monotone fun k : ℕ => LinearMap.ker (u ^ k) := by
  intro a b hab x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]

theorem fittingNilpotentPart_conj (φ : M ≃+ N) (u : M →ₗ[R] M) (v : N →ₗ[R'] N) (h : ∀ x, φ (u x) = v (φ x)) (y : N) :
    y ∈ fittingNilpotentPart v ↔ φ.symm y ∈ fittingNilpotentPart u := by
  simp only [fittingNilpotentPart]
  rw [Submodule.mem_iSup_of_directed _ (ker_pow_mono v).directed_le,
    Submodule.mem_iSup_of_directed _ (ker_pow_mono u).directed_le]
  refine exists_congr fun k => ?_
  simp only [LinearMap.mem_ker]
  constructor
  · intro hk
    apply φ.injective
    rw [pow_conj' φ u v h, AddEquiv.apply_symm_apply, hk, map_zero]
  · intro hk
    have := congrArg φ hk
    rwa [pow_conj' φ u v h, AddEquiv.apply_symm_apply, map_zero] at this
end conj
end ArtinGaloisProofs.FiniteModelGluing
