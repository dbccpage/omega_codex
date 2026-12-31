import Gln.ForMathlib.LinearAlgebra.BaseChange.RealSpan

noncomputable section

namespace Matrix

variable {ι κ : Type}

def vecEquiv (ι R : Type) [CommSemiring R] : Matrix ι ι R ≃ₗ[R] (ι × ι → R) :=
  .ofBijective ⟨⟨vec, vec_add⟩, vec_smul⟩ vec_bijective

@[simp]
theorem vecEquiv_apply {ι R : Type} [CommSemiring R] (a : Matrix ι ι R) : vecEquiv ι R a = vec a :=
  rfl

def spanOver {k : Type} [CommSemiring k] (R : Type) [CommSemiring R] [Algebra k R]
    (S : Set (Matrix ι ι k)) : Submodule R (Matrix ι ι R) :=
  Submodule.span R ((·.map (algebraMap k R)) '' S)

section Extension

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]

theorem mem_spanOver_iff_vec_mem {U : Submodule K (Matrix ι ι K)} {x : Matrix ι ι R} :
    x ∈ spanOver R (U : Set (Matrix ι ι K)) ↔
      x.vec ∈ (U.map (vecEquiv ι K).toLinearMap).piBaseChange R := by
  rw [spanOver, ← Submodule.apply_mem_span_image_iff_mem_span (vecEquiv ι R).injective]
  simp only [Submodule.piBaseChange, Submodule.map_coe, Set.image_image]
  rfl

variable [Fintype ι]

theorem mem_spanOver_iff {U : Submodule K (Matrix ι ι K)} {x : Matrix ι ι L} :
    x ∈ spanOver L (U : Set (Matrix ι ι K)) ↔ ∀ φ : L →ₗ[K] K, x.map φ ∈ U := by
  rw [mem_spanOver_iff_vec_mem, Submodule.mem_piBaseChange_iff_forall_comp_mem]
  exact forall_congr' fun φ ↦ (vecEquiv ι K).injective.mem_set_image (a := x.map φ)

variable [DecidableEq ι]

theorem spanOver_adjoin (S : Set (Matrix ι ι K)) :
    spanOver R (Algebra.adjoin K S : Set (Matrix ι ι K)) =
      (Algebra.adjoin R ((·.map (algebraMap K R)) '' S)).toSubmodule := by
  let μ : Matrix ι ι K →ₐ[K] Matrix ι ι R := (Algebra.ofId K R).mapMatrix
  change Submodule.span R ((Algebra.adjoin K S).map μ).toSubmonoid =
    (Algebra.adjoin R (μ '' S)).toSubmodule
  rw [← Algebra.adjoin_adjoin_of_tower K (μ '' S), Algebra.adjoin_eq_span, ← μ.map_adjoin]
  exact congrArg _ (congrArg SetLike.coe (Submonoid.closure_eq _).symm)

theorem mem_adjoin_of_map_mem {K' : Type} [Field K'] [Algebra K K'] {S : Set (Matrix ι ι K)}
    {a : Matrix ι ι K}
    (ha : a.map (algebraMap K K') ∈ Algebra.adjoin K' ((·.map (algebraMap K K')) '' S)) :
    a ∈ Algebra.adjoin K S := by
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := K'))
  have component : (a.map (algebraMap K K')).map φ ∈ Algebra.adjoin K S :=
    (mem_spanOver_iff (U := (Algebra.adjoin K S).toSubmodule)).1 ((spanOver_adjoin S).ge ha) φ
  simpa [Function.comp_def, Algebra.algebraMap_eq_smul_one, one] using component

end Extension

theorem map_num_eq_den_smul_map {κ κ' A : Type} [Fintype κ] [Fintype κ'] [Ring A] (π : ℚ →+* A)
    (f : Matrix κ κ' ℚ) : f.num.map ((↑) : ℤ → A) = f.den • f.map π := by
  ext p q
  have entry : (f.num p q : ℚ) = f.den * f p q := by
    rw [← f.num_div_den p q, mul_div_cancel₀ _ (mod_cast f.den_ne_zero)]
  simpa using congrArg π entry

end Matrix
