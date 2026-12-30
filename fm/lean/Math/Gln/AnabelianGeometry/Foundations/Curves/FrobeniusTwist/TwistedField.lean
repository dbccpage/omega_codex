import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.TwistedFieldSpan

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv

section Gen

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
include σ he

theorem span_of (S : Set F) (z : F) (hz : z ∈ Submodule.span k S) :
    e z ∈ Submodule.span k (e '' S) := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, he, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem span_iff (S : Set F) (y : F') :
    y ∈ Submodule.span k (e '' S) ↔ e.symm y ∈ Submodule.span k S := by
  constructor
  · intro hy
    have h := span_of e.symm σ.symm (he_symm e σ he) (e '' S) y hy
    have hS : e.symm '' (e '' S) = S := by
      rw [Set.image_image]; simp
    rwa [hS] at h
  · intro hy
    simpa using span_of e σ he S _ hy

theorem linearIndependent_map_semilinearEquiv {n : ℕ} (v : Fin n → F) (h : LinearIndependent k v) :
    LinearIndependent k (fun i => e (v i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have h1 : ∑ j, σ.symm (g j) • v j = 0 := by
    have := congrArg e.symm hg
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, he_symm e σ he, RingEquiv.symm_apply_apply]
  have := h _ h1 i
  simpa using this

theorem linearIndependent_iff_map_twist {n : ℕ} (v : Fin n → F) :
    LinearIndependent k v ↔ LinearIndependent k (fun i => e (v i)) :=
  ⟨linearIndependent_map_semilinearEquiv e σ he v, fun h => by simpa using linearIndependent_map_semilinearEquiv e.symm σ.symm (he_symm e σ he) _ h⟩

end Gen

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def TwF (C : Cv k Ω) (_τ : Ω ≃+* Ω) : Type := C.F

instance instFieldTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Field (TwF C τ) := inferInstanceAs (Field C.F)

instance instAlgTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Algebra Ω (TwF C τ) :=
  @RingHom.toAlgebra Ω (TwF C τ) _ _ ((algebraMap Ω C.F).comp τ.toRingHom)

instance instAlgKTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Algebra k (TwF C τ) :=
  ((algebraMap Ω (TwF C τ)).comp (algebraMap k Ω)).toAlgebra

instance instTowTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : IsScalarTower k Ω (TwF C τ) :=
  IsScalarTower.of_algebraMap_eq' rfl

def eT (C : Cv k Ω) (τ : Ω ≃+* Ω) : C.F ≃+* TwF C τ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem algebraMap_twistedField_apply (C : Cv k Ω) (τ : Ω ≃+* Ω) (a : Ω) :
    algebraMap Ω (TwF C τ) a = eT C τ (algebraMap Ω C.F (τ a)) := rfl

theorem eT_alg (C : Cv k Ω) (τ : Ω ≃+* Ω) (a : Ω) :
    eT C τ (algebraMap Ω C.F a) = algebraMap Ω (TwF C τ) (τ.symm a) := by
  rw [algebraMap_twistedField_apply, RingEquiv.apply_symm_apply]

theorem twistEquiv_algebraMap₂ (C : Cv k Ω) (τ : Ω ≃+* Ω) (τk : k ≃+* k)
    (hτk : ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (τk c)) (c : k) :
    eT C τ (algebraMap k C.F c) = algebraMap k (TwF C τ) (τk.symm c) := by
  have h1 : algebraMap k (TwF C τ) (τk.symm c) =
      algebraMap Ω (TwF C τ) (algebraMap k Ω (τk.symm c)) := rfl
  rw [h1, algebraMap_twistedField_apply, hτk, RingEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply k Ω C.F]

end PadicSections.G.TwistedFieldSpan
