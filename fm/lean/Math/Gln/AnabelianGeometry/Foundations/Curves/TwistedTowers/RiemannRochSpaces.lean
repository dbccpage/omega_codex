import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PlacesAndDivisors

noncomputable section

namespace PadicSections.G.RiemannRochSpaceTransport

open PadicSections.B PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv

section R

variable {k M M₁ : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M₁] [Module k M₁]

theorem finrank_eq (σ : k ≃+* k) (j : M ≃+ M₁) (hc : ∀ (c : k) (m : M), j (c • m) = σ c • j m) :
    Module.finrank k M = Module.finrank k M₁ := by
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv σ j σ.bijective hc]

theorem finite_iff (σ : k ≃+* k) (j : M ≃+ M₁) (hc : ∀ (c : k) (m : M), j (c • m) = σ c • j m) :
    Module.Finite k M ↔ Module.Finite k M₁ := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff,
    rank_eq_of_equiv_equiv σ j σ.bijective hc]

end R

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

def riemannRochSubmodule (D : HDiv k F) : Submodule k F where
  carrier := {f | InL D f}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {a b} ha hb V t ht =>
    (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))
  smul_mem' := fun c a ha V t ht => by
    simp only [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

theorem mem_riemannRochSpace_iff_inL (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  have : LSp D = riemannRochSubmodule D := by
    unfold LSp
    exact Submodule.span_eq (riemannRochSubmodule D)
  rw [this]; rfl

variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

def lj (D : HDiv k F) : LSp D ≃+ LSp (dm e σ he D) where
  toFun x := ⟨e x, (mem_riemannRochSpace_iff_inL _ _).2 ((inRiemannRochSpace_divisorMap_iff e σ he _ _).1 ((mem_riemannRochSpace_iff_inL _ _).1 x.2))⟩
  invFun y := ⟨e.symm y, (mem_riemannRochSpace_iff_inL _ _).2 ((inRiemannRochSpace_divisorMap_iff e σ he _ _).2 (by
    simpa using (mem_riemannRochSpace_iff_inL _ _).1 y.2))⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem lj_semilinear_smul (D : HDiv k F) (c : k) (x : LSp D) : lj e σ he D (c • x) = σ c • lj e σ he D x := by
  apply Subtype.ext
  change e (c • (x : F)) = σ c • e (x : F)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, he]

theorem finrank_riemannRochSpace_divisorMap (D : HDiv k F) :
    Module.finrank k (LSp (dm e σ he D)) = Module.finrank k (LSp D) :=
  (finrank_eq σ (lj e σ he D) (lj_semilinear_smul e σ he D)).symm

theorem finiteDimensional_riemannRochSpace_divisorMap_iff (D : HDiv k F) :
    FiniteDimensional k (LSp (dm e σ he D)) ↔ FiniteDimensional k (LSp D) :=
  (finite_iff σ (lj e σ he D) (lj_semilinear_smul e σ he D)).symm

end PadicSections.G.RiemannRochSpaceTransport
