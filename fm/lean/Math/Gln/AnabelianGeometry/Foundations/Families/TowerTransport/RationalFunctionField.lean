import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.ValuationComap

noncomputable section

namespace PadicSections
namespace G
namespace RatFuncConstantsAut

open B HR

variable {K : Type} [Field K]

private theorem galois_map_mem_constants (p : ℕ) (g : HE.GK K) (x : HE.Cl K) (hx : x ∈ kF (K := K) p) :
    g x ∈ kF (K := K) p := by
  have h : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    refine Subfield.closure_le.mpr ?_
    rintro y ⟨m, hm, hy⟩
    show g y ∈ kF (K := K) p
    exact Subfield.subset_closure ⟨m, hm, by rw [← map_pow, hy]⟩
  exact h hx

def sig (p : ℕ) (g : HE.GK K) : kF (K := K) p ≃+* kF (K := K) p where
  toFun x := ⟨g x, galois_map_mem_constants p g x x.2⟩
  invFun x := ⟨g.symm x, galois_map_mem_constants p g.symm x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem sig_coe (p : ℕ) (g : HE.GK K) (x : kF (K := K) p) : ((sig p g x : kF (K := K) p) : HE.Cl K) = g x :=
  rfl

variable {k : Type} [Field k]

def ratFuncConstantsEquiv (σ : k ≃+* k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)

theorem ratFuncConstantsEquiv_X (σ : k ≃+* k) : ratFuncConstantsEquiv σ RatFunc.X = RatFunc.X := by
  rw [ratFuncConstantsEquiv, ← RatFunc.algebraMap_X, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem ratFuncConstantsEquiv_C (σ : k ≃+* k) (c : k) :
    ratFuncConstantsEquiv σ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ c) := by
  rw [ratFuncConstantsEquiv, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem symm_X (τ : RatFunc k ≃+* RatFunc k) (hX : τ RatFunc.X = RatFunc.X) :
    τ.symm RatFunc.X = RatFunc.X := by
  rw [RingEquiv.symm_apply_eq, hX]

theorem symm_C (σ : k ≃+* k) (τ : RatFunc k ≃+* RatFunc k)
    (hC : ∀ c, τ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ c)) (c : k) :
    τ.symm (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, hC, RingEquiv.apply_symm_apply]

theorem place (σ : k ≃+* k) (τ : RatFunc k ≃+* RatFunc k) (hX : τ RatFunc.X = RatFunc.X)
    (hC : ∀ c, τ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ c))
    {n : ℕ} (b b' : Fin n → Option k) (hb : ∀ i, b' i = Option.map σ (b i))
    (V : ValuationSubring (RatFunc k)) (hV : ∃ P ∈ ptS b, P.1 = V) :
    ∃ P' ∈ ptS b', P'.1 = V.comap (τ.symm : RatFunc k →+* RatFunc k) := by
  obtain ⟨P, ⟨i, hi⟩, rfl⟩ := hV
  let P' : HPlace k (RatFunc k) := ⟨P.1.comap (τ.symm : RatFunc k →+* RatFunc k), fun c => by
      rw [ValuationSubring.mem_comap]
      change τ.symm (algebraMap k (RatFunc k) c) ∈ P.1
      rw [symm_C σ τ hC]
      exact P.2.1 _, ValuationComapStrict.comap_ne_top P.1 τ.symm P.2.2⟩
  refine ⟨P', ⟨i, ?_⟩, rfl⟩
  rw [hb i]
  rcases hbi : b i with _ | c
  · rw [hbi] at hi
    change 1 < P.1.valuation RatFunc.X at hi
    change 1 < (P.1.comap (τ.symm : RatFunc k →+* RatFunc k)).valuation RatFunc.X
    rw [ValuationComapStrict.comap_one_lt]
    change 1 < P.1.valuation (τ.symm RatFunc.X)
    rw [symm_X τ hX]
    exact hi
  · rw [hbi] at hi
    change P.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 at hi
    change (P.1.comap (τ.symm : RatFunc k →+* RatFunc k)).valuation
      (RatFunc.X - algebraMap k (RatFunc k) (σ c)) < 1
    rw [ValuationComapStrict.comap_lt_one]
    change P.1.valuation (τ.symm (RatFunc.X - algebraMap k (RatFunc k) (σ c))) < 1
    rw [map_sub, symm_X τ hX, symm_C σ τ hC, RingEquiv.symm_apply_apply]
    exact hi

end RatFuncConstantsAut
end G
end PadicSections
