import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace GaloisActionValuationRings

open HR

variable {K : Type} [Field K]

theorem act_mul (g g' : HE.GK K) (s : ValuationSubring (HE.Cl K)) :
    HE.act (g * g') s = HE.act g (HE.act g' s) := by
  ext a; rfl

theorem act_one (s : ValuationSubring (HE.Cl K)) : HE.act (1 : HE.GK K) s = s := by
  ext a; rfl

theorem act_inv (g : HE.GK K) (s : ValuationSubring (HE.Cl K)) : HE.act g⁻¹ (HE.act g s) = s := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_inv' (g : HE.GK K) (s : ValuationSubring (HE.Cl K)) : HE.act g (HE.act g⁻¹ s) = s := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem mem_act (g : HE.GK K) (s : ValuationSubring (HE.Cl K)) (a : HE.Cl K) :
    a ∈ HE.act g s ↔ g.symm a ∈ s := Iff.rfl

theorem vlt_comap {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F) (f : F' ≃+* F) (y : F') :
    (A.comap f.toRingHom).valuation y < 1 ↔ A.valuation (f y) < 1 := by
  rw [← not_le, ← not_le, ← map_one (A.comap f.toRingHom).valuation, ← map_one A.valuation,
    ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro h ⟨a, ha⟩
    refine h ⟨⟨f.symm a, show f (f.symm a) ∈ A by simp⟩, ?_⟩
    apply f.injective
    simpa using ha
  · rintro h ⟨a, ha⟩
    refine h ⟨⟨f a, a.2⟩, ?_⟩
    have := congrArg f ha
    simpa using this

theorem inert_conj (k h : HE.GK K) (s : ValuationSubring (HE.Cl K)) (hi : HE.InertAt h (HE.act k s)) :
    HE.InertAt (k⁻¹ * h * k) s := by
  obtain ⟨h1, h2⟩ := hi
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · have := h1 (k a)
    rw [mem_act, mem_act] at this
    simpa using this
  · have hka : k a ∈ HE.act k s := by rw [mem_act]; simpa using ha
    have := h2 (k a) hka
    have e : HE.act k s = s.comap (k.symm : HE.Cl K ≃+* HE.Cl K).toRingHom := rfl
    rw [e, vlt_comap] at this
    have e2 : (k.symm : HE.Cl K ≃+* HE.Cl K) (h (k a) - k a) = (k⁻¹ * h * k) a - a := by
      simp [AlgEquiv.mul_apply]
    rwa [e2] at this

theorem constants_stable_under_galois (g : HE.GK K) (p : ℕ) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  have hle : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    refine Subfield.closure_le.2 fun y hy => ?_
    obtain ⟨n, hn, hy⟩ := hy
    exact Subfield.subset_closure ⟨n, hn, by
      show (g : HE.Cl K →+* HE.Cl K) y ^ (p ^ n) = (g : HE.Cl K →+* HE.Cl K) y
      rw [← map_pow, hy]⟩
  exact hle hx

def kAct (p : ℕ) (g : HE.GK K) : kF (K := K) p ≃+* kF (K := K) p where
  toFun x := ⟨g (x : HE.Cl K), constants_stable_under_galois g p x.2⟩
  invFun x := ⟨g.symm (x : HE.Cl K), constants_stable_under_galois g.symm p x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : HE.Cl K))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : HE.Cl K))
  map_mul' x y := Subtype.ext (map_mul g (x : HE.Cl K) y)
  map_add' x y := Subtype.ext (map_add g (x : HE.Cl K) y)

@[simp] theorem kAct_val (p : ℕ) (g : HE.GK K) (x : kF (K := K) p) : ((kAct p g x : kF (K := K) p) : HE.Cl K) = g (x : HE.Cl K) := rfl

section Conj

variable {E Q : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Q] (π : E →* Q)

def conjKernelEquiv (e : E) : π.ker ≃* π.ker where
  toFun x := ⟨e * x * e⁻¹, by have := MonoidHom.mem_ker.1 x.2; simp [MonoidHom.mem_ker, this]⟩
  invFun x := ⟨e⁻¹ * x * e, by have := MonoidHom.mem_ker.1 x.2; simp [MonoidHom.mem_ker, this]⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

def continuousConjKernel (e : E) : π.ker ≃ₜ* π.ker :=
  { conjKernelEquiv π e with
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _ }

@[simp] theorem coe_continuousConjKernel (e : E) (x : π.ker) : ((continuousConjKernel π e x : π.ker) : E) = e * x * e⁻¹ := rfl

end Conj

end GaloisActionValuationRings
end G
end PadicSections
