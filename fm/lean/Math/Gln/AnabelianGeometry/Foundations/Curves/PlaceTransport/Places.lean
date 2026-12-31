import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.TorsionDivisors

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N N' : Type} [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N']

theorem semilinearPlaceMap_symm {thK : k ≃+* k} {th : N ≃+* N'}
    (hth : ∀ c, th (algebraMap k N c) = algebraMap k N' (thK c)) (c : k) :
    th.symm (algebraMap k N' c) = algebraMap k N (thK.symm c) := by
  rw [RingEquiv.symm_apply_eq, hth, RingEquiv.apply_symm_apply]

def semilinearPlaceMap (thK : k ≃+* k) (th : N ≃+* N')
    (hth : ∀ c, th (algebraMap k N c) = algebraMap k N' (thK c)) (V : HPlace k N) : HPlace k N' :=
  ⟨V.1.comap th.symm.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      change th.symm (algebraMap k N' c) ∈ V.1
      rw [semilinearPlaceMap_symm hth]; exact V.2.1 _,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : th y ∈ V.1.comap th.symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1)⟩

variable {thK : k ≃+* k} {th : N ≃+* N'}
  (hth : ∀ c, th (algebraMap k N c) = algebraMap k N' (thK c))

include hth

theorem semilinearPlaceMap_mem (V : HPlace k N) (y : N') :
    y ∈ (semilinearPlaceMap thK th hth V).1 ↔ th.symm y ∈ V.1 := ValuationSubring.mem_comap

theorem semilinearPlaceMap_carries (V : HPlace k N) : carriesPlace₃ th V (semilinearPlaceMap thK th hth V) := by
  intro x
  rw [semilinearPlaceMap_mem hth]; simp

theorem semilinearPlaceMap_eq (V : HPlace k N) (V' : HPlace k N') (h : carriesPlace₃ th V V') :
    V' = semilinearPlaceMap thK th hth V := by
  apply Subtype.ext
  ext y
  rw [semilinearPlaceMap_mem hth, h (th.symm y)]; simp

theorem semilinearPlaceMap_le_iff (V : HPlace k N) (a b : N') :
    (semilinearPlaceMap thK th hth V).1.valuation a ≤ (semilinearPlaceMap thK th hth V).1.valuation b ↔
      V.1.valuation (th.symm a) ≤ V.1.valuation (th.symm b) := by
  have e : ((semilinearPlaceMap thK th hth V).1.valuation).IsEquiv
      (V.1.valuation.comap th.symm.toRingHom) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff]
    exact ValuationSubring.mem_comap
  have := e a b
  simpa using this

theorem semilinearPlaceMap_lt_iff (V : HPlace k N) (a b : N') :
    (semilinearPlaceMap thK th hth V).1.valuation a < (semilinearPlaceMap thK th hth V).1.valuation b ↔
      V.1.valuation (th.symm a) < V.1.valuation (th.symm b) := by
  rw [← not_le, ← not_le, semilinearPlaceMap_le_iff hth]

theorem semilinearPlaceMap_eq_iff (V : HPlace k N) (a b : N') :
    (semilinearPlaceMap thK th hth V).1.valuation a = (semilinearPlaceMap thK th hth V).1.valuation b ↔
      V.1.valuation (th.symm a) = V.1.valuation (th.symm b) :=
  ⟨fun h => le_antisymm ((semilinearPlaceMap_le_iff hth V a b).1 h.le) ((semilinearPlaceMap_le_iff hth V b a).1 h.ge),
    fun h => le_antisymm ((semilinearPlaceMap_le_iff hth V a b).2 h.le) ((semilinearPlaceMap_le_iff hth V b a).2 h.ge)⟩

theorem semilinearPlaceMap_unif (V : HPlace k N) {t : N} (ht : IsUnif V t) :
    IsUnif (semilinearPlaceMap thK th hth V) (th t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · have h : (semilinearPlaceMap thK th hth V).1.valuation (th t) < (semilinearPlaceMap thK th hth V).1.valuation 1 := by
      rw [semilinearPlaceMap_lt_iff hth]; simpa using ht.1
    simpa using h
  · have h1 : (semilinearPlaceMap thK th hth V).1.valuation b < (semilinearPlaceMap thK th hth V).1.valuation 1 := by
      simpa using hb
    rw [semilinearPlaceMap_lt_iff hth] at h1
    have h2 := ht.2 (th.symm b) (by simpa using h1)
    rw [semilinearPlaceMap_le_iff hth]; simpa using h2

theorem semilinearPlaceMap_unif_of (V : HPlace k N) {t : N'} (ht : IsUnif (semilinearPlaceMap thK th hth V) t) :
    IsUnif V (th.symm t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · have h := (semilinearPlaceMap_lt_iff hth V t 1).1 (by simpa using ht.1)
    simpa using h
  · have h1 : (semilinearPlaceMap thK th hth V).1.valuation (th b) < (semilinearPlaceMap thK th hth V).1.valuation 1 := by
      rw [semilinearPlaceMap_lt_iff hth]; simpa using hb
    have h2 := ht.2 (th b) (by simpa using h1)
    have h3 := (semilinearPlaceMap_le_iff hth V (th b) t).1 h2
    simpa using h3

end MarkedCurveModel
end G
end PadicSections
