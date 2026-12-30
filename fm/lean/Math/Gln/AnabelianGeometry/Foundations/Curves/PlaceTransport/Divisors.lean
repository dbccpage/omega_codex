import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.Degree

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N N' : Type} [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N']
  {thK : k ≃+* k} {th : N ≃+* N'}
  (hth : ∀ c, th (algebraMap k N c) = algebraMap k N' (thK c))

include hth

theorem semilinearPlaceMap_inj : Function.Injective (semilinearPlaceMap thK th hth) := by
  intro V W h
  apply Subtype.ext
  ext x
  rw [semilinearPlaceMap_carries hth V x, h, ← semilinearPlaceMap_carries hth W x]

theorem semilinearPlaceMap_surj (W : HPlace k N') : ∃ V, semilinearPlaceMap thK th hth V = W := by
  refine ⟨semilinearPlaceMap thK.symm th.symm (semilinearPlaceMap_symm hth) W, ?_⟩
  symm
  apply semilinearPlaceMap_eq hth
  intro x
  rw [semilinearPlaceMap_mem (semilinearPlaceMap_symm hth)]
  simp

def semilinearDivisorMap : HDiv k N →+ HDiv k N' := Finsupp.mapDomain.addMonoidHom (semilinearPlaceMap thK th hth)

theorem semilinearDivisorMap_apply (D : HDiv k N) (V : HPlace k N) :
    semilinearDivisorMap hth D (semilinearPlaceMap thK th hth V) = D V := by
  simp only [semilinearDivisorMap, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective (semilinearPlaceMap_inj hth) D V

theorem semilinearDivisorMap_single (V : HPlace k N) (n : ℤ) :
    semilinearDivisorMap hth (Finsupp.single V n) = Finsupp.single (semilinearPlaceMap thK th hth V) n := by
  simp [semilinearDivisorMap, Finsupp.mapDomain_single]

theorem semilinearDivisorMap_deg (D : HDiv k N) : (semilinearDivisorMap hth D).deg = D.deg := by
  simp only [semilinearDivisorMap, Finsupp.mapDomain.addMonoidHom_apply, HDiv.deg]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [semilinearPlaceMap_deg hth]

theorem semilinearDivisorMap_nonneg {D : HDiv k N} (hD : 0 ≤ D) : 0 ≤ semilinearDivisorMap hth D := by
  intro W
  obtain ⟨V, rfl⟩ := semilinearPlaceMap_surj hth W
  rw [semilinearDivisorMap_apply]
  exact hD V

theorem semilinearDivisorMap_inL {D : HDiv k N} {f : N'} (h : InL (semilinearDivisorMap hth D) f) :
    InL D (th.symm f) := by
  intro V t ht
  have h1 := h (semilinearPlaceMap thK th hth V) (th t) (semilinearPlaceMap_unif hth V ht)
  rw [semilinearDivisorMap_apply, ← map_zpow₀, ← map_zpow₀, semilinearPlaceMap_le_iff hth] at h1
  simpa [map_zpow₀] using h1

theorem semilinearDivisorMap_LSp {D : HDiv k N} (h : LSp D = ⊥) : LSp (semilinearDivisorMap hth D) = ⊥ := by
  unfold LSp at *
  rw [Submodule.span_eq_bot] at *
  intro f hf
  have := h _ (semilinearDivisorMap_inL hth hf)
  simpa using this

theorem semilinearDivisorMap_mem_Prin {D : HDiv k N} (hD : D ∈ Prin k N) : semilinearDivisorMap hth D ∈ Prin k N' := by
  obtain ⟨f, hf, hfD⟩ := hD
  refine ⟨th f, by simpa using hf, fun W t ht => ?_⟩
  obtain ⟨V, rfl⟩ := semilinearPlaceMap_surj hth W
  rw [semilinearDivisorMap_apply, ← map_zpow₀, semilinearPlaceMap_eq_iff hth, map_zpow₀, RingEquiv.symm_apply_apply]
  simpa [map_zpow₀] using hfD V _ (semilinearPlaceMap_unif_of hth V ht)

theorem semilinearDivisorMap_mem_reducedTorsionDivisors {x : HPlace k N} {M : ℕ} {E : HDiv k N} (hE : E ∈ reducedTorsionDivisors x M) :
    semilinearDivisorMap hth E ∈ reducedTorsionDivisors (semilinearPlaceMap thK th hth x) M := by
  obtain ⟨h0, hL, hP⟩ := hE
  refine ⟨semilinearDivisorMap_nonneg hth h0, ?_, ?_⟩
  · have := semilinearDivisorMap_LSp hth hL
    rwa [map_sub, semilinearDivisorMap_single] at this
  · have := semilinearDivisorMap_mem_Prin hth hP
    rwa [divisorShiftAt, map_zsmul, map_sub, map_zsmul, semilinearDivisorMap_single, ← semilinearDivisorMap_deg hth E] at this

theorem semilinearPlaceMap_mem_torsionSupport {Cu : Set (HPlace k N)} {Cu' : Set (HPlace k N')}
    (hC : ∀ V V', carriesPlace₃ th V V' → (V ∈ Cu ↔ V' ∈ Cu')) (M : ℕ) {V : HPlace k N}
    (hV : V ∈ torsionSupport Cu M) : semilinearPlaceMap thK th hth V ∈ torsionSupport Cu' M := by
  obtain ⟨hVC, x, hx, E, hE, hEV⟩ := hV
  refine ⟨fun h => hVC ((hC _ _ (semilinearPlaceMap_carries hth V)).2 h), semilinearPlaceMap thK th hth x,
    (hC _ _ (semilinearPlaceMap_carries hth x)).1 hx, semilinearDivisorMap hth E, semilinearDivisorMap_mem_reducedTorsionDivisors hth hE, ?_⟩
  rwa [semilinearDivisorMap_apply]

end MarkedCurveModel
end G
end PadicSections
