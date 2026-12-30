import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Lifts
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace DivisorPushAutomorphism

open PadicSections.B

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem push_push_inv (s : ConstantPreservingAut₃ Ω F) (X : HDiv Ω F) :
    HDiv.push s.inv (HDiv.push s X) = X := by
  have h : HPlace.push s.inv ∘ HPlace.push s = id := funext fun V => HPlace.inv_push s V
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, h,
    Finsupp.mapDomain_id]

theorem inL_push (s : ConstantPreservingAut₃ Ω F) {X : HDiv Ω F} {f : F} (hf : InL X f) :
    InL (HDiv.push s X) (s.σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff, RingEquiv.symm_apply_apply, map_zpow₀,
    map_zpow₀]
  exact hf V _ (IsUnif.of_push s V ht)

theorem mem_riemannRochSpace_iff_mem_push (s : ConstantPreservingAut₃ Ω F) (X : HDiv Ω F) (f : F) :
    f ∈ LSp X ↔ s.σ f ∈ LSp (HDiv.push s X) := by
  rw [FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃, FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
  refine ⟨inL_push s, fun h => ?_⟩
  have := inL_push s.inv h
  rw [push_push_inv] at this
  simpa [ConstantPreservingAut₃.inv] using this

theorem unif_push (s : ConstantPreservingAut₃ Ω F) {V : HPlace Ω F} {t : F} (ht : IsUnif V t) :
    IsUnif (HPlace.push s V) (s.σ t) := by
  have h := IsUnif.of_push s.inv (HPlace.push s V) (t := t) (by rw [HPlace.inv_push]; exact ht)
  simpa [ConstantPreservingAut₃.inv] using h

theorem deg_push (s : ConstantPreservingAut₃ Ω F) (D : HDiv Ω F) : (HDiv.push s D).deg = D.deg := by
  unfold HDiv.deg HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  congr 1
  funext V n
  rw [placeDegreeAutInvariant_holds Ω F s V]

def jEq (s : ConstantPreservingAut₃ Ω F) (X : HDiv Ω F) : LSp X ≃+ LSp (HDiv.push s X) where
  toFun m := ⟨s.σ m, (mem_riemannRochSpace_iff_mem_push s X m).1 m.2⟩
  invFun m := ⟨s.σ.symm m, (mem_riemannRochSpace_iff_mem_push s X _).2 (by rw [RingEquiv.apply_symm_apply]; exact m.2)⟩
  left_inv m := by ext; simp
  right_inv m := by ext; simp
  map_add' a b := by ext; simp

theorem finrank_push (s : ConstantPreservingAut₃ Ω F) (i : Ω ≃+* Ω)
    (hs : ∀ a : Ω, s.σ (algebraMap Ω F a) = algebraMap Ω F (i a)) (X : HDiv Ω F) :
    Module.finrank Ω (LSp (HDiv.push s X)) = Module.finrank Ω (LSp X) := by
  have h := rank_eq_of_equiv_equiv (R := Ω) (R' := Ω) i (jEq s X) i.bijective (fun r m => by
    ext
    change s.σ (r • (m : F)) = i r • s.σ (m : F)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hs])
  unfold Module.finrank
  rw [h]

end DivisorPushAutomorphism
end PadicSections.G.ThetaVarieties
