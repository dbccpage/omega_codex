import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

noncomputable section

namespace PadicSections
namespace G
namespace AutActionConstantPlaces

open B V

section

variable {Om F G : Type} [Field Om] [Field F] [Algebra Om F] [Group G] (act : G → ConstantPreservingAut₃ Om F)

theorem act_one (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)) (z : F) :
    (act 1).σ z = z := by
  apply (act 1).σ.injective
  rw [← hc, one_mul]

theorem symm_mul (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)) (σ τ : G)
    (x : F) : (act (σ * τ)).σ.symm x = (act τ).σ.symm ((act σ).σ.symm x) := by
  rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem hPlace_push_act_mul (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)) (σ τ : G)
    (V : HPlace Om F) :
    HPlace.push (act (σ * τ)) V = HPlace.push (act σ) (HPlace.push (act τ) V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [symm_mul act hc]

theorem hPlace_push_act_one (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z))
    (V : HPlace Om F) : HPlace.push (act 1) V = V := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [((act 1).σ.symm_apply_eq).2 (act_one act hc x).symm]

theorem div_mul (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)) (σ τ : G)
    (D : HDiv Om F) :
    HDiv.push (act (σ * τ)) D = HDiv.push (act σ) (HDiv.push (act τ) D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact hPlace_push_act_mul act hc σ τ V

theorem div_one (hc : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z))
    (D : HDiv Om F) : HDiv.push (act 1) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : HPlace.push (act 1) = id := funext fun V => hPlace_push_act_one act hc V
  rw [this, Finsupp.mapDomain_id]

omit [Group G] in
theorem push_at (s : ConstantPreservingAut₃ Om F) (D : HDiv Om F) {W : HPlace Om F} (hW : HPlace.push s W = W) :
    HDiv.push s D W = D W := by
  have := HDiv.push_apply s D W
  rwa [hW] at this

end

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F] [Algebra Om F]

theorem con_push (s : ConstantPreservingAut₃ Om F) (cP : HPlace k K → HPlace Om F)
    (hs : ∀ P, HPlace.push s (cP P) = cP P) (D : HDiv k K) :
    HDiv.push s (FrobeniusTraceConstantExtension.conDiv cP D) = FrobeniusTraceConstantExtension.conDiv cP D := by
  simp only [HDiv.push, FrobeniusTraceConstantExtension.conDiv, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext P
  exact hs P

theorem con_at (cP : HPlace k K → HPlace Om F) (hi : Function.Injective cP) (D : HDiv k K)
    (P : HPlace k K) : FrobeniusTraceConstantExtension.conDiv cP D (cP P) = D P := by
  simp only [FrobeniusTraceConstantExtension.conDiv, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective hi D P

theorem con_off (cP : HPlace k K → HPlace Om F) (D : HDiv k K) {W : HPlace Om F}
    (hW : ∀ P, W ≠ cP P) : FrobeniusTraceConstantExtension.conDiv cP D W = 0 := by
  simp only [FrobeniusTraceConstantExtension.conDiv, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_of_notMem_range D W (by rintro ⟨P, rfl⟩; exact hW P rfl)

end

end AutActionConstantPlaces
end G
end PadicSections
