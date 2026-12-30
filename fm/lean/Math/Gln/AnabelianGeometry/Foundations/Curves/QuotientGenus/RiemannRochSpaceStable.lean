import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.WildPart01
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.ReductionToPrimeOrder
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def AutLinearMap (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) : F →ₗ[k] F where
  toFun := s.σ
  map_add' := map_add _
  map_smul' c y := by
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
    rw [hs]

theorem autLinearMap_apply (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) (y : F) :
    AutLinearMap s hs y = s.σ y := rfl

theorem autLinearMap_sub_one_pow_eq_zero (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) (r : ℕ) (hr : r.Prime) (hrk : (r : k) = 0)
    (hsr : ∀ y : F, (e2PowK s r).σ y = y) : (AutLinearMap s hs - 1) ^ r = 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have : CharP k r := (CharP.charP_iff_prime_eq_zero hr).2 hrk
  have : CharP (Module.End k F) r :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k F)).injective r
  rw [sub_pow_char_of_commute (p := r) (Commute.one_right _), one_pow]
  have h : AutLinearMap s hs ^ r = 1 := by
    ext y
    rw [Module.End.pow_apply, Module.End.one_apply]
    have e : ((AutLinearMap s hs : F →ₗ[k] F) : F → F) = (s.σ : F → F) := rfl
    rw [e, ← e2PowK_apply, hsr]
  rw [h, sub_self]

theorem aut_mem_riemannRoch_poleDivisor [IsAlgClosed k] (hF : IsFunField k F) (s : ConstantPreservingAut₃ k F)
    {x : F} (hx : s.σ x = x) {D : HDiv k F} (hD : IsDivOf k F x D) (m : ℕ) {f : F}
    (hf : f ∈ LSp (m • PadicSections.O.DivisorPolePart₂ D)) : s.σ f ∈ LSp (m • PadicSections.O.DivisorPolePart₂ D) := by
  rw [mem_riemannRochSpace_iff_inL₃, mem_riemannRoch_poleDivisor_iff hF hD] at hf ⊢
  intro V
  have hmem : ∀ y : F, y ∈ (HPlace.push s.inv V).1 ↔ s.σ y ∈ V.1 := by
    intro y
    simp [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]
  obtain ⟨h1, h2⟩ := hf (HPlace.push s.inv V)
  refine ⟨fun hxV => ?_, fun hxV => ?_⟩
  · exact (hmem f).1 (h1 ((hmem x).2 (by rw [hx]; exact hxV)))
  · have := (hmem (f / x ^ m)).1 (h2 (fun h => hxV (by rw [← hx]; exact (hmem x).1 h)))
    rwa [map_div₀, map_pow, hx] at this

end G
end PadicSections
