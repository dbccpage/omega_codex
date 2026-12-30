import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.ReductionToPrimeOrder

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_push_comp₃ (s t u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = s.σ (t.σ y))
    (V : HPlace k F) : HPlace.push u V = HPlace.push s (HPlace.push t V) := by
  have e : ∀ x, u.σ.symm x = t.σ.symm (s.σ.symm x) := by
    intro x
    rw [RingEquiv.symm_apply_eq, h]
    simp
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change u.σ.symm x ∈ V.1 ↔ t.σ.symm (s.σ.symm x) ∈ V.1
  rw [e]

theorem place_push_id (u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = y) (V : HPlace k F) :
    HPlace.push u V = V := by
  have e : ∀ x, u.σ.symm x = x := by
    intro x
    rw [RingEquiv.symm_apply_eq, h]
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change u.σ.symm x ∈ V.1 ↔ x ∈ V.1
  rw [e]

theorem divisor_push_comp (s t u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = s.σ (t.σ y)) (D : HDiv k F) :
    HDiv.push u D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact place_push_comp₃ s t u h V

theorem divisor_push_id (u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = y) (D : HDiv k F) :
    HDiv.push u D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push u : HPlace k F → HPlace k F) = id := funext (place_push_id u h)
  rw [this, Finsupp.mapDomain_id]

theorem tors_comp (s t u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = s.σ (t.σ y)) (m : ℕ)
    (x : Pic0Tors k F m) :
    Pic0Tors.push placeDegreeAutInvariant_holds u m x =
      Pic0Tors.push placeDegreeAutInvariant_holds s m (Pic0Tors.push placeDegreeAutInvariant_holds t m x) := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := x
  change PicardZero.push placeDegreeAutInvariant_holds u x =
    PicardZero.push placeDegreeAutInvariant_holds s (PicardZero.push placeDegreeAutInvariant_holds t x)
  clear hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_comp s t u h D.1

theorem picZeroTorsion_push_id (u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = y) (m : ℕ) (x : Pic0Tors k F m) :
    Pic0Tors.push placeDegreeAutInvariant_holds u m x = x := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := x
  change PicardZero.push placeDegreeAutInvariant_holds u x = x
  clear hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_id u h D.1

end

theorem powTrivialOnPrimaryTorsion_holds : PowTrivialOnPrimaryTorsion := by
  intro k F _ _ _ l s hs n
  induction n with
  | zero => exact fun c x => picZeroTorsion_push_id _ (fun y => rfl) _ x
  | succ n ih =>
    intro c x
    rw [tors_comp s (e2PowK s n) (e2PowK s (n + 1)) (fun y => rfl), ih c x, hs c x]

end G
end PadicSections
