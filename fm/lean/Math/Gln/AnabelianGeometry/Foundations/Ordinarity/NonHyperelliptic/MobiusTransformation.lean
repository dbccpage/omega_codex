import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem iterate_mem_adjoin_of_mem_adjoin (τ : ConstantPreservingAut₃ k F) {x : F}
    (hkeep : ∀ y ∈ IntermediateField.adjoin k {x}, τ.σ y ∈ IntermediateField.adjoin k {x})
    (m : ℕ) : ∀ y ∈ IntermediateField.adjoin k {x},
      (τ.σ : F → F)^[m] y ∈ IntermediateField.adjoin k {x} := by
  induction m with
  | zero => intro y hy; exact hy
  | succ m ih => intro y hy; rw [Function.iterate_succ_apply']; exact hkeep _ (ih y hy)

theorem exists_mobius_of_finite_order {x : F} (hx : Transcendental k x) (τ : ConstantPreservingAut₃ k F) (n : ℕ) (hn : 0 < n)
    (hc : ∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c)
    (hper : ∀ y : F, (τ.σ : F → F)^[n] y = y)
    (hkeep : ∀ y ∈ IntermediateField.adjoin k {x}, τ.σ y ∈ IntermediateField.adjoin k {x}) :
    ∃ p q : k[X], p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 ∧ aeval x q ≠ 0 ∧
      τ.σ x = aeval x p / aeval x q := by
  set E := IntermediateField.adjoin k {x} with hE
  let τE : E →ₐ[k] E :=
    { toFun := fun y => ⟨τ.σ y, hkeep y y.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext (by simpa using hc c) }
  have hτE : ∀ y : E, (τE y : F) = τ.σ y := fun y => rfl
  have hsurjE : Function.Surjective τE := by
    intro y
    refine ⟨⟨(τ.σ : F → F)^[n - 1] y, iterate_mem_adjoin_of_mem_adjoin τ hkeep (n - 1) y y.2⟩, Subtype.ext ?_⟩
    rw [hτE]
    change τ.σ ((τ.σ : F → F)^[n - 1] y) = y
    rw [← Function.iterate_succ_apply' (τ.σ : F → F), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn, hper]
  let φ := RatFunc.algEquivOfTranscendental x hx
  let g : RatFunc k →ₐ[k] RatFunc k := φ.symm.toAlgHom.comp (τE.comp φ.toAlgHom)
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨y, hy⟩ := hsurjE (φ w)
    refine ⟨φ.symm y, ?_⟩
    simp [g, hy]
  set f := g RatFunc.X with hfdef
  have htop : IntermediateField.adjoin k {f} = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨w', rfl⟩ := hg w
    have h1 : w' ∈ IntermediateField.adjoin k {(RatFunc.X : RatFunc k)} := by
      rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top
    have h2 : g w' ∈ (IntermediateField.adjoin k {(RatFunc.X : RatFunc k)}).map g :=
      (IntermediateField.mem_map _).2 ⟨w', h1, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hfin : Module.finrank (IntermediateField.adjoin k {f}) (RatFunc k) = 1 := by
    rw [htop]; exact IntermediateField.finrank_top
  rw [RatFunc.finrank_eq_max_natDegree] at hfin
  refine ⟨f.num, f.denom, by omega, by omega, ?_, ?_⟩
  · intro h0
    exact hx ⟨f.denom, RatFunc.denom_ne_zero f, h0⟩
  · have h3 : φ f = τE (φ RatFunc.X) := by simp [hfdef, g]
    have h4 : τ.σ x = (φ f : F) := by
      rw [h3, hτE, RatFunc.algEquivOfTranscendental_X]
    rw [h4, RatFunc.algEquivOfTranscendental_apply]

end O
end PadicSections
