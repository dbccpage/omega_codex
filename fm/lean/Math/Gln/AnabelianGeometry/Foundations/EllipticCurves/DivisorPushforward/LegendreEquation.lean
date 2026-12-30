import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.FibreSum
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_E
open LtL_E2_A LtL_E2_B LtL_E2_C WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem mp_zero {L' : Type} [Field L'] [Algebra K L'] (e : L →ₐ[K] L') : H.mp a e (0 : PtL a L) = 0 := im_zero' _ _

theorem mp_some {L' : Type} [Field L'] [Algebra K L'] (e : L →ₐ[K] L') {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) :
    ∃ h', H.mp a e (.some x y h) = .some (e x) (e y) h' := by
  obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some e.toRingHom (a := algebraMap K L a) (a' := algebraMap K L' a) (e.commutes a) h
  exact ⟨h', e'⟩

theorem mp_comp {L' L'' : Type} [Field L'] [Algebra K L'] [Field L''] [Algebra K L''] (e1 : L →ₐ[K] L') (e2 : L' →ₐ[K] L'')
    (u : PtL a L) : H.mp a e2 (H.mp a e1 u) = H.mp a (e2.comp e1) u := by
  rcases u with _ | ⟨x, y, h⟩
  · show H.mp a e2 (H.mp a e1 0) = H.mp a (e2.comp e1) 0
    rw [mp_zero, mp_zero, mp_zero]
  · obtain ⟨h1, e1'⟩ := mp_some a e1 h
    obtain ⟨h2, e2'⟩ := mp_some a e2 h1
    obtain ⟨h3, e3'⟩ := mp_some a (e2.comp e1) h
    rw [e1', e2', e3']
    exact LegendreNegation.some_eq h2 h3 rfl rfl

theorem mp_sum {L' : Type} [Field L'] [Algebra K L'] (e : L →ₐ[K] L')
    (hadd : ∀ v w : PtL a L, H.mp a e (v + w) = H.mp a e v + H.mp a e w) {ι : Type} (s : Finset ι) (f : ι → PtL a L) :
    H.mp a e (∑ i ∈ s, f i) = ∑ i ∈ s, H.mp a e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mp_zero a e
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

theorem w_fix [IsAlgClosed K] (hIz : H.PointMapFibreStatement) {N : Type} [Field N] [Algebra K N] (hN : IsFunField K N) (ha : IsLegendreParameter a) {n : ℕ}
    (σ : Fin n → L →ₐ[K] N) (g : N ≃ₐ[K] N) (π : Equiv.Perm (Fin n)) (hπ : ∀ i z, g (σ i z) = σ (π i) z) (u : PtL a L) :
    H.mp a g.toAlgHom (∑ i, H.mp a (σ i) u) = ∑ i, H.mp a (σ i) u := by
  have hadd : ∀ v w : PtL a N, H.mp a g.toAlgHom (v + w) = H.mp a g.toAlgHom v + H.mp a g.toAlgHom w :=
    fun v w => ((hIz K N a hN ha v).2.2 N g.toAlgHom).1 w
  rw [mp_sum a _ hadd]
  have hc : ∀ i, g.toAlgHom.comp (σ i) = σ (π i) := fun i => AlgHom.ext fun z => hπ i z
  simp only [mp_comp, hc]
  exact Equiv.sum_comp π (fun i => H.mp a (σ i) u)

theorem fix_coords {N : Type} [Field N] [Algebra K N] (g : N →ₐ[K] N) {x y : N} (h : (LegendreAffineCurve (algebraMap K N a)).Nonsingular x y)
    (hw : H.mp a g (.some x y h) = .some x y h) : g x = x ∧ g y = y := by
  obtain ⟨h', e'⟩ := mp_some a g h
  rw [e'] at hw
  simp only [Point.some.injEq] at hw
  exact hw

end LtL_E2_E
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_E
open LtL_E2_A LtL_E2_B LtL_E2_C WeierstrassCurve.Affine

theorem legendre_nonsingular_of_equation₃ {M : Type} [Field M] {b : M} (hb : IsLegendreParameter b) {x y : M} (h : y ^ 2 = x * (x - 1) * (x - b)) :
    (LegendreAffineCurve b).Nonsingular x y := by
  obtain ⟨h2, hb0, hb1⟩ := hb
  rw [LegendreNegation.legendre_nonsingular_iff]
  refine ⟨h, ?_⟩
  by_cases hy : y = 0
  · left
    subst hy
    have h0 : x * (x - 1) * (x - b) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · subst h0; intro e; apply hb0; linear_combination e
      · have : x = 1 := by linear_combination h0
        subst this; intro e; apply hb1; linear_combination -e
    · have hxb : x = b := by linear_combination h0
      rw [hxb]; intro e
      have : b * (b - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hb0 h3
      · exact hb1 (by linear_combination h3)
  · right
    intro e; apply hy
    have : (2 : M) * y = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 h2
    · exact h3

theorem legendreParameter_map {M M' : Type} [Field M] [Field M'] (f : M →+* M') {b : M} (hb : IsLegendreParameter b) : IsLegendreParameter (f b) := by
  obtain ⟨h2, hb0, hb1⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply h2; apply f.injective; rw [map_ofNat, h, map_zero]
  · intro h; apply hb0; apply f.injective; rw [h, map_zero]
  · intro h; apply hb1; apply f.injective; rw [h, map_one]

theorem legendre_equation_of_nonsingular₂ {M : Type} [Field M] {b x y : M} (h : (LegendreAffineCurve b).Nonsingular x y) : y ^ 2 = x * (x - 1) * (x - b) :=
  ((LegendreNegation.legendre_nonsingular_iff b x y).1 h).1

end LtL_E2_E
end PadicSections.G.LocalCurveModels
