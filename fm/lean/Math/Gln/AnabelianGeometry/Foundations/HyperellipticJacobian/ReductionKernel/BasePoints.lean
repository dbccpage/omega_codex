import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.SmoothnessStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.IntegralCoordinates

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

theorem exists_injective_eval_ne_zero {k : Type u} [Field k] [IsAlgClosed k] {p : k[X]} (hp : p ≠ 0) (g : ℕ) :
    ∃ c : Fin g → k, Function.Injective c ∧ ∀ i, p.eval (c i) ≠ 0 := by
  classical
  have hinf : ((p.roots.toFinset : Set k)ᶜ).Infinite :=
    Set.Finite.infinite_compl (Finset.finite_toSet _)
  let e := hinf.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j hij => Fin.ext (e.injective (Subtype.ext hij)), fun i => ?_⟩
  have hm := (e i.val).2
  intro h0
  apply hm
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (mem_roots hp).2 h0

theorem mem_valuationSubring_of_mul_self_mem {Om : Type u} [Field Om] (O : ValuationSubring Om) {b : Om} (h : b * b ∈ O) :
    b ∈ O := by
  rcases O.mem_or_inv_mem b with hb | hb
  · exact hb
  · by_cases h0 : b = 0
    · rw [h0]; exact O.zero_mem
    · have : b = b * b * b⁻¹ := by field_simp
      rw [this]; exact O.mul_mem _ _ h hb

theorem exists_isGenericBasePoints (hEx : PadicSections.K.CurvePointHasPlace.{u}) (hS : PadicSections.K.GoodReductionSmooth.{u}) {Om : Type u} [Field Om]
    [IsAlgClosed Om] (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) {F : Type u} [Field F]
    [Algebra Om F] (C : PadicSections.K.KCurve Om F (fO.map (algebraMap O Om))) (hG : PadicSections.K.HasHyperellipticGoodReduction O fO g) :
    ∃ R : Fin g → PadicSections.B.HPlace Om F, PadicSections.K.IsGenericBasePoints O C g R := by
  have := PadicSections.K.residueFieldIsAlgClosed_holds₂ Om O
  obtain ⟨hs, _⟩ := hS Om O fO g hG
  have hne : fO.map (IsLocalRing.residue O) ≠ 0 := by
    intro h0; have := hG.2.2.2.2; rw [h0, natDegree_zero] at this; omega
  obtain ⟨c, hc, hc0⟩ := exists_injective_eval_ne_zero hne g
  have hsurj : Function.Surjective (IsLocalRing.residue O) := IsLocalRing.residue_surjective
  let a : Fin g → O := fun i => Function.surjInv hsurj (c i)
  have ha : ∀ i, IsLocalRing.residue O (a i) = c i := fun i => Function.surjInv_eq hsurj (c i)
  have hb : ∀ i, ∃ b : O, b ^ 2 = fO.eval (a i) := by
    intro i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (((fO.eval (a i) : O) : Om))
    have hzO : z ∈ O := mem_valuationSubring_of_mul_self_mem O (hz ▸ (fO.eval (a i)).2)
    exact ⟨⟨z, hzO⟩, Subtype.ext (by simp [pow_two, hz])⟩
  choose b hb using hb
  have hV : ∀ i, ∃ V : PadicSections.B.HPlace Om F, C.IsFirstChartPoint V (a i) (b i) := by
    intro i
    refine (hEx Om F _ g C hs).1 _ _ ?_
    rw [eval_map_coe_valuationSubring, ← hb i]
    simp
  choose R hR using hV
  refine ⟨R, Or.inr ⟨a, b, hR, fun i => ?_, fun i j hij => hc ?_⟩⟩
  · intro h0
    apply hc0 i
    rw [← ha i, eval_map_residue_eq_residue_eval, ← hb i, map_pow, h0, zero_pow two_ne_zero]
  · simpa [ha] using hij

end J
end PadicSections

end
