import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.TraceOnUnits
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.ReciprocityDualTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.TorsionStructure
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B PermutationTraceSumZero PicZeroInPic

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem push_push_inv (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : Pic0Tors k F n) :
    Pic0Tors.push hd s n (Pic0Tors.push hd s.inv n x) = x := by
  apply Subtype.ext
  obtain ⟨z, hz⟩ := x
  change PicardZero.push hd s (PicardZero.push hd s.inv z) = z
  induction z using QuotientAddGroup.induction_on with
  | H D =>
    change (QuotientAddGroup.mk (DegreeZeroDivisors.push hd s (DegreeZeroDivisors.push hd s.inv D)) : PicardZero k F) = _
    congr 1
    apply Subtype.ext
    change HDiv.push s (HDiv.push s.inv (D : HDiv k F)) = D
    ext V
    rw [push_apply', HDiv.push_apply]

theorem push_inv_push (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : Pic0Tors k F n) :
    Pic0Tors.push hd s.inv n (Pic0Tors.push hd s n x) = x := by
  have := push_push_inv hd s.inv n x
  have e : s.inv.inv = s := by cases s; rfl
  rwa [e] at this

theorem card_split {X : Type} (A : Set X) (hA : A.Finite) (P : X → Prop) :
    Nat.card A = Nat.card {x // P x ∧ x ∈ A} + Nat.card {x // ¬ P x ∧ x ∈ A} := by
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard A {x | P x} hA
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  rw [← h]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [and_comm])
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [and_comm])

theorem off_count (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) (hW1 : HR.WeilSchmidtFrobenius) [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k)
    (hF : IsFunField k F) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (d : ℕ) (hd1 : 1 ≤ d)
    (s : ConstantPreservingAut₃ k F) (hc : ∀ a : k, s.σ (algebraMap k F a) = algebraMap k F a ^ (p ^ d))
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite)
    {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (V0 : HPlace k F) (hV0 : V0 ∈ Sf)
    (l c : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hc1 : 1 ≤ c) :
    {V : HPlace k F | HPlace.push s V = V}.Finite ∧ Module.Free (ZMod (l ^ c)) (Xq Sf (l ^ c)) ∧
      Module.Finite (ZMod (l ^ c)) (Xq Sf (l ^ c)) ∧
      ((p ^ d : ℕ) : ZMod (l ^ c)) -
          LinearMap.trace (ZMod (l ^ c)) (Xq Sf (l ^ c)) ((sX s hK (l ^ c)).toZModLinearMap (l ^ c)) =
        (Nat.card {V : HPlace k F // V ∉ Sf ∧ HPlace.push s V = V} : ZMod (l ^ c)) := by
  have hn1 : 1 < l ^ c := Nat.one_lt_pow (by omega) hl.one_lt
  haveI : Fact (1 < l ^ c) := ⟨hn1⟩
  have hlp : l ≠ p := by
    rintro rfl
    exact hl0 (CharP.cast_eq_zero k l)
  have hB := PadicSections.V.CBaseT_base
  have hdeg := PadicSections.K.deg_principal_eq_zero k F hF
  have hd : PlaceDegreeAutInvariant.{0} := PadicSections.B.placeDegreeAutInvariant_holds
  obtain ⟨g, hg⟩ := (hB k F hF).1
  have hn0 : ((l ^ c : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hl0
  obtain ⟨e⟩ := PadicSections.K.picZeroTorsionStructure_of_count PadicSections.K.picTorsionCardCharZeroOrFinite_holds₂ PadicSections.V.torsionStructureOfCard_universe_zero k F (Or.inr hFb) hF g hg
    (l ^ c) hn1.le hn0
  let eb : Pic0Tors k F (l ^ c) ≃ₗ[ZMod (l ^ c)] (Fin (2 * g) → ZMod (l ^ c)) :=
    LinearEquiv.ofBijective ((e : Pic0Tors k F (l ^ c) →+ (Fin (2 * g) → ZMod (l ^ c))).toZModLinearMap
      (l ^ c)) e.bijective
  haveI : Module.Free (ZMod (l ^ c)) (Pic0Tors k F (l ^ c)) := Module.Free.of_equiv eb.symm
  haveI : Module.Finite (ZMod (l ^ c)) (Pic0Tors k F (l ^ c)) := Module.Finite.equiv eb.symm
  have hdiv := PadicSections.K.ClTorDivP_main k F (Or.inr hFb) hF (l ^ c) hn1.le hn0
  obtain ⟨hXf, hXfin, htrX⟩ := trace_X hB hF hdeg hd (l ^ c) hdiv s hK V0 hV0
  let T : Pic0Tors k F (l ^ c) →ₗ[ZMod (l ^ c)] Pic0Tors k F (l ^ c) :=
    ((p ^ d : ℕ) : ZMod (l ^ c)) • (Pic0Tors.push hd s.inv (l ^ c)).toZModLinearMap (l ^ c)
  have hTx : ∀ x, T x = (p ^ d) • Pic0Tors.push hd s.inv (l ^ c) x := fun x => by
    simp only [T, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
    rfl
  have hT1 : ∀ x, Pic0Tors.push hd s (l ^ c) (T x) = (p ^ d) • x := fun x => by
    rw [hTx, map_nsmul, push_push_inv]
  have hfb := LayerFrobenius.exists_pow_prime_pow_eq_self₂ p hFb
  have hc' : ∀ a : k, s.σ (algebraMap k F a) = algebraMap k F (a ^ (p ^ d)) := fun a => by
    rw [map_pow]; exact hc a
  have htr := tr_dual hW1 p hp.out hfb hF g hg d hd1 s hc' horb hd l c hl hlp hc1 eb T hT1
  obtain ⟨hfin, hcnt⟩ := hTF k F ‹IsAlgClosed k› hF hd (p ^ d) s ⟨d, hd1, by rw [ringChar.eq k p]⟩
    hc horb l c hl hc1 hl0 (Pic0Tors k F (l ^ c)) (AddEquiv.refl _) T (fun x => by
      change T (Pic0Tors.push hd s (l ^ c) x) = _
      rw [hTx, push_inv_push])
  refine ⟨hfin, hXf, hXfin, ?_⟩
  have hsplit := card_split {V : HPlace k F | HPlace.push s V = V} hfin (fun V => V ∈ Sf)
  have e1 : Nat.card {V : HPlace k F // V ∈ Sf ∧ V ∈ {V : HPlace k F | HPlace.push s V = V}} =
      Nat.card {V : HPlace k F // V ∈ Sf ∧ HPlace.push s V = V} := rfl
  have e2 : Nat.card {V : HPlace k F // ¬ V ∈ Sf ∧ V ∈ {V : HPlace k F | HPlace.push s V = V}} =
      Nat.card {V : HPlace k F // V ∉ Sf ∧ HPlace.push s V = V} := rfl
  have e3 : Nat.card {V : HPlace k F | HPlace.push s V = V} =
      Nat.card {V : HPlace k F // HPlace.push s V = V} := rfl
  rw [e1, e2, e3] at hsplit
  rw [hsplit] at hcnt
  push_cast at hcnt
  rw [htrX, ← htr]
  push_cast
  linear_combination -hcnt

end SUnitsModPowers
end G
end PadicSections
