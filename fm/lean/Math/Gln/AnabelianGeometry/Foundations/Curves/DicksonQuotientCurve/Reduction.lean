import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.PushforwardCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.TorsionSurjective
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def IsDicksonCurveFibre {F : Type} [Field F] [Fintype F] (a₀ : AlgebraicClosure F)
    {C₀ : Type} [Field C₀] [Algebra (AlgebraicClosure F) C₀] (w₀ y₀ : C₀) : Prop :=
  IsFunField (AlgebraicClosure F) C₀ ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) C₀ g) ∧
  y₀ ^ 2 + y₀ = (DicksonPolyRec (algebraMap (AlgebraicClosure F) C₀ a₀) 21).eval w₀ ∧
  ∀ b : C₀, b ∈ IntermediateField.adjoin (AlgebraicClosure F) ({w₀, y₀} : Set C₀)

def QuotientCurveFibres : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ a₀ : AlgebraicClosure F,
  ∃ (C₀ : Type) (_ : Field C₀) (_ : Algebra (AlgebraicClosure F) C₀) (w₀ y₀ : C₀),
    IsDicksonCurveFibre a₀ w₀ y₀

def QuotientCurveGoodReduction : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (C : Type) [Field C] [Algebra (RatFuncClosure F) C] (wC yC : C) (σC : HE.GK (RatFunc F) →* RingAut C),
    IsDicksonGenericCurve c d wC yC σC →
  ∀ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
  ∀ (e : IsLocalRing.ResidueField w ≃+* AlgebraicClosure F),
    (∀ (c : F) (hc : algebraMap F (RatFuncClosure F) c ∈ w),
      e (IsLocalRing.residue w ⟨_, hc⟩) = algebraMap F (AlgebraicClosure F) c) →
  ∀ t₀ : AlgebraicClosure F,
    (∀ ht : HE.ratFuncVariableInClosure (F := F) ∈ w, e (IsLocalRing.residue w ⟨_, ht⟩) = t₀) →
  ∀ (C₀ : Type) [Field C₀] [Algebra (AlgebraicClosure F) C₀] (w₀ y₀ : C₀),
    IsDicksonCurveFibre (algebraMap F (AlgebraicClosure F) c +
      algebraMap F (AlgebraicClosure F) d * t₀) w₀ y₀ →
  letI : Algebra (IsLocalRing.ResidueField w) C₀ :=
    ((algebraMap (AlgebraicClosure F) C₀).comp e.toRingHom).toAlgebra
  ∃ G : GoodRed (RatFuncClosure F) w C C₀, G.NoDefect ∧ wC ∈ G.A ∧ yC ∈ G.A ∧ G.red wC = w₀ ∧
    G.red yC = y₀ ∧
    ∀ g : HE.GK (RatFunc F), (∀ a, g a ∈ w ↔ a ∈ w) → ∀ s : C₀ ≃+* C₀, s w₀ = w₀ → s y₀ = y₀ →
      (∀ (c : RatFuncClosure F) (hc : c ∈ w) (hgc : g c ∈ w),
        s (algebraMap (AlgebraicClosure F) C₀ (e (IsLocalRing.residue w ⟨c, hc⟩))) =
          algebraMap (AlgebraicClosure F) C₀ (e (IsLocalRing.residue w ⟨g c, hgc⟩))) →
      ∀ a : C, a ∈ G.A → σC g a ∈ G.A ∧ G.red (σC g a) = s (G.red a)

theorem quotientCurve_unramified_of_goodReduction (hGood : QuotientCurveGoodReduction) (hFib : QuotientCurveFibres)
    (hVal : RatFuncClosureValuationRings) : DicksonCurveUnramified := by
  intro l _ hl F _ _ _ hF c d hd C _ _ wC yC σC hC n w hw hint g hg x
  obtain ⟨hset, e, he⟩ := (hVal F).1 w hw
  have hzw : HE.ratFuncVariableInClosure (F := F) ∈ w := by
    rw [← w.valuation_le_one_iff]; exact not_lt.1 hint
  obtain ⟨C₀, _, _, w₀, y₀, exists_place_above₆⟩ := hFib F hF (algebraMap F (AlgebraicClosure F) c +
    algebraMap F (AlgebraicClosure F) d * e (IsLocalRing.residue w ⟨_, hzw⟩))
  letI : Algebra (IsLocalRing.ResidueField w) C₀ :=
    ((algebraMap (AlgebraicClosure F) C₀).comp e.toRingHom).toAlgebra
  obtain ⟨G, nd, -, -, -, -, hσ⟩ :=
    hGood F hF c d hd C wC yC σC hC w hw hint e he _ (fun _ => rfl) C₀ w₀ y₀ exists_place_above₆
  have hCl : ClosedRk1G (RatFuncClosure F) w := closedRankOne_of_isClosedEquicharValuedField hset
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField w) := inferInstance
  have h := F0_holds.1 _ w C C₀ hCl hperf G nd
  have hall : AllDegOne (RatFuncClosure F) C := (CBaseT_base (RatFuncClosure F) C G.fun_F).2.2.2.2.2.1
  have hallb : AllDegOne (IsLocalRing.ResidueField w) C₀ :=
    (CBaseT_base _ C₀ G.isFunField_reduction).2.2.2.2.2.1
  have hd' := redDiv2_mem_div0 G h hall hallb
  have hp' := F0_holds.2.2.1 _ w C C₀ hCl hperf G nd h hall
  have hcomm : AutReducesTo G (GenericCurveGaloisAut σC (isDicksonGenericCurve_sig hC) g) ConstAutRefl := by
    intro a ha
    refine hσ g hg.1 (RingEquiv.refl C₀) rfl rfl (fun c hc hgc => ?_) a ha
    rw [residue_eq_of_valuation_sub_lt_one₂ w hgc hc (hg.2 c hc)]
    rfl
  have hN : ((l ^ n : ℕ) : IsLocalRing.ResidueField w) ≠ 0 := by
    intro h0
    have h1 : ((l ^ n : ℕ) : AlgebraicClosure F) = 0 := by
      rw [← map_natCast e, h0, map_zero]
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) 2] at h1
    exact hl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out)).1
      (Nat.prime_two.dvd_of_dvd_pow h1)).symm
  apply Subtype.ext
  have key := pic0Reduction_push G h hd' hp' hcomm (x : PicardZero (RatFuncClosure F) C)
  rw [pic0_push_constAutRefl] at key
  have hinj := F0_holds.2.2.2.2.2.1 _ w C C₀ hCl hperf hall G nd h hd' hp' (l ^ n) hN
  have hmem : PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σC (isDicksonGenericCurve_sig hC) g)
      (x : PicardZero (RatFuncClosure F) C) - x ∈ Pic0Tors (RatFuncClosure F) C (l ^ n) :=
    (Pic0Tors _ _ _).sub_mem (Pic0Tors.push placeDegreeAutInvariant_holds.{0} _ _ x).2 x.2
  have := hinj _ hmem (by rw [map_sub, key, sub_self])
  exact sub_eq_zero.1 this

end G
end PadicSections
