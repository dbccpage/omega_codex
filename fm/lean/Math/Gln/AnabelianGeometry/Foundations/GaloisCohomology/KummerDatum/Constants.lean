import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.ConstantsStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace ConstantSubfieldClosure

open Polynomial IntermediateField

theorem mem_iff {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) F] (x : F) :
    (∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) ↔ x ∈ algebraicClosure (ZMod p) F := by
  rw [mem_algebraicClosure_iff']
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨X ^ (p ^ n) - X, monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X]
      exact_mod_cast Nat.one_lt_pow (by omega) hp.out.one_lt
    · simp [h]
  · intro hi
    haveI : FiniteDimensional (ZMod p) (ZMod p)⟮x⟯ := IntermediateField.adjoin.finiteDimensional hi
    haveI : Finite (ZMod p)⟮x⟯ := Module.finite_of_finite (ZMod p)
    letI : Fintype (ZMod p)⟮x⟯ := Fintype.ofFinite _
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := (ZMod p)⟮x⟯)
    rw [ZMod.card] at hc
    refine ⟨Module.finrank (ZMod p) (ZMod p)⟮x⟯, Module.finrank_pos, ?_⟩
    have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : (ZMod p)⟮x⟯)
    rw [hc] at h
    exact congrArg Subtype.val h

theorem closed {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (x : F)
    (hx : IsIntegral (algebraicClosure (ZMod p) F).toSubfield x) :
    x ∈ (algebraicClosure (ZMod p) F).toSubfield :=
  isIntegral_trans (R := ZMod p) (A := algebraicClosure (ZMod p) F) x hx

end ConstantSubfieldClosure
end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem constantSubfieldsClosed_holds : PadicSections.G.ConstantSubfieldsClosed := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hS io ch hO
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP D.Om p := HE.charP_of_evaluation (p := p) (D := D) hp hS.1 hS.2.2.1
  letI : Algebra (ZMod p) D.Om := ZMod.algebra _ _
  letI : Algebra (ZMod p) (HE.Cl K) := ZMod.algebra _ _
  have m0 : ∀ x : D.Om, x ∈ (algebraicClosure (ZMod p) D.Om).toSubfield ↔ x ∈ HE.algebraicConstants p D :=
    fun x => (ConstantSubfieldClosure.mem_iff p x).symm
  have m1 : ∀ y : HE.Cl K, y ∈ (algebraicClosure (ZMod p) (HE.Cl K)).toSubfield ↔
      y ∈ HE.kSet (K := K) p :=
    fun y => (ConstantSubfieldClosure.mem_iff p y).symm
  obtain ⟨_, hmap, h1, hadd, -⟩ := hO.1
  have z0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hio0 : io 0 = 0 := by
    have := (hadd 0 z0 0 z0).1
    rw [add_zero] at this
    exact (left_eq_add.mp this)
  refine ⟨(algebraicClosure (ZMod p) D.Om).toSubfield,
    (algebraicClosure (ZMod p) (HE.Cl K)).toSubfield, m0, m1,
    fun x hx => ConstantSubfieldClosure.closed p x hx, ?_, fun y hy => ConstantSubfieldClosure.closed p y hy, ?_⟩
  · choose z hz using hS.2.1.1
    have hzm : ∀ a, z a ∈ (algebraicClosure (ZMod p) D.Om).toSubfield := fun a => by
      show z a ∈ algebraicClosure (ZMod p) D.Om
      rw [mem_algebraicClosure_iff']
      refine ⟨X ^ (l ^ a) - C 1, monic_X_pow_sub_C _ (pow_ne_zero _ hl.ne_zero), ?_⟩
      simp [(hz a).pow_eq_one]
    refine Infinite.of_injective (fun a => (⟨z a, hzm a⟩ : (algebraicClosure (ZMod p) D.Om).toSubfield)) ?_
    intro a b hab
    have hab' : z a = z b := congrArg Subtype.val hab
    have e : l ^ a = l ^ b := by rw [(hz a).eq_orderOf, (hz b).eq_orderOf, hab']
    exact Nat.pow_right_injective hl.two_le e
  · refine ⟨{ toFun := fun c => ⟨io c, (m1 _).2 (hmap ((m0 _).1 c.2))⟩
              map_one' := Subtype.ext h1
              map_mul' := fun a b => Subtype.ext (hadd _ ((m0 _).1 a.2) _ ((m0 _).1 b.2)).2
              map_zero' := Subtype.ext hio0
              map_add' := fun a b => Subtype.ext (hadd _ ((m0 _).1 a.2) _ ((m0 _).1 b.2)).1 }, ?_⟩
    intro c
    rfl

end G
end PadicSections
