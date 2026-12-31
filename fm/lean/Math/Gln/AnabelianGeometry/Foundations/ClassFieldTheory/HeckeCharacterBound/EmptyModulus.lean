import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.UnramifiedHeckeCharacters
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.CharacterCount
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.TameCount

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace UnramifiedHeckeCount

open HeckePrincipalDivisor

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def picDegree (hB : FunctionFieldBasicProperties ka K) : B.Pic ka K →+ ℤ :=
  QuotientAddGroup.lift (B.Prin ka K) (B.degHom ka K) (by
    rintro D ⟨a, ha, hD⟩
    exact hB.2.2.2.2.2.1 a D ha hD)

def inc : B.PicardZero ka K →+ B.Pic ka K :=
  QuotientAddGroup.map _ _ (B.DegreeZeroDivisors ka K).subtype (fun _ hx => hx)

theorem inc_onto (hB : FunctionFieldBasicProperties ka K) (g : B.Pic ka K) (hg : picDegree hB g = 0) : ∃ a, inc a = g := by
  induction g using QuotientAddGroup.induction_on with
  | H D =>
    have hD : D ∈ B.DegreeZeroDivisors ka K := hg
    exact ⟨QuotientAddGroup.mk ⟨D, hD⟩, rfl⟩

def chP (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {R : Type} [CommMonoid R]
    (ch : Ide ka K →* Rˣ) (hch : IsHecke (∅ : Finset (B.HPlace ka K)) ch) :
    Multiplicative (B.Pic ka K) →* Rˣ :=
  AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift (B.Prin ka K)
    { toFun := fun D => Additive.ofMul (ch (piE pi D))
      map_zero' := by simp [piE_zero]
      map_add' := fun D E => by simp [piE_add] }
    (fun D hD => by
      show Additive.ofMul (ch (piE pi D)) = 0
      rw [unramifiedHecke_piE_principal_eq_one pi hpi ch hch D hD]; rfl))

theorem chP_mk (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {R : Type}
    [CommMonoid R] (ch : Ide ka K →* Rˣ) (hch : IsHecke (∅ : Finset (B.HPlace ka K)) ch)
    (D : B.HDiv ka K) :
    chP pi hpi ch hch (Multiplicative.ofAdd (QuotientAddGroup.mk D)) = ch (piE pi D) := rfl

theorem torsCard (n : ℕ) :
    Nat.card (powMonoidHom (α := Multiplicative (B.PicardZero ka K)) n).ker =
      Nat.card (B.Pic0Tors ka K n) := by
  refine Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun x => ?_)
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  show x ^ n = 1 ↔ n • Multiplicative.toAdd x = 0
  rw [← toAdd_pow]
  exact ⟨fun h => by rw [h]; rfl, fun h => by simpa using congrArg Multiplicative.ofAdd h⟩

theorem count0 (hB : FunctionFieldBasicProperties ka K) (hF : DivisorPlaceFiniteness ka K) (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) n).Finite ∧
      Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) n) ≤ n * Nat.card (PicZeroModN ka K n) := by
  choose t ht using hB.1
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => by
    have := B.Voc_unif_ne_zero V (ht V)
    rw [h0, map_zero] at this
    exact this rfl
  let pi : B.HPlace ka K → Kˣ := fun V => Units.mk0 (t V) (ht0 V)
  have hpi : ∀ V, B.IsUnif V (pi V : K) := fun V => ht V
  haveI := finite_pic0_of_baseP_of_finP hB hF
  have hc := TorsionHomCount.count (G := Multiplicative (B.Pic ka K))
    (A := Multiplicative (B.PicardZero ka K)) (AddMonoidHom.toMultiplicative (inc (ka := ka) (K := K)))
    (AddMonoidHom.toMultiplicative (picDegree hB)) (fun g hg => by
      obtain ⟨a, ha⟩ := inc_onto hB (Multiplicative.toAdd g)
        (by simpa using congrArg Multiplicative.toAdd hg)
      exact ⟨Multiplicative.ofAdd a, by simp [ha]⟩) (R := PadicAlgCl l) n hn
  set T := {φ : Multiplicative (B.Pic ka K) →* (PadicAlgCl l)ˣ | ∀ x, φ x ^ n = 1}
  set S := HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) n
  let F : S → T := fun ch => ⟨chP pi hpi ch.1 ch.2.1, fun x => by
    induction h : Multiplicative.toAdd x using QuotientAddGroup.induction_on generalizing x with
    | H D =>
      have hx : x = Multiplicative.ofAdd (QuotientAddGroup.mk D) := by rw [← h]; rfl
      rw [hx, chP_mk]
      exact ch.2.2 _⟩
  have hF : Function.Injective F := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    apply Subtype.ext
    apply hecke_ext pi hpi hB.2.2.2.2.2.2.2.2 a b ha.1 hb.1
    intro D
    have := congrArg (fun φ : T => φ.1 (Multiplicative.ofAdd (QuotientAddGroup.mk D))) h
    simpa [F, chP_mk] using this
  have hfT : Finite T := hc.1.to_subtype
  have hfS : Finite S := Finite.of_injective F hF
  refine ⟨Set.toFinite S, ?_⟩
  have hq : Nat.card (PicZeroModN ka K n) = Nat.card (B.Pic0Tors ka K n) := by
    rw [card_pic0Tors_eq_card_ker_zsmul]; exact card_quotient_range_zsmul_eq_card_ker (n : ℤ)
  calc Nat.card S ≤ Nat.card T := Nat.card_le_card_of_injective F hF
    _ ≤ n * Nat.card (powMonoidHom (α := Multiplicative (B.PicardZero ka K)) n).ker := hc.2
    _ = n * Nat.card (PicZeroModN ka K n) := by rw [torsCard, hq]

end UnramifiedHeckeCount
end FunctionFieldLFunctionRoots
end G
end PadicSections
