import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.FrobeniusFixedCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem charP_closure_of_charP_constants {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (p : ℕ) [CharP k p] : CharP (Cl K') p :=
  (RingHom.charP_iff_charP (constantsEmbedding₂ K2 k) p).1 inferInstance

theorem card_pow_eq_self_constants {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (p n : ℕ) [Fact p.Prime] [CharP (Cl K') p] (hn : 1 ≤ n) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] [Finite k3] (hF : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    Nat.card {a : k3 // a ^ (p ^ n) = a} = p ^ n := by
  let ι : k3 →+* Cl K' :=
    (constantExtensionInClosure K2 p n).val.toRingHom.comp (algebraMap k3 (constantExtensionInClosure K2 p n))
  have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : {a : k3 // a ^ (p ^ n) = a} => (⟨ι a, by rw [← map_pow, a.2]⟩ : {x : Cl K' // x ^ (p ^ n) = x})) ⟨?_, ?_⟩)).trans
    (card_pow_eq_self_of_isAlgClosed (E := Cl K') p n hn)
  · intro a b h
    have h' : ι a.1 = ι b.1 :=
      congrArg (fun z : {x : Cl K' // x ^ (p ^ n) = x} => z.1) h
    exact Subtype.ext (ι.injective h')
  · rintro ⟨x, hx⟩
    have hxK : x ∈ constantExtensionInClosure K2 p n :=
      (le_sup_right : IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x} ≤
        K2 ⊔ IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x})
        (IntermediateField.subset_adjoin K' _ hx)
    have hpow : (⟨x, hxK⟩ : constantExtensionInClosure K2 p n) ^ (p ^ n) = ⟨x, hxK⟩ := by
      apply Subtype.ext
      simpa using hx
    have halg : IsAlgebraic k3 (⟨x, hxK⟩ : constantExtensionInClosure K2 p n) :=
      ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero k3 h1, by simp [hpow]⟩
    obtain ⟨a, ha⟩ := hF.2.2 _ halg
    refine ⟨⟨a, ?_⟩, ?_⟩
    · apply (algebraMap k3 (constantExtensionInClosure K2 p n)).injective
      rw [map_pow, ha, hpow]
    · apply Subtype.ext
      show (algebraMap k3 (constantExtensionInClosure K2 p n) a : Cl K') = x
      rw [ha]

end KummerReductionSourceData
end G
end PadicSections
