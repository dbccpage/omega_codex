import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.Basis
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.FrobeniusFixedPoints

namespace PadicSections
namespace G

theorem card_pow_char_eq_self (p : ℕ) (k : Type) [Field k] [CharP k p] (hp : p.Prime) :
    Nat.card {c : k // c ^ p = c} = p := by
  have := Fact.mk hp
  let g : ZMod p → {c : k // c ^ p = c} := fun x =>
    ⟨ZMod.castHom (dvd_refl p) k x, by rw [← map_pow, ZMod.pow_card]⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => ZMod.castHom_injective k (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨n, hn⟩ := PadicSections.K.FrobeniusFixedPrimeField.prime_fixed hp c.1 c.2
    exact ⟨(n : ZMod p), Subtype.ext (by simp [g, hn])⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_zmod]

theorem card_fixed_eq_pow_finrank_of_bijective (p : ℕ) (k W : Type) [Field k] [IsAlgClosed k] [CharP k p]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (hp : p.Prime) (ψ : W →+ W)
    (hinj : Function.Injective ψ) (hs : ∀ (c : k) (w : W), ψ (c ^ p • w) = c • ψ w) :
    Finite {w : W // ψ w = w} ∧ Nat.card {w : W // ψ w = w} = p ^ Module.finrank k W := by
  have hbij := PadicSections.K.FrobeniusFixedPrimeField.bij hp ψ hinj hs
  let e : W ≃+ W := AddEquiv.ofBijective ψ hbij
  have he : ∀ w, e w = ψ w := fun w => rfl
  let ph : W →+ W := e.symm.toAddMonoidHom
  have hph : ∀ w, ph w = e.symm w := fun w => rfl
  have hph_s : ∀ (c : k) (v : W), ph (c • v) = c ^ p • ph v := by
    intro c v
    apply e.injective
    rw [hph, hph, e.apply_symm_apply, he, hs, ← he, e.apply_symm_apply]
  obtain ⟨b, hbfix, hbrep⟩ := PadicSections.K.langSemilinearFixedBasis_holds p k W ph hp inferInstance inferInstance e.symm.bijective hph_s
  have hfix_iff : ∀ w, ψ w = w ↔ ph w = w := by
    intro w
    rw [hph, ← he]
    exact ⟨fun h => e.symm_apply_eq.2 h.symm, fun h => (e.symm_apply_eq.1 h).symm⟩
  have hbψ : ∀ i, ψ (b i) = b i := fun i => (hfix_iff _).2 (hbfix i)
  let S := {c : k // c ^ p = c}
  let T : {w : W // ψ w = w} ≃ (Fin (Module.finrank k W) → S) :=
    { toFun := fun w i => ⟨b.repr w.1 i, hbrep w.1 ((hfix_iff _).1 w.2) i⟩
      invFun := fun a => ⟨∑ i, (a i : k) • b i, by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← (a i).2]
        rw [hs, hbψ]⟩
      left_inv := fun w => Subtype.ext (b.sum_repr w.1)
      right_inv := fun a => funext fun i => Subtype.ext (by
        simp only
        rw [b.repr_sum_self]) }
  have hS : Nat.card S = p := card_pow_char_eq_self p k hp
  have hSf : Finite S := Nat.finite_of_card_ne_zero (by rw [hS]; exact hp.ne_zero)
  refine ⟨Finite.of_equiv _ T.symm, ?_⟩
  rw [Nat.card_congr T, Nat.card_fun, hS, Nat.card_eq_fintype_card, Fintype.card_fin]

end G
end PadicSections
