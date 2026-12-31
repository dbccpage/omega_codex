import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Abelianization.Defs

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups

theorem mem_commutator_of_characters_eq_one {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (g : P)
    (h : ∀ (k : ℕ) (χ : P →* Multiplicative (ZMod (p ^ k))), χ g = 1) : g ∈ commutator P := by
  classical
  by_contra hg
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization P)
  have hA : IsPGroup p (Abelianization P) := hP.of_surjective Abelianization.of QuotientGroup.mk_surjective
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hA
  have h1 : Abelianization.of g ≠ 1 := fun h1 => hg ((QuotientGroup.eq_one_iff g).1 h1)
  have h2 : e (Abelianization.of g) ≠ 1 := fun h2 => h1 ((MulEquiv.map_eq_one_iff e).1 h2)
  obtain ⟨i, hi⟩ : ∃ i, e (Abelianization.of g) i ≠ 1 := by
    by_contra hc
    push_neg at hc
    exact h2 (funext hc)
  have hcard : Nat.card (Abelianization P) = ∏ i, n i := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    congr 1
    funext i
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (n i))), Nat.card_zmod]
  have hdvd : n i ∣ p ^ k := by
    rw [← hk, hcard]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
  let f : Multiplicative (ZMod (n i)) ≃* Multiplicative (ZMod (p ^ j)) :=
    (ZMod.ringEquivCongr hj).toAddEquiv.toMultiplicative
  let χ : P →* Multiplicative (ZMod (p ^ j)) :=
    (f.toMonoidHom.comp (Pi.evalMonoidHom (fun i => Multiplicative (ZMod (n i))) i)).comp
      (e.toMonoidHom.comp Abelianization.of)
  exact hi ((MulEquiv.map_eq_one_iff f).1 (h j χ))

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
