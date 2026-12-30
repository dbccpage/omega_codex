import Mathlib

noncomputable section

namespace PadicSections.G.EndomorphismIsFrobeniusPower

theorem frob_pow {R : Type} [Field R] (p : ℕ) [Fact p.Prime] [CharP R p] (N : ℕ) (hN : 1 ≤ N)
    (φ : R →+* R) : ∃ k : ℕ, ∀ r : R, r ^ (p ^ N) = r → φ r = r ^ (p ^ k) := by
  classical
  have hp : p.Prime := Fact.out
  let F : Subfield R := (iterateFrobenius R p N).eqLocusField (RingHom.id R)
  have hF : ∀ r : R, r ∈ F ↔ r ^ (p ^ N) = r := fun r => by
    change iterateFrobenius R p N r = RingHom.id R r ↔ _
    rw [iterateFrobenius_def]; rfl
  have hq : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  haveI : Finite F := by
    have hfin : {r : R | r ^ (p ^ N) = r}.Finite := by
      refine ((Polynomial.X ^ (p ^ N) - Polynomial.X : Polynomial R).roots.toFinset.finite_toSet).subset ?_
      intro r hr
      simp only [Set.mem_setOf_eq] at hr
      simp only [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero R hq), Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hr, sub_self]
    exact (hfin.subset fun r hr => (hF r).1 hr).to_subtype
  haveI : CharP F p := (RingHom.charP_iff_charP (F.subtype) p).mpr inferInstance
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hmap : ∀ r ∈ F, φ r ∈ F := fun r hr => by
    rw [hF] at hr ⊢; rw [← map_pow, hr]
  let φF : F →+* F := φ.restrict F F hmap
  have hφF : ∀ r : F, (φF r : R) = φ r := fun r => rfl
  have hinj : Function.Injective φF := φF.injective
  have hbij : Function.Bijective φF := Finite.injective_iff_bijective.1 hinj
  let eR : F ≃+* F := RingEquiv.ofBijective φF hbij
  let eA : F ≃ₐ[ZMod p] F := AlgEquiv.ofRingEquiv (f := eR) (fun x => by
    have := RingHom.ext_zmod ((eR : F →+* F).comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) F)
    exact congrArg (fun f : ZMod p →+* F => f x) this)
  haveI : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsAlgebraic.of_finite (ZMod p) F
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2 eA
  refine ⟨n.1, fun r hr => ?_⟩
  have h1 := congrArg (fun f : F ≃ₐ[ZMod p] F => (f ⟨r, (hF r).2 hr⟩ : R)) hn
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h1
  rw [← hφF ⟨r, (hF r).2 hr⟩]
  change ((eA ⟨r, _⟩ : F) : R) = _
  rw [← h1]
  push_cast
  rfl

end PadicSections.G.EndomorphismIsFrobeniusPower
