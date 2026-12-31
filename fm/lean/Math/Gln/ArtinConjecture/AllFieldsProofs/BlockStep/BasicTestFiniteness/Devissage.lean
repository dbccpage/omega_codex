import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.TrivialModule
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.DevissageHomology
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.TorusQuotientBound
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.BoundedDegrees
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

theorem dev {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)
    (pos : n ≠ 0) (s : ℕ) :
    ∃ (L : ℕ) (Φ : (ℤ → ℕ) → ℤ →₀ ℕ), ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
      (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s → ∀ (d : R) (r : ℤ → ℕ),
      (∀ j, ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {(p : R)})) (d • 𝟙 ((lowChainFunctor X S B (Fin.init δ)).obj (triv S 𝔫 R R))) j (r j)) →
      ∀ j, ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {(p : R)})) (d ^ L • 𝟙 ((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R))) j (Φ r j) := by
  classical
  obtain ⟨lo, hi, hb⟩ := bounded X 𝔫 pos s
  obtain ⟨N, hN⟩ := DevissageTorus.torus_bound 𝔫 s
  obtain ⟨e, he⟩ := 𝔫.pow
  set L := N * (𝔫.Q - 1) + 1 with hLdef
  let bd : (ℤ → ℕ) → ℤ → ℕ := fun r j => L * (N * r j + 3 ^ L * (N * r j + N * r (j + 1)))
  refine ⟨L, fun r => Finsupp.onFinset (Finset.Icc lo hi) (fun j => if lo ≤ j ∧ j ≤ hi then bd r j else 0) ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc]
    by_contra hn
    exact hj (if_neg hn)
  intro R _ _ _ S δ hδ hs d r hr j
  simp only [Finsupp.onFinset_apply]
  split_ifs with hj
  · obtain ⟨hfinA, hcard⟩ := hN S hδ.lev hs
    letI : Fintype (DevissageModule.AdditiveTorusQuotient S 𝔫) := Fintype.ofFinite _
    have le : B.V ⊆ S := 𝔫.wild.trans hδ.lev.wild
    obtain ⟨Ψ, ε, t, hε, ht⟩ := DevissageModule.facts (R := R) 𝔫 hδ.lev.finite
    obtain ⟨θ, h1, h2⟩ := DevissageModule.transport (isSum X le hδ pos).1 (DevissageModule.isLevel_basic_self 𝔫) (DevissageModule.isLv_trivial 𝔫) Ψ ε t hε ht
    have hA : ∀ a : DevissageModule.AdditiveTorusQuotient S 𝔫, p ^ (e + 1) • a = 0 := fun a => by
      rw [← he, ← DevissageModule.torusQuotientMk_rep S 𝔫 a]
      exact DevissageModule.smul_torusQuotientMk_eq_zero S 𝔫 _
    have hc : Fintype.card (DevissageModule.AdditiveTorusQuotient S 𝔫) ≤ N := by rw [← Nat.card_eq_fintype_card]; exact hcard
    have hL : Fintype.card (DevissageModule.AdditiveTorusQuotient S 𝔫) * (p ^ (e + 1) - 1) < L := by
      rw [← he, hLdef]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hc)
    have hp : Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    refine DevissageHomological.rankAt_mono (DevissageHomological.main θ (fun c => (lowChainFunctor X S B (Fin.init δ)).map (t c))
      ((lowChainFunctor X S B (Fin.init δ)).map ε) h1 h2 p e hp hA hL d j (hr j) (hr (j + 1))) ?_
    show _ ≤ L * (N * r j + 3 ^ L * (N * r j + N * r (j + 1)))
    gcongr
  · have hj' : j < lo ∨ hi < j := by
      by_contra hn
      push_neg at hn
      exact hj hn
    simpa using DevissageHomological.rankAt_smul (hb R S δ hδ hs j hj') (d ^ L)

end ArtinAllFieldsProofs.BasicTestFiniteness
