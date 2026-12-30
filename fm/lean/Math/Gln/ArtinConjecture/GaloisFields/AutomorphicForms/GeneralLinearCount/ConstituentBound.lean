import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalSpaceEquality

theorem cuspEq {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (P Q : AutomorphicRepresentationsGL.Cusp k (Fin n)) (uP : P.Unitary)
    (uQ : Q.Unitary) (T : Finset (AutomorphicTensorProduct.Pl k)) (h : ∀ w ∉ T, AutomorphicTensorProduct.sat (P.loc w) = AutomorphicTensorProduct.sat (Q.loc w)) : P = Q := by
  have e : ({AutomorphicTensorProduct.cf P hn} : AutomorphicTensorProduct.Isob k) = {AutomorphicTensorProduct.cf Q hn} := by
    refine BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k _ _ ?_ ?_ ?_
    · intro a m
      rw [Multiset.mem_singleton.1 m]; exact uP
    · intro a m
      rw [Multiset.mem_singleton.1 m]; exact uQ
    · refine Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw => ?_)
      by_contra hT
      apply hw
      simpa [AutomorphicTensorProduct.satI] using h w hT
  have e2 : AutomorphicTensorProduct.cf P hn = AutomorphicTensorProduct.cf Q hn := Multiset.singleton_inj.1 e
  unfold AutomorphicTensorProduct.cf at e2
  simpa using congrArg Subtype.val e2

end ArtinGaloisProofs.CuspidalSpaceEquality

theorem ArtinGalois.GL.h_group_holds : ArtinGalois.GL.H_group := by
  unfold ArtinGalois.GL.H_group ArtinGalois.GL.Group
  intro hM p _ d1 d2 d3 κ _ Sf f₀ r₀ w₀ w₁ w₁' _ _ _ _ _ e₀ B _ _ _ _ _ C A F l π₀ σ₀ hOk
  have hp : (p : ℕ).Prime := Fact.out
  obtain ⟨hU, hD, hH, -⟩ := hOk
  have hodd : Odd p := ⟨d3.b, d3.hb⟩
  obtain ⟨c, hc⟩ := hM d2.k B p C Sf A F l hU hodd hp.one_lt hD hH
  refine ⟨c, fun r π σ Pi hind hy y₀ => ?_⟩
  set s := Finset.univ.filter fun y => ∀ w ∉ Sf, w ≠ w₁ → w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ →
    AutomorphicTensorProduct.sat ((Pi y).loc w) = AutomorphicTensorProduct.sat ((Pi y₀).loc w) with hs
  refine hc (Pi y₀) s.card (fun i => π (s.equivFin.symm i).1)
    (hind.comp (Subtype.val_injective.comp s.equivFin.symm.injective)) fun i => ?_
  obtain ⟨h1, h2, h3⟩ := hy (s.equivFin.symm i).1
  refine ⟨⟨_, h1⟩, ?_⟩
  have hmem := (Finset.mem_filter.1 (s.equivFin.symm i).2).2
  have e : Pi (s.equivFin.symm i).1 = Pi y₀ := ArtinGaloisProofs.CuspidalSpaceEquality.cuspEq hp.pos _ _ h2.unit ((hy y₀).2.1).unit
    (insert w₁ (insert (AutomorphyLiftingStatement.conjPlace d2.k w₁) Sf)) fun w hw => by
      simp only [Finset.mem_insert, not_or] at hw
      exact hmem w hw.2.2 hw.1 hw.2.1
  rw [← e]
  exact h2
