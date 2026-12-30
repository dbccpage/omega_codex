import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NullOutsideDegreeWindow
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem rankAt_pos {R : Type} [CommRing R] (S : Set (Pl K)) (A : Set (Pos K)) (V : Rep.{0} R (GA K N))
    (f : (chains X S (idRel N R S) A).obj V ⟶ (chains X S (idRel N R S) A).obj V) {i : ℤ} (h : i > 0) :
    ArtinAllFields.OperatorCalculus.RankAt (.id R) f i 0 := by
  have : Subsingleton (((chains X S (idRel N R S) A).obj V).X i) := ExactFreeChains.nonpos X (indSub (idRel N R S) V) i h
  exact (ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (.of_eq .zero ((ModuleCat.isZero_of_subsingleton _).eq_of_src _ _))).rankAt

theorem tot_bound (N s b₀ : ℕ) {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) :
    ∃ b k : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] S, IsLev p S → S.ncard ≤ s → ∀ V : RepCochainComplex R (GA K N), Within b₀ V →
      (∀ a, IsMod S (V.X a)) → ∀ n : ℤ, (b : ℤ) < |n| →
        ArtinAllFields.OperatorCalculus.RankAt (.id R) (((p : R) ^ k) • 𝟙 ((tot (chains X S (idRel N R S) A)).obj V)) n 0 := by
  obtain ⟨b, hb⟩ := high_null (p := p) X hA N s
  refine ⟨b + b₀, (b + b) * (2 * b₀ + 1), fun R _ _ S lev le V z md n hn => ?_⟩
  have := rankAt_tot_smul (x := RingHom.id R) (n := n) (r := 0) (chains X S (idRel N R S) A) z ((p : R) ^ b) fun a ha => ?_
  · simpa [← pow_add, ← pow_mul] using this
  refine ⟨(p : R) ^ b • 𝟙 _, 0, 0, by simp, ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rcases lt_abs.1 hn with h | h
  · exact rankAt_pos X S A _ _ (by omega)
  · exact hb R S lev le _ (md a) _ (by omega)

variable {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S}

theorem isMod_charted {V : Tower N D.K R} (tw : IsTower (wild p D.K) V) (ok : y.Ok) :
    ∀ᶠ i in StageUltrafilter₃, ∀ a, IsMod (D.lev S i.2) (((D.charted y).obj V i).X a) := by
  filter_upwards [D.isChart ok] with i hc a
  have := ok.ring i.1
  refine (tw.mod i a).tensor (hc.isMod F.odd) (Set.union_subset (D.isLev S i.2).wild ?_)
  exact (Num.lev_diff D S i.2).symm.subset.trans Set.sdiff_subset

omit [∀ j, Algebra ℤ_[p] (R j)] in
theorem within_charted {V : Tower N D.K R} {b : ℕ} (z : ∀ i, Within b (V i)) (i : StageIndex₂) :
    Within b ((D.charted y).obj V i) := fun a h =>
  (tensorRight (D.chartMod y i)).map_isZero (z i a h)

theorem stage_bound {𝒜 : ℕ → Set (Pos D.K)} {V : Tower N D.K R} (tw : IsTower (wild p D.K) V) (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    ∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj V i))) n 0 := by
  obtain ⟨b₀, z⟩ := tw.within
  obtain ⟨A, hA, rfl⟩ : ∃ A : Set (Pos D.K), (A = ∅ ∨ A = .univ) ∧ 𝒜 = fun _ => A :=
    h𝒜.elim (fun h => ⟨∅, .inl rfl, h⟩) fun h => ⟨.univ, .inr rfl, h⟩
  obtain ⟨b, k, h⟩ := tot_bound D.X N S.primes.card b₀ hA
  refine ⟨b, k, (isMod_charted D tw ok).mono fun i md n hn => ?_⟩
  have := ok.ring i.1
  exact h (R i.1) _ (D.isLev S i.2) ((Set.ncard_image_le S.primes.finite_toSet).trans_eq (Set.ncard_coe_finset _)) _ (within_charted D z i) md n hn

end ArtinAllFieldsProofs.NullOutsideDegreeWindow
