import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.Devissage
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.CompactInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BasicTestFiniteness
open ArtinAllFields ArtinAllFields.EF
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

theorem finite_stage {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W]
    [Algebra ℤ_[p] W] [IsCoef p W] (C : Ctx F W) {𝔯 : Rings p W} {k : Type} [Field k] (f : 𝔯.Λ →+* k)
    {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (nb : y.Numbered) (disc : f (𝔯.x y.disc) ≠ 0) :
    ∃ (𝔞 : Ideal (StageRingProduct 𝔯.R)) (d : StageRingProduct 𝔯.R), 𝔞.FG ∧ 𝔞 ≤ RingHom.ker (f.comp 𝔯.x) ∧ f (𝔯.x d) ≠ 0 ∧
      ∃ r : ℤ →₀ ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ j, ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom (fun i : StageIndex₂ => 𝔯.R i.1) i)))
        (d i • 𝟙 ((lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)).obj (𝔫.basic (𝔯.R i.1) (C.D.lev C.S i.2) (𝔯.R i.1)))) j (r j) := by
  obtain ⟨d, hd, r, hr⟩ := compactInd_finite C f 𝔫 pos ch ok nb disc
  obtain ⟨L, Φ, hΦ⟩ := dev C.D.X 𝔫 pos C.S.primes.card
  refine ⟨Ideal.span {(p : StageRingProduct 𝔯.R)}, d ^ L, Submodule.fg_span_singleton _, ?_, ?_, Φ r, ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [ch]
  · rw [map_pow, map_pow]; exact pow_ne_zero _ hd
  filter_upwards [hr] with i hi j
  have e : (Ideal.span {(p : StageRingProduct 𝔯.R)}).map (Pi.evalRingHom (fun i : StageIndex₂ => 𝔯.R i.1) i) = Ideal.span {(p : 𝔯.R i.1)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [e]
  let δ : Fin (n + 1) → (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ := Fin.snoc (α := fun _ => (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ) (C.D.stageCharacter₂ y i) 1
  have hδ : Fin.init δ = C.D.stageCharacter₂ y i := Fin.init_snoc _ _
  have ch' : IsChar p (C.D.lev C.S i.2) δ := by
    have c := Num.isChar C.D ok i
    refine ⟨c.lev, c.nil, fun l => ?_⟩
    induction l using Fin.lastCases with
    | last =>
      simp only [δ, Fin.snoc_last]
      exact IsLocallyConstant.of_constant _ fun _ _ => rfl
    | cast l => simpa [δ] using c.smooth l
  have card : (C.D.lev C.S i.2).ncard ≤ C.S.primes.card := by
    unfold Num.lev
    exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
  have := hΦ (𝔯.R i.1) (C.D.lev C.S i.2) δ ch' card (d i) r (by rw [hδ]; exact hi) j
  rw [hδ] at this
  simpa only [Pi.pow_apply] using this

end ArtinAllFieldsProofs.BasicTestFiniteness
