import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.BasicComplexIsomorphism
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Complex
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FunctionalLinearity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FunctionalBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.LetterRows
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.ClassFunctionApproximation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageTransfer
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem exists_rep_join (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered)
    (disc : f' (𝔯'.x y.disc) ≠ 0) :
    ∃ (h : ℕ) (Z : ZetaOperators h F 𝔯'.Λ) (c : StageRingProduct 𝔯'.R), f' (𝔯'.x c) ≠ 0 ∧ IsRepSt C f' 𝔫 y Z c := by
  classical
  have : NeZero n := ⟨pos⟩
  obtain ⟨r, hr⟩ := rankAt_stageComplex C f' 𝔫 pos ch ok nb disc
  obtain ⟨h, deg, c, s, t, hc, hbs, hbt, hsd, hdt, hst, hts⟩ := refine_complex _ r hr
  obtain ⟨G, hG, hbc⟩ := exists_baseChange_comm_katz C 𝔫 ok
  have hm0 : ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ u w : Fin h, ∃ m : Iwasawa 𝔯'.Λ (ClassGroupModTorsion T),
      ∀ (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯) (μ' : ∀ i : StageIndex₂, ((Af C.D.K)ˣ → 𝔯.R i.1) → 𝔯.R i.1),
      (∀ (i : StageIndex₂) a b, IsClassFn (C.D.lev T i.2) a → IsClassFn (C.D.lev T i.2) b → ∀ c : 𝔯.R i.1, μ' i (c • a + b) = c * μ' i a + μ' i b) →
      (∀ (i : StageIndex₂) a, IsClassFn (C.D.lev T i.2) a → μ' i (φ.φ i ∘ a) = φ.φ i (stMu C 𝔫 𝔯' y.δ G (s (deg w)) (t (deg w)) T u w i a)) →
      ∀ l la, CyclicPatchedModules.IsLetter l → C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la → 𝔯.x (fun i => μ' i (la i)) = CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f m) l :=
    fun T hT u w => ArtinAllFields.EF.BlockStep₂.Ctx.exists_measure C (stMu C 𝔫 𝔯' y.δ G (s (deg w)) (t (deg w)) T u w)
      (stMu_lin C 𝔫 𝔯' y.δ G (s (deg w)) (t (deg w)) T hT u w)
  choose m hm using hm0
  let Z : ZetaOperators h F 𝔯'.Λ := fun T => Matrix.of fun u w => if hT : IsDeepModulus C.S T then (if deg u = deg w then m T hT u w else 0) else 0
  refine ⟨h, Z, c, hc, deg, fun T u w hne => ?_, fun 𝔯 φ 𝔞 h𝔞 => ?_⟩
  · simp only [Z, Matrix.of_apply, hne, if_false, dite_eq_ite, ite_self]
  choose β hβ hd hK using fun i (hi : i ∈ G) => hbc 𝔯 φ i hi
  let β' : ∀ (j : ℤ) (i : StageIndex₂), (stageComplex₂ C 𝔫 𝔯' y.δ i).X j →ₛₗ[(φ.φ i).toRingHom] (stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).X j :=
    fun j i => if hi : i ∈ G then β i hi j else 0
  have eβ : ∀ j i (hi : i ∈ G), β' j i = β i hi j := fun j i hi => dif_pos hi
  obtain ⟨s', t', i1, i2, i3, i4, i5, i6, hs, ht, hoff⟩ := carry C 𝔫 f' deg c s t hbs hbt hsd hdt hst hts G hG 𝔯 φ β'
    (fun j i hi => by rw [eβ j i hi]; exact hβ i hi j) (fun j j' i hi v => by rw [eβ j i hi, eβ j' i hi]; exact hd i hi j j' v) 𝔞 h𝔞
  refine ⟨s', t', i1, i2, i3, i4, i5, i6, fun T hT l hl => ?_⟩
  have hla : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) (Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T))) := approx_eps C 𝔯 T l hl
  refine ⟨Matrix.of fun u w => if deg u = deg w then
      (fun i => stMu C 𝔫 𝔯 (y.map φ.sq).δ G (s' (deg w)) (t' (deg w)) T u w i (Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T)) i))
      else 0, ?_, fun j => ?_⟩
  · ext u w
    simp only [Matrix.map_apply, Matrix.of_apply, Z, dif_pos hT]
    by_cases e : deg u = deg w
    · simp only [if_pos e]
      refine hm T hT u w 𝔯 φ _ (stMu_lin C 𝔫 𝔯 _ G _ _ T hT u w) (fun i a ha => ?_) l _ hl hla
      by_cases hi : i ∈ G
      · exact stMu_change C 𝔫 φ G (s (deg w)) (t (deg w)) (s' (deg w)) (t' (deg w)) T u w i hi (β' (deg w) i)
          (fun la hla v => by rw [eβ _ i hi]; exact hK i hi T hT la hla (deg w) v) (hs (deg w) i hi) (ht (deg w) i hi) a ha
      · simp only [stMu, if_neg hi, map_zero]
    · simp only [if_neg e, map_zero]
      exact (hl.integ_linear.map_zero).symm
  · rw [show C.katz 𝔯 n l = C.D.katz n C.S (C.D.kr C.th) T (Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T))) from rfl,
      letter_row C 𝔫 𝔯 _ G deg s' t' i1 i2 hoff T _ j]
    exact Submodule.zero_mem _

end ArtinAllFieldsProofs.StageRingChange
