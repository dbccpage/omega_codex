import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageFunctionals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

theorem letter_row_stage {I : Type} {A : I → Type} [∀ i, CommRing (A i)] {X : I → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Module (A i) (X i)] {h : ℕ} (L : (∀ i, X i) →ₗ[∀ i, A i] (Fin h → ∀ i, A i)) {y y' : ∀ i, X i} {i : I}
    (e : y i = y' i) (u : Fin h) : L y u i = L y' u i := by
  classical
  have hc : y - y' = (1 - Pi.single i 1 : ∀ i, A i) • (y - y') := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [e]
    · simp [hk]
  have key := congrArg (fun z => z u i) (congrArg L hc)
  simp only [map_sub, map_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.single_eq_same,
    sub_self, zero_mul] at key
  exact sub_eq_zero.mp key

theorem letter_row_blk {A : Type} [CommRing A] {h : ℕ} (deg : Fin h → ℤ) (j : ℤ) (x : Fin h → A) (u : Fin h) :
    blk deg j x u = if deg u = j then x u else 0 := by
  simp [blk, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem letter_row_katz (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (T : F.Lev) (la la' : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1)
    (i : StageIndex₂) (e : la i = la' i) : stKatz C 𝔫 𝔯 δ T la i = stKatz C 𝔫 𝔯 δ T la' i := by
  unfold stKatz Num.katz; rw [e]

theorem letter_row_onSt (𝔯 : Rings p W) (i : StageIndex₂) (a : (Af C.D.K)ˣ → 𝔯.R i.1) : onSt C 𝔯 i a i = a := by
  unfold onSt; simp

theorem letter_row (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (G : Set StageIndex₂) {h : ℕ} (deg : Fin h → ℤ)
    (s : ∀ j, (stageComplex C 𝔯 𝔫 δ).X j →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R)) (t : ∀ j, (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 δ).X j)
    (hbs : ∀ j, blk deg j ∘ₗ s j = s j) (hbt : ∀ j, t j ∘ₗ blk deg j = t j)
    (hoff : ∀ j (v : (stageComplex C 𝔯 𝔫 δ).X j) (u : Fin h), ∀ i ∉ G, s j v u i = 0)
    (T : F.Lev) (la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1) (j : ℤ) :
    s j ∘ₗ ((opSt C 𝔯 𝔫 δ (C.D.katz n C.S (C.D.kr C.th) T la)).f j).hom ∘ₗ t j
      - Matrix.toLin' (Matrix.of fun u w => if deg u = deg w then (fun i => stMu C 𝔫 𝔯 δ G (s (deg w)) (t (deg w)) T u w i (la i)) else 0)
        ∘ₗ blk deg j = 0 := by
  classical
  apply LinearMap.pi_ext'
  intro w
  apply LinearMap.ext_ring
  funext u i
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.coe_single, Pi.sub_apply, Pi.zero_apply]
  rw [sub_eq_zero]
  have hsu : ∀ (v : (stageComplex C 𝔯 𝔫 δ).X j) (u : Fin h), deg u ≠ j → s j v u = 0 := by
    intro v u hu
    rw [← LinearMap.congr_fun (hbs j) v, LinearMap.comp_apply, letter_row_blk, if_neg hu]
  by_cases hw : deg w = j
  · subst hw
    have hx : blk deg (deg w) (Pi.single w (1 : StageRingProduct 𝔯.R)) = Pi.single w 1 := by
      funext u'
      rw [letter_row_blk]
      by_cases hu' : u' = w
      · subst hu'; simp
      · simp [hu']
    rw [hx, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rw [Matrix.col_apply, Matrix.of_apply]
    by_cases hu : deg u = deg w
    · rw [if_pos hu]
      show _ = stMu C 𝔫 𝔯 δ G (s (deg w)) (t (deg w)) T u w i (la i)
      unfold stMu
      by_cases hi : i ∈ G
      · rw [if_pos hi]
        apply letter_row_stage (s (deg w))
        show ((stKatz C 𝔫 𝔯 δ T la i).f (deg w)).hom (t (deg w) (Pi.single w 1) i) =
          ((stKatz C 𝔫 𝔯 δ T (onSt C 𝔯 i (la i)) i).f (deg w)).hom (t (deg w) (Pi.single w 1) i)
        rw [letter_row_katz C 𝔫 𝔯 δ T la (onSt C 𝔯 i (la i)) i (letter_row_onSt C 𝔯 i (la i)).symm]
      · rw [if_neg hi]; exact hoff _ _ _ _ hi
    · rw [if_neg hu, hsu _ _ hu]
  · have hx : blk deg j (Pi.single w (1 : StageRingProduct 𝔯.R)) = 0 := by
      funext u'
      rw [letter_row_blk]
      by_cases hu' : u' = w
      · subst hu'; simp [hw]
      · simp [hu']
    have ht : t j (Pi.single w 1) = 0 := by
      rw [← LinearMap.congr_fun (hbt j) (Pi.single w 1), LinearMap.comp_apply, hx, map_zero]
    rw [ht, hx]
    simp


end ArtinAllFieldsProofs.StageRingChange
