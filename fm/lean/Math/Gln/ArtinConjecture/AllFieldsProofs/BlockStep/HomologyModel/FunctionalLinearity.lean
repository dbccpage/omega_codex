import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageFunctionals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem stMu_loc (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) {h : ℕ} {j : ℤ}
    (s : (stageComplex C 𝔯 𝔫 δ).X j →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R)) (u : Fin h) (i : StageIndex₂) (x y : (stageComplex C 𝔯 𝔫 δ).X j)
    (e : x i = y i) : s x u i = s y u i := by
  classical
  have key : ∀ z : (stageComplex C 𝔯 𝔫 δ).X j, s z u i = s ((Pi.single i 1 : StageRingProduct 𝔯.R) • z) u i := by
    intro z
    rw [map_smul]
    show s z u i = (Pi.single i 1 : StageRingProduct 𝔯.R) i * s z u i
    simp
  have hxy : (Pi.single i 1 : StageRingProduct 𝔯.R) • x = (Pi.single i 1 : StageRingProduct 𝔯.R) • y := by
    funext i'
    show (Pi.single i 1 : StageRingProduct 𝔯.R) i' • x i' = (Pi.single i 1 : StageRingProduct 𝔯.R) i' • y i'
    by_cases hi : i' = i
    · subst hi; rw [e]
    · simp [Pi.single_eq_of_ne hi]
  rw [key x, key y, hxy]

theorem stKatz_loc (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (T : F.Lev) (la la' : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1) (i : StageIndex₂)
    (e : la i = la' i) : stKatz C 𝔫 𝔯 δ T la i = stKatz C 𝔫 𝔯 δ T la' i := by
  unfold stKatz Num.katz; rw [e]

theorem stMu_lin [NeZero n] (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (G : Set StageIndex₂) {h : ℕ} {j : ℤ}
    (s : (stageComplex C 𝔯 𝔫 δ).X j →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R)) (t : (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 δ).X j)
    (T : F.Lev) (hT : IsDeepModulus C.S T) (u w : Fin h) :
    ∀ (i : StageIndex₂) (a b : (Af C.D.K)ˣ → 𝔯.R i.1), IsClassFn (C.D.lev T i.2) a → IsClassFn (C.D.lev T i.2) b → ∀ c : 𝔯.R i.1,
      stMu C 𝔫 𝔯 δ G s t T u w i (c • a + b) = c * stMu C 𝔫 𝔯 δ G s t T u w i a + stMu C 𝔫 𝔯 δ G s t T u w i b := by
  classical
  intro i a b ha hb c
  unfold stMu
  split_ifs with hG
  swap
  · simp
  set v := t (Pi.single w 1)
  set c' : StageRingProduct 𝔯.R := Pi.single i c with hc'
  have hci : c' i = c := by simp [hc']
  have hon : ∀ x : (Af C.D.K)ˣ → 𝔯.R i.1, onSt C 𝔯 i x i = x := fun x => by simp [onSt]
  set xa := ((opSt C 𝔯 𝔫 δ (C.D.katz n C.S (C.D.kr C.th) T (onSt C 𝔯 i a))).f j).hom v
  set xb := ((opSt C 𝔯 𝔫 δ (C.D.katz n C.S (C.D.kr C.th) T (onSt C 𝔯 i b))).f j).hom v
  have hst : ((opSt C 𝔯 𝔫 δ (C.D.katz n C.S (C.D.kr C.th) T (onSt C 𝔯 i (c • a + b)))).f j).hom v i = (c' • xa + xb) i := by
    show ((stKatz C 𝔫 𝔯 δ T (onSt C 𝔯 i (c • a + b)) i).f j).hom (v i) = c' i • xa i + xb i
    rw [stKatz_loc C 𝔫 𝔯 δ T (onSt C 𝔯 i (c • a + b)) (fun i' => c' i' • onSt C 𝔯 i a i' + onSt C 𝔯 i b i') i
      (by simp only [hon, hci]),
      stKatz_linear C 𝔫 𝔯 δ T hT (onSt C 𝔯 i a) (onSt C 𝔯 i b) c' i (by rw [hon]; exact ha) (by rw [hon]; exact hb)]
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.smul_f_apply, ModuleCat.hom_add, ModuleCat.hom_smul]
    rfl
  rw [stMu_loc C 𝔫 𝔯 δ s u i _ _ hst, map_add, map_smul]
  show c' i * s xa u i + s xb u i = _
  rw [hci]

end ArtinAllFieldsProofs.StageRingChange
