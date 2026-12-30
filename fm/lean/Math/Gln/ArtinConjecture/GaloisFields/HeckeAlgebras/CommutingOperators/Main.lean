import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CommutingOperators.Conjugation
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.SummandOverLocalRing
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.FreeOverLocalRing
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sum3n3
open ArtinGalois.Fam ArtinGaloisProofs.sum3n

theorem main : OpsIn2 → GalStabIn → OpenFin → FinCc → OpPin → SumAlgL → Sum3 := by
  intro hO hGS hOF _hFC hPin hSA
  obtain ⟨_h6, _h6b, h7, h8T, h8U, h8H, h8R, h8G, h9, _h10, h11, _h12, _h5⟩ := hO
  unfold Sum3
  intro B D c W0 _hN _hS πU hπ n 𝔞 hI
  obtain ⟨hId, hFin⟩ := hOF B D c n 𝔞 hI
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hId
  obtain ⟨cG, hcG⟩ := h8G B D c W0 n 𝔞 hId
  obtain ⟨cP, hcP⟩ := ArtinGalois.Fam.galP3_holds B D c W0 n 𝔞 hI
  refine ⟨max (max c7 cG) (max cP 1), fun cc hcc rk d dd hb hHE => ?_⟩
  have h1 : 1 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcc
  have hc7' : c7 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have hcG' : cG ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have hcP' : cP ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcc
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hId, h1, hc7 cc hc7'⟩
  have eT : ∀ (w : PlaceOutsideLevel D n) (i : Fin D.N), ∃ ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) ψ :=
    fun w i => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
  choose ψT0 hT0 using eT
  have eI : ∀ w : PlaceOutsideLevel D n, ∃ ψ, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 ψ :=
    fun w => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψI0 hI0 using eI
  have eH : ∀ hh : RamifiedHeckeFunction D c W0, ∃ ψ, IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ := fun hh => h8H B D c W0 n 𝔞 cc hop hh
  choose ψH0 hH0 using eH
  have eU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, ∃ ψ,
      IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) ψ :=
    fun w => h8U B D c W0 n 𝔞 cc hop w.1 w.2 (πU w) (hπ w)
  choose ψU0 hU0 using eU
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := by
    intro w i
    by_cases hi : i ≤ B.b + 1
    · obtain ⟨hR1, -, -⟩ := h8R B D c W0 n 𝔞 cc hop w.1 w.2
      obtain ⟨ψ, hψ⟩ := hR1 i hi
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨𝟙 _, fun h => absurd h hi⟩
  choose ψP0 hP0 using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := by
    intro w i
    by_cases hi : i ≤ B.b
    · obtain ⟨-, hR2, -⟩ := h8R B D c W0 n 𝔞 cc hop w.1 w.2
      obtain ⟨ψ, hψ⟩ := hR2 i hi
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨𝟙 _, fun h => absurd h hi⟩
  choose ψM0 hM0 using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc), ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ := by
    intro γ hγ'
    by_cases hγ : GalK D γ
    · obtain ⟨φ, hφ⟩ := hcG cc hcG' hop γ hγ hγ' (fun u hu a ha => hGS B D n cc γ hγ h1 u hu a ha)
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h => absurd h hγ⟩
  choose ψG0 hG0 using eG
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := hFin
  have gU := good_U (h9 B) hop hU0 hP0 hM0
  have gR := fun w i (hi : i ≤ B.b + 1) => good_R (h9 B) h11 hop hU0 hP0 hM0 (atP hP0 w i hi) (Or.inl ⟨i, hP0 w i hi⟩)
  have gM := fun w i (hi : i ≤ B.b) => good_R (h9 B) h11 hop hU0 hP0 hM0 (atM hM0 w i hi) (Or.inr (Or.inl ⟨i, hM0 w i hi⟩))
  have hcomm := ops_comm (good_ops gU gR gM)
  have hconj : ∀ ω : OmT D c W0 n, ∃ σ : Equiv.Perm (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ⊕
      (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))),
      (∀ a, (σ a).isLeft = a.isLeft) ∧ ∀ a, ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ,
        OpX ψT0 ψI0 ψH0 ψU0 ψP0 ψM0 ψG0 ω ≫ Sum.elim (U3 D c W0 n 𝔞 cc ψU0 ψP0) (N3 D c W0 n 𝔞 cc ψP0 ψM0) (σ a) =
          (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • (Sum.elim (U3 D c W0 n 𝔞 cc ψU0 ψP0) (N3 D c W0 n 𝔞 cc ψP0 ψM0) a ≫
            OpX ψT0 ψI0 ψH0 ψU0 ψP0 ψM0 ψG0 ω) := by
    rintro (⟨w, i⟩ | w | hh | w | ⟨w, j⟩ | ⟨w, j⟩ | γ)
    · exact conj_of_good (good_G (h9 B) hop hU0 hP0 hM0 w.2
        (Or.inl ⟨w.2, Or.inl ⟨i.val + 1, Nat.succ_pos _, Nat.succ_le_of_lt i.isLt, hT0 w i⟩⟩))
    · exact conj_of_good (good_G (h9 B) hop hU0 hP0 hM0 w.2 (Or.inl ⟨w.2, Or.inr (hI0 w)⟩))
    · exact conj_of_good (good_H (h9 B) hop hU0 hP0 hM0 (hH0 hh))
    · exact conj_of_good (gU w)
    · exact conj_of_good (gR w j.val (by omega))
    · exact conj_of_good (gM w j.val (by omega))
    · exact hcP cc hcP' πU hπ ψU0 ψP0 ψM0 hU0 hP0 hM0 γ.1 γ.2.1 γ.2.2 (ψG0 γ.1 γ.2.2) (hG0 γ.1 γ.2.2 γ.2.1)
  obtain ⟨rk', d', dd', hb', t, ht, key⟩ := hSA (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun _ => ArtinGaloisProofs.FiniteModelFreeOverLocalRing.isLocal hI) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) rk d dd hb hHE
    _ _ (OmT D c W0 n) (U3 D c W0 n 𝔞 cc ψU0 ψP0) (N3 D c W0 n 𝔞 cc ψP0 ψM0) (OpX ψT0 ψI0 ψH0 ψU0 ψP0 ψM0 ψG0) hcomm hconj
  refine ⟨rk', d', dd', hb', t, ht, ?_⟩
  intro ψT ψI ψH ψU ψP ψM ψG hT hI hH hU hP hM hG
  obtain ⟨pT, pI, pH, pU, pP, pM, pG⟩ := hPin B D c W0 n 𝔞 cc hop
  have qT : ∀ w i, ψT w i = ψT0 w i := fun w i =>
    pT w.1 (i.val + 1) _ _ w.2 (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt) (hT w i) (hT0 w i)
  have qI : ∀ w, ψI w = ψI0 w := fun w => pI w.1 _ _ w.2 (hI w) (hI0 w)
  have qH : ∀ hh, ψH hh = ψH0 hh := fun hh => pH hh _ _ (hH hh) (hH0 hh)
  have qU : ∀ w, ψU w = ψU0 w := fun w => pU w.1 (πU w) _ _ w.2 (hU w) (hU0 w)
  have qP : ∀ w i, i ≤ B.b + 1 → ψP w i = ψP0 w i := fun w i hi => pP w.1 i _ _ w.2 (hP w i hi) (hP0 w i hi)
  have qM : ∀ w i, i ≤ B.b → ψM w i = ψM0 w i := fun w i hi => pM w.1 i _ _ w.2 (hM w i hi) (hM0 w i hi)
  have qG : ∀ γ (hγ : GalK D γ) hγ', ψG γ hγ' = ψG0 γ hγ' := fun γ hγ hγ' =>
    pG γ hγ hγ' _ _ (hG γ hγ hγ') (hG0 γ hγ' hγ)
  have e1 : U3 D c W0 n 𝔞 cc ψU ψP = U3 D c W0 n 𝔞 cc ψU0 ψP0 := by
    funext j
    rcases j with w | w
    · simp only [U3, qU w]
    · simp only [U3, qP w _ le_rfl]
  have e2 : N3 D c W0 n 𝔞 cc ψP ψM = N3 D c W0 n 𝔞 cc ψP0 ψM0 := by
    funext j
    rcases j with ⟨w, i⟩ | ⟨w, i⟩
    · simp only [N3, qP w i.val (by omega)]
    · simp only [N3, qM w i.val (by omega), qP w _ le_rfl]
  have e3 : OpX ψT ψI ψH ψU ψP ψM ψG = OpX ψT0 ψI0 ψH0 ψU0 ψP0 ψM0 ψG0 := by
    funext ω
    rcases ω with ⟨w, i⟩ | w | hh | w | ⟨w, j⟩ | ⟨w, j⟩ | γ
    · simp only [OpX, qT w i]
    · simp only [OpX, qI w]
    · simp only [OpX, qH hh]
    · simp only [OpX, qU w]
    · simp only [OpX, qP w j.val (by omega)]
    · simp only [OpX, qM w j.val (by omega)]
    · simp only [OpX, qG γ.1 γ.2.1 γ.2.2]
  show Matches _ _ _ _ (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) _ _ (OpX ψT ψI ψH ψU ψP ψM ψG)
  rw [e1, e2, e3]
  exact key

end ArtinGaloisProofs.sum3n3

theorem ArtinGalois.Fam.sum3N3_holds : ArtinGalois.Fam.Sum3N3 := by
  unfold ArtinGalois.Fam.Sum3N3
  exact ArtinGaloisProofs.sum3n3.main
