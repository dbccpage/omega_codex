import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomotopyReduction
open ArtinGalois.Fam

def redLin {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {r s : ℕ} (L : (Fin r → A) →ₗ[A] (Fin s → A)) :
    (Fin r → A') →ₗ[A'] (Fin s → A') := ((LinearMap.toMatrix' L).map φ).mulVecLin

theorem redLin_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {r s : ℕ}
    (L : (Fin r → A) →ₗ[A] (Fin s → A)) (x : Fin r → A) :
    redLin φ L (φ ∘ x) = φ ∘ L x := by
  funext i
  simp only [redLin, Matrix.mulVecLin_apply, Function.comp_apply]
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]

theorem redLin_zero {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {r s : ℕ} :
    redLin φ (0 : (Fin r → A) →ₗ[A] (Fin s → A)) = 0 := by
  simp [redLin]

section cx
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {S : Type} [CommRing S] {rk : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S} {dd : ∀ i, d (i + 1) * d i = 0}
  {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} {h : 𝔞 ≤ 𝔟} {f𝔞 : S →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔞} {f𝔟 : S →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔟}

theorem eq_of_relV {q : ℕ} {x' : (matrixComplexBaseChange rk d dd f𝔟).X q} {x : (matrixComplexBaseChange rk d dd f𝔞).X q}
    (h1 : IsReductionOfBaseChange h f𝔞 f𝔟 q x' x) :
    x' = (⇑(levelQuotientReduction₂ h) ∘ (x : Fin (rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) : Fin (rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) := funext h1

theorem relV_add {q : ℕ} {x' z' : (matrixComplexBaseChange rk d dd f𝔟).X q} {x z : (matrixComplexBaseChange rk d dd f𝔞).X q}
    (h1 : IsReductionOfBaseChange h f𝔞 f𝔟 q x' x) (h2 : IsReductionOfBaseChange h f𝔞 f𝔟 q z' z) : IsReductionOfBaseChange h f𝔞 f𝔟 q (x' + z') (x + z) := by
  intro i
  change x' i + z' i = levelQuotientReduction₂ h (x i + z i)
  rw [map_add, h1 i, h2 i]

theorem relV_d (hf : ∀ a, levelQuotientReduction₂ h (f𝔞 a) = f𝔟 a) (q q' : ℕ) {x' : (matrixComplexBaseChange rk d dd f𝔟).X q}
    {x : (matrixComplexBaseChange rk d dd f𝔞).X q} (h1 : IsReductionOfBaseChange h f𝔞 f𝔟 q x' x) :
    IsReductionOfBaseChange h f𝔞 f𝔟 q' (((matrixComplexBaseChange rk d dd f𝔟).d q q').hom x') (((matrixComplexBaseChange rk d dd f𝔞).d q q').hom x) := by
  by_cases hq : q + 1 = q'
  · subst hq
    rw [eq_of_relV h1]
    intro i
    simp only [matrixComplexBaseChange, toCC, CochainComplex.of_d, ModuleCat.hom_ofHom]
    refine ((RingHom.map_mulVec (levelQuotientReduction₂ h) ((d q).map f𝔞) (x : Fin (rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) i).trans ?_).symm
    rw [Matrix.map_map]
    have e : ⇑(levelQuotientReduction₂ h) ∘ ⇑f𝔞 = ⇑f𝔟 := funext hf
    rw [e]
    rfl
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hq), HomologicalComplex.shape _ _ _ (by simpa using hq)]
    intro i
    exact (map_zero (levelQuotientReduction₂ h)).symm
end cx

end ArtinGaloisProofs.HomotopyReduction

namespace ArtinGalois.Fam
open ArtinGaloisProofs.HomotopyReduction

theorem homotopyReducesModIdeal_holds : ArtinGalois.Fam.HomotopyReducesModIdeal := by
  unfold ArtinGalois.Fam.HomotopyReducesModIdeal
  intro B D c W0 C n j cc F 𝔞 𝔟 h𝔞 h f g f' g' hf hg H
  have hdF : ∀ a, levelQuotientReduction₂ h (Ideal.Quotient.factor h𝔞 a) = Ideal.Quotient.factor (h𝔞.trans h) a := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [levelQuotientReduction₂]
  have hdC : ∀ a, levelQuotientReduction₂ h (Ideal.Quotient.mk 𝔞 a) = Ideal.Quotient.mk 𝔟 a := fun a => by simp [levelQuotientReduction₂]
  let K : ∀ q q', (C.base n (Ideal.Quotient.mk 𝔟)).X q ⟶ (F.cx 𝔟 (h𝔞.trans h)).X q' := fun q q' =>
    ModuleCat.ofHom (redLin (levelQuotientReduction₂ h) (r := C.rk n q) (s := F.rk q') (H.hom q q').hom)
  have hK : ∀ q q' x' x, IsChainReduction C h q x' x →
      IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q'
        ((K q q').hom x') ((H.hom q q').hom x) := by
    intro q q' x' x hx i
    have e : x' = (⇑(levelQuotientReduction₂ h) ∘ (x : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) := funext hx
    subst e
    exact congrFun (redLin_apply (levelQuotientReduction₂ h) (r := C.rk n q) (s := F.rk q') (H.hom q q').hom x) i
  refine ⟨⟨K, ?_, ?_⟩, hK⟩
  · intro q q' hq
    have e : H.hom q q' = 0 := H.zero q q' hq
    apply ModuleCat.hom_ext
    change redLin (levelQuotientReduction₂ h) (r := C.rk n q) (s := F.rk q') (H.hom q q').hom = 0
    rw [e]
    exact redLin_zero _
  · intro q
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x' => ?_
    have hs : ∀ i, ∃ a, levelQuotientReduction₂ h a = (x' : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) i := fun i =>
      Ideal.Quotient.factor_surjective h _
    choose x hx using hs
    have hB : IsChainReduction C h q x' x := fun i => (hx i).symm
    have hdB : ∀ q', IsChainReduction C h q' (((C.base n (Ideal.Quotient.mk 𝔟)).d q q').hom x')
        (((C.base n (Ideal.Quotient.mk 𝔞)).d q q').hom x) := fun q' =>
      relV_d (rk := C.rk n) (d := C.d n) (dd := C.dd n) (h := h) hdC q q' hB
    have l := hf q x' x hB
    have e := congrArg (fun φ => φ.hom x) (H.comm q)
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply] at e ⊢
    rw [e] at l
    have r := relV_add (relV_add (hK _ q _ _ (hdB ((ComplexShape.up ℕ).next q)))
      (relV_d hdF ((ComplexShape.up ℕ).prev q) q (hK q _ _ _ hB))) (hg q x' x hB)
    exact (eq_of_relV l).trans (eq_of_relV r).symm

end ArtinGalois.Fam
