import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.ReductionRelations
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
noncomputable section

theorem ArtinGalois.Fam.konigTopN_holds : ArtinGalois.Fam.KonigTopN := by
  unfold ArtinGalois.Fam.KonigTopN
  intro hFin hHtp hLT hLR hAK hOF
  unfold ArtinGalois.Fam.KonigTop
  intro B D c W0 C n j cc F e e0 htw hTK hRed hRed0
  unfold ArtinGalois.Fam.FiniteModelRetractData.TopAll
  intro w kk ψ0 hψ0
  obtain ⟨ψ, hψt, hψs, hψ0r⟩ := hLT B D c W0 n j cc w kk ψ0 htw hψ0
  have hfin : ∀ k, Finite (LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k) := fun k => (hOF B D c n _ (hAK B D c n j k)).2
  let f := fun k => C.opA n (aK D c n j k) _ (C.opT_isChain n (T D c n w (kk.val + 1))) ≫ (e k).i
  let g := fun k => (e k).i ≫ F.a _ (freeIdeal_le_indexedIdeal D c n j k) ≫ cochainMapOfHom D (ψ k) ≫ F.b _ (freeIdeal_le_indexedIdeal D c n j k)
  let S := fun k => Homotopy (f k) (g k)
  have iF : ∀ k, Finite (S k) := fun k =>
    (hFin B D c W0 C n j cc F _ (freeIdeal_le_indexedIdeal D c n j k) (hfin k)).2 (f k) (g k)
  have iN : ∀ k, Nonempty (S k) := fun k => hTK k w kk ψ0 (ψ k) hψ0 (hψt k) (hψ0r k)
  have Rf := fun k => ArtinGaloisProofs.KonigInverseSystem.relF (F := F) (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) (e k) (e (k + 1))
    (hRed k) _ (C.opT_isChain n (T D c n w (kk.val + 1)))
  have Rg := fun k => ArtinGaloisProofs.KonigInverseSystem.relG (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) (e k) (e (k + 1))
    (hRed k) (ψ k) (ψ (k + 1)) (hψs k)
  have hex := fun k (H : S (k + 1)) => hHtp B D c W0 C n j cc F _ _ (freeIdeal_le_indexedIdeal D c n j (k + 1))
    (aK_succ_le_aK D c n j k) (f (k + 1)) (g (k + 1)) (f k) (g k) (Rf k) (Rg k) H
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.KonigInverseSystem.konig_seq S (fun k H => Classical.choose (hex k H))
  have hH : ∀ k q q', ArtinGaloisProofs.KonigInverseSystem.IsMatrixReduction (aK_succ_le_aK D c n j k) ((σ k).hom q q').hom ((σ (k + 1)).hom q q').hom := by
    intro k q q'
    have hs := Classical.choose_spec (hex k (σ (k + 1)))
    rw [hσ k] at hs
    exact ArtinGaloisProofs.KonigInverseSystem.isMatrixReduction_of_pointwise (fun x' x hx l => hs q q' x' x hx l)
  exact ArtinGaloisProofs.KonigInverseSystem.htpy_lim (aK D c n j) (aFree D c n j) (freeIdeal_le_indexedIdeal D c n j) (aK_succ_le_aK D c n j)
    (fun a ha => hLR B D c n j a ha) (C.rk n) (C.d n) (C.dd n) F.rk F.d F.dd
    (fun k => Ideal.Quotient.mk (aK D c n j k)) (Ideal.Quotient.mk (aFree D c n j))
    (fun k x => (Ideal.Quotient.factor_mk (freeIdeal_le_indexedIdeal D c n j k) x).symm)
    (fun k => Ideal.Quotient.factor (freeIdeal_le_indexedIdeal D c n j k)) (Ideal.Quotient.factor le_rfl)
    (fun k x => (ArtinGaloisProofs.KonigInverseSystem.ff _ _ _ x).symm) f g _ _
    (fun k q => ArtinGaloisProofs.KonigInverseSystem.isMatrixReduction_of_pointwise (fun x' x hx l =>
      ArtinGaloisProofs.KonigInverseSystem.relF (F := F) le_rfl (freeIdeal_le_indexedIdeal D c n j k) (e k) e0 (hRed0 k) _
        (C.opT_isChain n (T D c n w (kk.val + 1))) q x' x hx l))
    (fun k q => ArtinGaloisProofs.KonigInverseSystem.isMatrixReduction_of_pointwise (fun x' x hx l =>
      ArtinGaloisProofs.KonigInverseSystem.relG le_rfl (freeIdeal_le_indexedIdeal D c n j k) (e k) e0 (hRed0 k) (ψ k) ψ0 (hψ0r k) q x' x hx l))
    σ hH
