import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixHomotopies
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (n : ℕ) {R : Type} [CommRing R]
  (hn : LevelWeightDiamondAlgebra D c n →+* R) (h0 : LevelWeightDiamondAlgebra D c 0 →+* R)

abbrev BaseChangedHeckeChainMap {m : ℕ} (h : LevelWeightDiamondAlgebra D c m →+* R) (t : AbstractLevelHeckeAlgebra D c m) : C.base m h ⟶ C.base m h :=
  toCCHom _ _ _ (fun i => (C.opT m t i).map h) (chain_map h (C.opT_isChain m t))

def Good (ι : C.base n hn ⟶ C.base 0 h0) (π : C.base 0 h0 ⟶ C.base n hn) (t : AbstractLevelHeckeAlgebra D c n) (t0 : AbstractLevelHeckeAlgebra D c 0) : Prop :=
  Hq (BaseChangedHeckeChainMap C hn t ≫ ι) (ι ≫ BaseChangedHeckeChainMap C h0 t0) ∧ Hq (π ≫ BaseChangedHeckeChainMap C hn t) (BaseChangedHeckeChainMap C h0 t0 ≫ π)

variable {C n hn h0}

theorem chain_mul' {rk : ℕ → ℕ} {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}
    {s t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hs : IsChain d s) (ht : IsChain d t) :
    IsChain d (fun i => s i * t i) := fun i => by
  simp only
  rw [← Matrix.mul_assoc, hs i, Matrix.mul_assoc, ht i, ← Matrix.mul_assoc]

theorem chain_add' {rk : ℕ → ℕ} {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}
    {s t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hs : IsChain d s) (ht : IsChain d t) :
    IsChain d (fun i => s i + t i) := fun i => by
  simp only
  rw [Matrix.mul_add, Matrix.add_mul, hs i, ht i]

theorem chain_smul' {rk : ℕ → ℕ} {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}
    (a : A) : IsChain d (fun i => a • (1 : Matrix (Fin (rk i)) (Fin (rk i)) A)) := fun i => by
  simp only
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem operatorChainMap_mul_homotopic {m : ℕ} (h : LevelWeightDiamondAlgebra D c m →+* R) (s t : AbstractLevelHeckeAlgebra D c m) : Hq (BaseChangedHeckeChainMap C h (s * t)) (BaseChangedHeckeChainMap C h t ≫ BaseChangedHeckeChainMap C h s) := by
  have e := elementHomotopy_of_chainHomotopic h (C.dd m) (C.opT_isChain m (s * t)) (chain_mul' (C.opT_isChain m s) (C.opT_isChain m t)) (C.opT_mul m s t)
  rw [toCCHom_mul h (C.dd m) (C.opT m s) (C.opT m t) (C.opT_isChain m s) (C.opT_isChain m t) (chain_mul' (C.opT_isChain m s) (C.opT_isChain m t))] at e
  exact e

theorem operatorChainMap_add_homotopic {m : ℕ} (h : LevelWeightDiamondAlgebra D c m →+* R) (s t : AbstractLevelHeckeAlgebra D c m) : Hq (BaseChangedHeckeChainMap C h (s + t)) (BaseChangedHeckeChainMap C h s + BaseChangedHeckeChainMap C h t) := by
  have e := elementHomotopy_of_chainHomotopic h (C.dd m) (C.opT_isChain m (s + t)) (chain_add' (C.opT_isChain m s) (C.opT_isChain m t)) (C.opT_add m s t)
  rw [toCCHom_add h (C.dd m) (C.opT m s) (C.opT m t) (C.opT_isChain m s) (C.opT_isChain m t) (chain_add' (C.opT_isChain m s) (C.opT_isChain m t))] at e
  exact e

theorem operatorChainMap_algebraMap_homotopic {m : ℕ} (h : LevelWeightDiamondAlgebra D c m →+* R) (s : LevelWeightDiamondAlgebra D c m) :
    Hq (BaseChangedHeckeChainMap C h (algebraMap (LevelWeightDiamondAlgebra D c m) (AbstractLevelHeckeAlgebra D c m) s)) (h s • 𝟙 _) := by
  have e := elementHomotopy_of_chainHomotopic h (C.dd m) (C.opT_isChain m _) (chain_smul' s) (C.opT_algebraMap m s)
  rw [toCCHom_smul h (C.dd m) s (chain_smul' s)] at e
  exact e

variable {ι : C.base n hn ⟶ C.base 0 h0} {π : C.base 0 h0 ⟶ C.base n hn}

theorem good_mul {s t : AbstractLevelHeckeAlgebra D c n} {s0 t0 : AbstractLevelHeckeAlgebra D c 0} (hs : Good C n hn h0 ι π s s0) (ht : Good C n hn h0 ι π t t0) :
    Good C n hn h0 ι π (s * t) (s0 * t0) := by
  refine ⟨?_, ?_⟩
  · have e1 : Hq (BaseChangedHeckeChainMap C hn (s * t) ≫ ι) (BaseChangedHeckeChainMap C hn t ≫ BaseChangedHeckeChainMap C hn s ≫ ι) := by simpa using (operatorChainMap_mul_homotopic hn s t).whiskerR ι
    have e2 : Hq (BaseChangedHeckeChainMap C hn t ≫ BaseChangedHeckeChainMap C hn s ≫ ι) (BaseChangedHeckeChainMap C hn t ≫ ι ≫ BaseChangedHeckeChainMap C h0 s0) := hs.1.whiskerL _
    have e3 : Hq (BaseChangedHeckeChainMap C hn t ≫ ι ≫ BaseChangedHeckeChainMap C h0 s0) (ι ≫ BaseChangedHeckeChainMap C h0 t0 ≫ BaseChangedHeckeChainMap C h0 s0) := by
      simpa using ht.1.whiskerR (BaseChangedHeckeChainMap C h0 s0)
    have e4 : Hq (ι ≫ BaseChangedHeckeChainMap C h0 t0 ≫ BaseChangedHeckeChainMap C h0 s0) (ι ≫ BaseChangedHeckeChainMap C h0 (s0 * t0)) := ((operatorChainMap_mul_homotopic h0 s0 t0).symm).whiskerL ι
    exact ((e1.trans e2).trans e3).trans e4
  · have e1 : Hq (π ≫ BaseChangedHeckeChainMap C hn (s * t)) (π ≫ BaseChangedHeckeChainMap C hn t ≫ BaseChangedHeckeChainMap C hn s) := (operatorChainMap_mul_homotopic hn s t).whiskerL π
    have e2 : Hq (π ≫ BaseChangedHeckeChainMap C hn t ≫ BaseChangedHeckeChainMap C hn s) (BaseChangedHeckeChainMap C h0 t0 ≫ π ≫ BaseChangedHeckeChainMap C hn s) := by
      simpa using ht.2.whiskerR (BaseChangedHeckeChainMap C hn s)
    have e3 : Hq (BaseChangedHeckeChainMap C h0 t0 ≫ π ≫ BaseChangedHeckeChainMap C hn s) (BaseChangedHeckeChainMap C h0 t0 ≫ BaseChangedHeckeChainMap C h0 s0 ≫ π) := hs.2.whiskerL _
    have e4 : Hq (BaseChangedHeckeChainMap C h0 t0 ≫ BaseChangedHeckeChainMap C h0 s0 ≫ π) (BaseChangedHeckeChainMap C h0 (s0 * t0) ≫ π) := by
      simpa using ((operatorChainMap_mul_homotopic h0 s0 t0).symm).whiskerR π
    exact ((e1.trans e2).trans e3).trans e4

theorem good_add {s t : AbstractLevelHeckeAlgebra D c n} {s0 t0 : AbstractLevelHeckeAlgebra D c 0} (hs : Good C n hn h0 ι π s s0) (ht : Good C n hn h0 ι π t t0) :
    Good C n hn h0 ι π (s + t) (s0 + t0) := by
  refine ⟨?_, ?_⟩
  · have e1 : Hq (BaseChangedHeckeChainMap C hn (s + t) ≫ ι) ((BaseChangedHeckeChainMap C hn s + BaseChangedHeckeChainMap C hn t) ≫ ι) := (operatorChainMap_add_homotopic hn s t).whiskerR ι
    have e2 : Hq ((BaseChangedHeckeChainMap C hn s + BaseChangedHeckeChainMap C hn t) ≫ ι) (ι ≫ (BaseChangedHeckeChainMap C h0 s0 + BaseChangedHeckeChainMap C h0 t0)) := by
      rw [Preadditive.add_comp, Preadditive.comp_add]; exact ScalarRestrictionHomotopy.add' hs.1 ht.1
    exact (e1.trans e2).trans ((operatorChainMap_add_homotopic h0 s0 t0).symm.whiskerL ι)
  · have e1 : Hq (π ≫ BaseChangedHeckeChainMap C hn (s + t)) (π ≫ (BaseChangedHeckeChainMap C hn s + BaseChangedHeckeChainMap C hn t)) := (operatorChainMap_add_homotopic hn s t).whiskerL π
    have e2 : Hq (π ≫ (BaseChangedHeckeChainMap C hn s + BaseChangedHeckeChainMap C hn t)) ((BaseChangedHeckeChainMap C h0 s0 + BaseChangedHeckeChainMap C h0 t0) ≫ π) := by
      rw [Preadditive.add_comp, Preadditive.comp_add]; exact ScalarRestrictionHomotopy.add' hs.2 ht.2
    exact (e1.trans e2).trans ((operatorChainMap_add_homotopic h0 s0 t0).symm.whiskerR π)

theorem good_alg (hsc : ∀ a, hn a = h0 (sn0 n a)) (a : LevelWeightDiamondAlgebra D c n) :
    Good C n hn h0 ι π (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) a) (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0) (sn0 n a)) := by
  refine ⟨?_, ?_⟩
  · have e1 := (operatorChainMap_algebraMap_homotopic hn a).whiskerR ι
    have e2 := (operatorChainMap_algebraMap_homotopic h0 (sn0 n a)).whiskerL ι
    rw [Linear.smul_comp, Category.id_comp] at e1
    rw [Linear.comp_smul, Category.comp_id, ← hsc] at e2
    exact e1.trans e2.symm
  · have e1 := (operatorChainMap_algebraMap_homotopic hn a).whiskerL π
    have e2 := (operatorChainMap_algebraMap_homotopic h0 (sn0 n a)).whiskerR π
    rw [Linear.comp_smul, Category.comp_id] at e1
    rw [Linear.smul_comp, Category.id_comp, ← hsc] at e2
    exact e1.trans e2.symm

end ArtinGaloisProofs.ResCorHomologicalComparison
