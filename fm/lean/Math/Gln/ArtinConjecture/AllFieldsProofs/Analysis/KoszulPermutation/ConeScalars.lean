import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation.PermKosScale
open CategoryTheory Limits _root_.ArtinAllFields.EF.Sh
open CochainComplex

section
variable {R : Type} [CommRing R] {ι : Type} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [HasBinaryBiproducts 𝒞]

theorem map_smul_id {X Y : CochainComplex 𝒞 ℤ} (φ : X ⟶ Y) (r : R) (a : X ⟶ X) (b : Y ⟶ Y) (ha : a = r • 𝟙 X) (hb : b = r • 𝟙 Y)
    (h : φ ≫ b = a ≫ φ) : mappingCone.map φ φ a b h = r • 𝟙 (mappingCone φ) := by
  subst ha hb
  ext n
  simp [mappingCone.map, mappingCone.ext_from_iff _ (n + 1) n rfl]

theorem smul_map {X Y X' Y' : CochainComplex 𝒞 ℤ} (φ : X ⟶ Y) (φ' : X' ⟶ Y') (r : R) (a : X ⟶ X') (b : Y ⟶ Y')
    (h : φ ≫ b = a ≫ φ') : r • mappingCone.map φ φ' a b h = mappingCone.map φ φ' (r • a) (r • b) (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  ext n
  simp [mappingCone.map, mappingCone.ext_from_iff _ (n + 1) n rfl]

theorem cone_pair (k : ι) (w : ι → R) (P Q : Kos ι 𝒞) (F : P.C ⟶ Q.C) (G : Q.C ⟶ P.C) (a : R)
    (hFG : F ≫ G = a • 𝟙 _) (hGF : G ≫ F = a • 𝟙 _)
    (hF : ∀ i, P.U i ≫ F = F ≫ (w i • Q.U i)) (hG : ∀ i, (w i • Q.U i) ≫ G = G ≫ P.U i) :
    ∃ (F' : ((Kos.cone k).obj P).C ⟶ ((Kos.cone k).obj Q).C) (G' : ((Kos.cone k).obj Q).C ⟶ ((Kos.cone k).obj P).C),
      F' ≫ G' = (w k * a) • 𝟙 _ ∧ G' ≫ F' = (w k * a) • 𝟙 _ ∧
      (∀ i, ((Kos.cone k).obj P).U i ≫ F' = F' ≫ (w i • ((Kos.cone k).obj Q).U i)) ∧
      (∀ i, (w i • ((Kos.cone k).obj Q).U i) ≫ G' = G' ≫ ((Kos.cone k).obj P).U i) := by
  have eF : P.U k ≫ F = (w k • F) ≫ Q.U k := by rw [hF k, Linear.comp_smul, Linear.smul_comp]
  have eG : Q.U k ≫ (w k • G) = G ≫ P.U k := by rw [← hG k, Linear.comp_smul, Linear.smul_comp]
  refine ⟨mappingCone.map _ _ _ _ eF, mappingCone.map _ _ _ _ eG, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · refine (mappingCone.map_comp _ _ _ _ _ eF _ _ eG).symm.trans (map_smul_id _ _ _ _ ?_ ?_ _) <;>
      simp [hFG, smul_smul]
  · refine (mappingCone.map_comp _ _ _ _ _ eG _ _ eF).symm.trans (map_smul_id _ _ _ _ ?_ ?_ _) <;>
      simp [hGF, smul_smul]
  · show mappingCone.map _ _ _ _ (P.comm k i) ≫ _ = _ ≫ (w i • mappingCone.map _ _ _ _ (Q.comm k i))
    rw [smul_map, ← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    · rw [Linear.comp_smul, hF i, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_comm]
    · exact hF i
  · show (w i • mappingCone.map _ _ _ _ (Q.comm k i)) ≫ _ = _ ≫ mappingCone.map _ _ _ _ (P.comm k i)
    rw [smul_map, ← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    · exact hG i
    · rw [Linear.comp_smul, hG i, Linear.smul_comp]

theorem cones_pair (w : ι → R) (A B : Kos ι 𝒞) (f : A.C ⟶ B.C) (g : B.C ⟶ A.C) (a : R)
    (fg : f ≫ g = a • 𝟙 _) (gf : g ≫ f = a • 𝟙 _)
    (hf : ∀ i, A.U i ≫ f = f ≫ (w i • B.U i)) (hg : ∀ i, (w i • B.U i) ≫ g = g ≫ A.U i) :
    ∀ l : List ι, ∃ (F : ((Kos.cones l).obj A).C ⟶ ((Kos.cones l).obj B).C) (G : ((Kos.cones l).obj B).C ⟶ ((Kos.cones l).obj A).C),
      F ≫ G = (a * (l.map w).prod) • 𝟙 _ ∧ G ≫ F = (a * (l.map w).prod) • 𝟙 _ ∧
      (∀ i, ((Kos.cones l).obj A).U i ≫ F = F ≫ (w i • ((Kos.cones l).obj B).U i)) ∧
      (∀ i, (w i • ((Kos.cones l).obj B).U i) ≫ G = G ≫ ((Kos.cones l).obj A).U i) := by
  intro l
  induction l with
  | nil => exact ⟨f, g, by rw [List.map_nil, List.prod_nil, mul_one]; exact fg, by rw [List.map_nil, List.prod_nil, mul_one]; exact gf, hf, hg⟩
  | cons k l ih =>
    obtain ⟨F, G, hFG, hGF, hF, hG⟩ := ih
    rw [List.map_cons, List.prod_cons, mul_left_comm]
    exact cone_pair k w ((Kos.cones l).obj A) ((Kos.cones l).obj B) F G _ hFG hGF hF hG

end

theorem qIsog_of_strict {R G : Type} [CommRing R] [Group G] (u : R) {V V' : RepCochainComplex R G} (f : V ⟶ V') (g : V' ⟶ V)
    (fg : f ≫ g = u • 𝟙 V) (gf : g ≫ f = u • 𝟙 V') : IsIsogenyQuasiIsoUpToScalar u f := fun i x y _ hxy => by
  have e1 : (g.f (i + 1)).hom ((f.f (i + 1)).hom x) = u • x := congrArg (fun t : V ⟶ V => (t.f (i + 1)).hom x) fg
  have e2 : (f.f i).hom ((g.f i).hom y) = u • y := congrArg (fun t : V' ⟶ V' => (t.f i).hom y) gf
  have e3 : (g.f (i + 1)).hom ((V'.d i (i + 1)).hom y) = (V.d i (i + 1)).hom ((g.f i).hom y) :=
    congrArg (fun t : V'.X i ⟶ V.X (i + 1) => t.hom y) (g.comm i (i + 1)).symm
  exact ⟨(g.f i).hom y, 0, by rw [← e3, ← hxy, e1], by simp [e2]⟩

end ArtinAllFieldsProofs.KoszulPermutation.PermKosScale
