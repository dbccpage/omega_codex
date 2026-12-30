import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation.KosHtpy
open CategoryTheory Limits _root_.ArtinAllFields.EF.Sh
open CochainComplex CochainComplex.HomComplex

variable {R : Type} [CommRing R] {ι : Type} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [HasBinaryBiproducts 𝒞]

def Null (C : CochainComplex 𝒞 ℤ) (U : ι → (C ⟶ C)) (f : C ⟶ C) : Prop :=
  ∃ z : Cochain C C (-1), δ (-1) 0 z = Cochain.ofHom f ∧
    ∀ j, (Cochain.ofHom (U j)).comp z (zero_add _) = z.comp (Cochain.ofHom (U j)) (add_zero _)

omit [Linear R 𝒞] in
def M {C : CochainComplex 𝒞 ℤ} (U : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i) (k i : ι) : mappingCone (U k) ⟶ mappingCone (U k) :=
  mappingCone.map (U k) (U k) (U i) (U i) (hU k i)

theorem null_self {C : CochainComplex 𝒞 ℤ} (U : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i) (k : ι) :
    Null (mappingCone (U k)) (M U hU k) (M U hU k k) := by
  refine ⟨mappingCone.descCochain (U k) (0 : Cochain C (mappingCone (U k)) (-2)) (mappingCone.inl (U k)) (by norm_num), ?_, fun j => ?_⟩
  · rw [mappingCone.δ_descCochain _ _ _ _ 0 (by norm_num)]
    ext p
    rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
    simp [M, mappingCone.map, Cochain.comp_v]
  · ext p q hpq
    rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
    simp [M, mappingCone.map, mappingCone.descCochain, Cochain.comp_v]

theorem null_cone {C : CochainComplex 𝒞 ℤ} (U : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i) (k i : ι)
    (h : Null C U (U i)) : Null (mappingCone (U k)) (M U hU k) (M U hU k i) := by
  obtain ⟨z, hz, hc⟩ := h
  refine ⟨mappingCone.descCochain (U k) (-(z.comp (mappingCone.inl (U k)) (by norm_num : (-1:ℤ) + -1 = -2)))
    (z.comp (Cochain.ofHom (mappingCone.inr (U k))) (add_zero _)) (by norm_num), ?_, fun j => ?_⟩
  · have hk := hc k
    rw [mappingCone.δ_descCochain _ _ _ _ 0 (by norm_num), δ_neg, δ_comp_ofHom,
      δ_comp z (mappingCone.inl (U k)) _ 0 0 (-1) (by norm_num) (by norm_num) (by norm_num), hz, mappingCone.δ_inl,
      ← Cochain.comp_assoc_of_second_is_zero_cochain]
    have hk' := fun a b hab => Cochain.congr_v hk a b hab
    simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at hk'
    ext p
    rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
    simp [M, mappingCone.map, Cochain.comp_v _ _ (by norm_num : (1:ℤ) + -1 = 0) p (p+1) p rfl (by omega), reassoc_of% hk',
      Int.negOnePow_neg, Int.negOnePow_one]
  · ext p q hpq
    rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
    have hj := fun a b hab => Cochain.congr_v (hc j) a b hab
    simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at hj
    simp [M, mappingCone.map, mappingCone.descCochain, Cochain.comp_v _ _ (by norm_num : (1:ℤ) + -1 = 0) p (p+1) p rfl (by omega), Cochain.comp_v _ _ (by norm_num : (1:ℤ) + -2 = -1) p (p+1) q rfl (by omega), Cochain.comp_v _ _ (by norm_num : (-1:ℤ) + -1 = -2) (p+1) p q (by omega) hpq, reassoc_of% hj]

theorem null_cones (A : Kos ι 𝒞) : ∀ (l : List ι) (i : ι), i ∈ l → Null ((Kos.cones l).obj A).C ((Kos.cones l).obj A).U (((Kos.cones l).obj A).U i)
  | [], i, h => by simp at h
  | k :: l, i, h => by
    by_cases hk : i = k
    · subst hk; exact null_self _ ((Kos.cones l).obj A).comm _
    · exact null_cone _ ((Kos.cones l).obj A).comm k i (null_cones A l i ((List.mem_cons.1 h).resolve_left hk))

omit [HasBinaryBiproducts 𝒞] [Linear R 𝒞] in
theorem fsum {K L : CochainComplex 𝒞 ℤ} {α : Type} (t : Finset α) (g : α → (K ⟶ L)) (p : ℤ) : (∑ a ∈ t, g a).f p = ∑ a ∈ t, (g a).f p :=
  (HomologicalComplex.eval 𝒞 (ComplexShape.up ℤ) p).map_sum g t

theorem cone_sum {C : CochainComplex 𝒞 ℤ} [Fintype ι] (U : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i) (k : ι)
    (T : C ⟶ C) (hT : U k ≫ T = T ≫ U k) (l : R) (s : ι → (C ⟶ C)) (hs : ∀ i, U k ≫ s i = s i ≫ U k)
    (e : T = l • 𝟙 _ + ∑ i, s i ≫ U i) :
    mappingCone.map (U k) (U k) T T hT = l • 𝟙 _ + ∑ i, mappingCone.map (U k) (U k) (s i) (s i) (hs i) ≫ M U hU k i := by
  ext p
  rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
  subst e
  simp [M, mappingCone.map, Preadditive.comp_sum, Preadditive.sum_comp, fsum]

theorem cone_map [Fintype ι] (A : Kos ι 𝒞) (k : ι) (T : A ⟶ A) (l : R) (s : ι → (A ⟶ A)) (e : T.1 = l • 𝟙 _ + ∑ i, (s i).1 ≫ A.U i) :
    ((Kos.cone k).map T).1 = l • 𝟙 _ + ∑ i, ((Kos.cone k).map (s i)).1 ≫ ((Kos.cone k).obj A).U i :=
  cone_sum A.U A.comm k T.1 (T.2 k) l (fun i => (s i).1) (fun i => (s i).2 k) e

theorem cones_map [Fintype ι] (A : Kos ι 𝒞) (T : A ⟶ A) (r : R) (s : ι → (A ⟶ A)) (e : T.1 = r • 𝟙 _ + ∑ i, (s i).1 ≫ A.U i) :
    ∀ l, ((Kos.cones l).map T).1 = r • 𝟙 _ + ∑ i, ((Kos.cones l).map (s i)).1 ≫ ((Kos.cones l).obj A).U i
  | [] => e
  | k :: l => cone_map _ k _ r (fun i => (Kos.cones l).map (s i)) (cones_map A T r s e l)

omit [HasBinaryBiproducts 𝒞] in
theorem htpy_of_null [Fintype ι] (B : Kos ι 𝒞) (hB : ∀ i, Null B.C B.U (B.U i)) (f : B.C ⟶ B.C) (r : R) (s : ι → (B.C ⟶ B.C))
    (e : f = r • 𝟙 _ + ∑ i, s i ≫ B.U i) : Nonempty (Homotopy f (r • 𝟙 _)) := by
  choose z hz _ using hB
  refine ⟨(Cochain.equivHomotopy f (r • 𝟙 _)).symm ⟨∑ i, (Cochain.ofHom (s i)).comp (z i) (zero_add _), ?_⟩⟩
  have : δ (-1) 0 (∑ i, (Cochain.ofHom (s i)).comp (z i) (zero_add _)) = ∑ i, Cochain.ofHom (s i ≫ B.U i) := by
    refine (_root_.map_sum (δ_hom ℤ B.C B.C (-1) 0) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [δ_ofHom_comp, hz, Cochain.ofHom_comp]
  rw [this, e, Cochain.ofHom_add, add_comm]
  congr 1
  exact _root_.map_sum (AddMonoidHom.mk' (Cochain.ofHom (F := B.C) (G := B.C)) Cochain.ofHom_add) _ _

theorem kos_htpy [Fintype ι] (A : Kos ι 𝒞) (T : A ⟶ A) (r : R) (s : ι → (A ⟶ A)) (e : T.1 = r • 𝟙 _ + ∑ i, (s i).1 ≫ A.U i) :
    Nonempty (Homotopy (kos.map T) (r • 𝟙 _)) :=
  htpy_of_null ((Kos.cones Finset.univ.toList).obj A) (fun i => null_cones A _ i (by simp)) _ r
    (fun i => ((Kos.cones Finset.univ.toList).map (s i)).1) (cones_map A T r s e _)

end ArtinAllFieldsProofs.KoszulPermutation.KosHtpy
