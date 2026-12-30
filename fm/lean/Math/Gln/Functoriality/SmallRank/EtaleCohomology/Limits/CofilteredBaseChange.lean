import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.EtaleDescent
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
namespace EtaleCohomologyTheory
section basic
variable {I : Type} [SmallCategory I] (F : I ⥤ SmallScheme₂) (c : Cone F)
def baseChangeDiagram {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) : Over i ⥤ SmallScheme₂ :=
  Over.post F ⋙ Over.pullback v ⋙ Over.forget V

section
variable {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i)
def baseChangeDiagramFst (j : Over i) : (baseChangeDiagram F v).obj j ⟶ F.obj j.left := pullback.fst _ _
def baseChangeDiagramSnd (j : Over i) : (baseChangeDiagram F v).obj j ⟶ V := pullback.snd _ _
lemma baseChangeDiagram_condition (j : Over i) : baseChangeDiagramFst F v j ≫ F.map j.hom = baseChangeDiagramSnd F v j ≫ v := pullback.condition
lemma baseChangeDiagram_hom_ext {T : SmallScheme₂} {j : Over i} {f g : T ⟶ (baseChangeDiagram F v).obj j} (h1 : f ≫ baseChangeDiagramFst F v j = g ≫ baseChangeDiagramFst F v j)
    (h2 : f ≫ baseChangeDiagramSnd F v j = g ≫ baseChangeDiagramSnd F v j) : f = g := pullback.hom_ext h1 h2
def baseChangeDiagramLift {T : SmallScheme₂} (j : Over i) (f : T ⟶ F.obj j.left) (g : T ⟶ V) (h : f ≫ F.map j.hom = g ≫ v) :
    T ⟶ (baseChangeDiagram F v).obj j := pullback.lift f g h
@[simp] lemma baseChangeDiagramLift_fst {T : SmallScheme₂} (j : Over i) (f : T ⟶ F.obj j.left) (g : T ⟶ V) (h : f ≫ F.map j.hom = g ≫ v) :
    baseChangeDiagramLift F v j f g h ≫ baseChangeDiagramFst F v j = f := pullback.lift_fst _ _ _
@[simp] lemma baseChangeDiagramLift_snd {T : SmallScheme₂} (j : Over i) (f : T ⟶ F.obj j.left) (g : T ⟶ V) (h : f ≫ F.map j.hom = g ≫ v) :
    baseChangeDiagramLift F v j f g h ≫ baseChangeDiagramSnd F v j = g := pullback.lift_snd _ _ _
@[simp] lemma baseChangeDiagram_map_fst {j k : Over i} (a : j ⟶ k) : (baseChangeDiagram F v).map a ≫ baseChangeDiagramFst F v k = baseChangeDiagramFst F v j ≫ F.map a.left :=
  pullback.lift_fst _ _ _
@[simp] lemma baseChangeDiagram_map_snd {j k : Over i} (a : j ⟶ k) : (baseChangeDiagram F v).map a ≫ baseChangeDiagramSnd F v k = baseChangeDiagramSnd F v j :=
  pullback.lift_snd _ _ _
def baseChangeConeApp (j : Over i) : pullback (c.π.app i) v ⟶ (baseChangeDiagram F v).obj j :=
  pullback.map (c.π.app i) v (F.map j.hom) v (c.π.app j.left) (𝟙 _) (𝟙 _) (by simp) (by simp)
@[simp] lemma baseChangeConeApp_fst (j : Over i) : baseChangeConeApp F c v j ≫ baseChangeDiagramFst F v j = pullback.fst _ _ ≫ c.π.app j.left :=
  pullback.lift_fst _ _ _
@[simp] lemma baseChangeConeApp_snd (j : Over i) : baseChangeConeApp F c v j ≫ baseChangeDiagramSnd F v j = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
lemma baseChangeConeApp_naturality {j k : Over i} (a : j ⟶ k) : baseChangeConeApp F c v j ≫ (baseChangeDiagram F v).map a = baseChangeConeApp F c v k := by
  apply baseChangeDiagram_hom_ext
  · rw [Category.assoc, baseChangeDiagram_map_fst, ← Category.assoc, baseChangeConeApp_fst, Category.assoc, c.w, baseChangeConeApp_fst]
  · simp
end

def baseChangeCone {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) : Cone (baseChangeDiagram F v) where
  pt := pullback (c.π.app i) v
  π := { app j := pullback.map (c.π.app i) v (F.map j.hom) v (c.π.app j.left) (𝟙 _) (𝟙 _) (by simp) (by simp)
         naturality := by
           intro j k a
           exact (Category.id_comp _).trans (baseChangeConeApp_naturality F c v a).symm }

lemma baseChangeCone_app4d {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) (j : Over i) : (baseChangeCone F c v).π.app j = baseChangeConeApp F c v j := rfl

section lim
variable {F c}
variable {i : I} {V : SmallScheme₂} {v : V ⟶ F.obj i}
abbrev overTopObject (i : I) : Over i := Over.mk (𝟙 i)
def toTop4d (j : Over i) : j ⟶ overTopObject i := Over.homMk j.hom (by simp)
lemma snd_indep4d (s : Cone (baseChangeDiagram F v)) (j : Over i) :
    s.π.app j ≫ baseChangeDiagramSnd F v j = s.π.app (overTopObject i) ≫ baseChangeDiagramSnd F v (overTopObject i) := by
  rw [← s.w (toTop4d j), Category.assoc, baseChangeDiagram_map_snd]
def baseChangeFstCone (s : Cone (baseChangeDiagram F v)) : Cone (Over.forget i ⋙ F) where
  pt := s.pt
  π := { app j := s.π.app j ≫ baseChangeDiagramFst F v j
         naturality := by
           intro j k a
           dsimp
           rw [Category.id_comp, ← s.w a, Category.assoc, baseChangeDiagram_map_fst, Category.assoc] }
end lim
end basic

section cof
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SmallScheme₂) (c : Cone F)

variable {F c} in
def baseChangeLimitLift (hc : IsLimit c) {i : I} {V : SmallScheme₂} {v : V ⟶ F.obj i} (s : Cone (baseChangeDiagram F v)) : s.pt ⟶ c.pt :=
  ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc).lift (baseChangeFstCone s)
variable {F c} in
lemma baseChangeLimitLift_fac (hc : IsLimit c) {i : I} {V : SmallScheme₂} {v : V ⟶ F.obj i} (s : Cone (baseChangeDiagram F v)) (j : Over i) :
    baseChangeLimitLift hc s ≫ c.π.app j.left = s.π.app j ≫ baseChangeDiagramFst F v j :=
  ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc).fac (baseChangeFstCone s) j
variable {F c} in
lemma baseChangeLimitLift_uniq (hc : IsLimit c) {i : I} {V : SmallScheme₂} {v : V ⟶ F.obj i} (s : Cone (baseChangeDiagram F v)) (m : s.pt ⟶ c.pt)
    (hm : ∀ j : Over i, m ≫ c.π.app j.left = s.π.app j ≫ baseChangeDiagramFst F v j) : m = baseChangeLimitLift hc s :=
  ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc).uniq (baseChangeFstCone s) m hm
variable {F c} in
lemma baseChangeLimitLift_condition (hc : IsLimit c) {i : I} {V : SmallScheme₂} {v : V ⟶ F.obj i} (s : Cone (baseChangeDiagram F v)) :
    baseChangeLimitLift hc s ≫ c.π.app i = (s.π.app (overTopObject i) ≫ baseChangeDiagramSnd F v (overTopObject i)) ≫ v := by
  have h1 : baseChangeLimitLift hc s ≫ c.π.app i = _ := baseChangeLimitLift_fac hc s (overTopObject i)
  have h2 : baseChangeDiagramFst F v (overTopObject i) = baseChangeDiagramSnd F v (overTopObject i) ≫ v := by
    have := baseChangeDiagram_condition F v (overTopObject i); erw [F.map_id, Category.comp_id] at this; exact this
  rw [h1, h2, Category.assoc]

def baseChangeConeIsLimit (hc : IsLimit c) {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) : IsLimit (baseChangeCone F c v) :=
  { lift s := pullback.lift (baseChangeLimitLift hc s) (s.π.app (overTopObject i) ≫ baseChangeDiagramSnd F v _) (baseChangeLimitLift_condition hc s)
    fac s j := by
      show pullback.lift (baseChangeLimitLift hc s) (s.π.app (overTopObject i) ≫ baseChangeDiagramSnd F v _) (baseChangeLimitLift_condition hc s) ≫ baseChangeConeApp F c v j = s.π.app j
      apply baseChangeDiagram_hom_ext
      · rw [Category.assoc, baseChangeConeApp_fst, ← Category.assoc, pullback.lift_fst, baseChangeLimitLift_fac]
      · rw [Category.assoc, baseChangeConeApp_snd, pullback.lift_snd]; exact (snd_indep4d s j).symm
    uniq s m hm := by
      let m' : s.pt ⟶ pullback (c.π.app i) v := m
      have hm' : ∀ j, m' ≫ baseChangeConeApp F c v j = s.π.app j := hm
      show m' = pullback.lift (baseChangeLimitLift hc s) (s.π.app (overTopObject i) ≫ baseChangeDiagramSnd F v _) (baseChangeLimitLift_condition hc s)
      clear_value m'
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        apply baseChangeLimitLift_uniq hc s
        intro j
        have := congrArg (· ≫ baseChangeDiagramFst F v j) (hm' j)
        simp only [Category.assoc, baseChangeConeApp_fst] at this
        simpa only [Category.assoc] using this
      · rw [pullback.lift_snd]
        have := congrArg (· ≫ baseChangeDiagramSnd F v (overTopObject i)) (hm' (overTopObject i))
        simpa only [Category.assoc, baseChangeConeApp_snd] using this }

end cof
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory
section one
variable {I : Type} [SmallCategory I] (F : I ⥤ SmallScheme₂)

lemma sepOf4d {X Y : SmallScheme₂} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

lemma baseChangeDiagram_map_eq4d {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) {j k : Over i} (a : j ⟶ k) :
    (baseChangeDiagram F v).map a = pullback.map (F.map j.hom) v (F.map k.hom) v (F.map a.left) (𝟙 V) (𝟙 _)
      (by rw [Category.comp_id, ← F.map_comp, Over.w a]) (by simp) := by
  apply baseChangeDiagram_hom_ext
  · rw [baseChangeDiagram_map_fst]; exact (pullback.lift_fst _ _ _).symm
  · rw [baseChangeDiagram_map_snd]; exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

instance baseChangeDiagram_aff [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) {j k : Over i}
    (a : j ⟶ k) : IsAffineHom ((baseChangeDiagram F v).map a) := by
  rw [baseChangeDiagram_map_eq4d]
  exact MorphismProperty.pullbackMap (P := @IsAffineHom) inferInstance inferInstance
    (by rw [← F.map_comp, Over.w a]) (by simp)

instance qsBaseChangeDiagramObj [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] {i : I} {V : SmallScheme₂} [IsQuasiCompactSeparated V] (v : V ⟶ F.obj i)
    (j : Over i) : IsQuasiCompactSeparated ((baseChangeDiagram F v).obj j) := by
  have : IsAffineHom (baseChangeDiagramSnd F v j) := MorphismProperty.pullback_snd (F.map j.hom) v inferInstance
  have : IsSeparated (baseChangeDiagramSnd F v j) := IsSeparated.of_isAffineHom _
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (baseChangeDiagramSnd F v j), sepOf4d (baseChangeDiagramSnd F v j)⟩

end one

section two
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SmallScheme₂) (c : Cone F)
variable (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc
theorem isQuasiCompactSeparated_limit_pt : IsQuasiCompactSeparated c.pt := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app F c hc i
  have : IsSeparated (c.π.app i) := IsSeparated.of_isAffineHom _
  exact ⟨Scheme.compactSpace_of_isLimit F c hc, sepOf4d (c.π.app i)⟩

theorem desc_cover {i : I} {ι : Type} [Finite ι] {W : ι → SmallScheme₂} (w : ∀ r, W r ⟶ F.obj i) [∀ r, Etale (w r)]
    [∀ r, CompactSpace (W r)] (h : ∀ x : c.pt, ∃ r, c.π.app i x ∈ Set.range (w r)) :
    ∃ (j : I) (a : j ⟶ i), ∀ y : F.obj j, ∃ r, F.map a y ∈ Set.range (w r) := by
  let U : (F.obj i).Opens := ⟨⋃ r, Set.range (w r), isOpen_iUnion fun r => (w r).isOpenMap.isOpen_range⟩
  have hU : c.π.app i ⁻¹ᵁ U = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    obtain ⟨r, hr⟩ := h x
    exact Set.mem_iUnion.2 ⟨r, hr⟩
  obtain ⟨j, a, hj⟩ := exists_map_eq_top F c hc U hU
  refine ⟨j, a, fun y => ?_⟩
  have : y ∈ F.map a ⁻¹ᵁ U := by rw [hj]; trivial
  exact Set.mem_iUnion.1 this

omit hc in
def isLimit_forget {X : SmallScheme₂} (G : I ⥤ Over X) (d : Cone G) (hd : IsLimit d) :
    IsLimit ((Over.forget X).mapCone d) :=
  haveI := IsCofiltered.isConnected I
  isLimitOfPreserves (Over.forget X) hd

end two
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory

theorem IsProEt.bc {T S T' S' : SmallScheme₂} {s : T ⟶ S} (h : IsProEt s) {s' : T' ⟶ S'} {a : T' ⟶ T} {b : S' ⟶ S}
    (sq : IsPullback a s' s b) : IsProEt s' := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := h
  let P : Over S ⥤ Over S' := Over.pullback b
  have hP : IsLimit (P.mapCone (Cone.mk _ π)) := isLimitOfPreserves P hl
  let e : Over.mk s' ≅ P.obj (Over.mk s) :=
    Over.isoMk sq.isoPullback (by simp [P])
  refine ⟨I, inferInstance, inferInstance, F ⋙ P, (Functor.const I).map e.hom ≫ (P.mapCone (Cone.mk _ π)).π,
    ⟨hP.ofIsoLimit (Cone.ext e.symm (fun j => by simp))⟩, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hF i
  exact ⟨MorphismProperty.pullback_snd (F.obj i).hom b h1, MorphismProperty.pullback_snd (F.obj i).hom b h2⟩

theorem IsProEt.isAffineHom {T S : SmallScheme₂} {s : T ⟶ S} (h : IsProEt s) : IsAffineHom s := by
  constructor
  intro U hU
  have hU' : IsAffine U.toScheme := hU
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := h.bc (isPullback_morphismRestrict s U).flip
  have : ∀ i, IsAffine ((F ⋙ Over.forget _).obj i) := fun i => by
    have := (hF i).2
    exact @isAffine_of_isAffineHom _ _ (F.obj i).hom (hF i).2 hU'
  exact Scheme.isAffine_of_isLimit _ (isLimit_forget F _ hl)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SmallScheme₂) (c : Cone F)
  (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
omit [IsCofiltered I] [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] in
omit F c in
theorem exists_pullback_factorization {P Fl Fk Vs W' W0 : SmallScheme₂} (πl : P ⟶ Fl) (πk : P ⟶ Fk) (a : Fl ⟶ Fk) (hπ : πl ≫ a = πk)
    (v : Vs ⟶ Fk) (β : pullback πk v ⟶ pullback a v) (hβ1 : β ≫ pullback.fst a v = pullback.fst πk v ≫ πl)
    (hβ2 : β ≫ pullback.snd a v = pullback.snd πk v) (w' : W' ⟶ pullback a v) (w : W0 ⟶ pullback πk v)
    (b' : pullback β w' ⟶ W0) (hb'w : b' ≫ w = pullback.fst β w') :
    ∃ p : pullback (w' ≫ pullback.fst a v) πl ⟶ W0, Set.range b' ⊆ Set.range p ∧
      p ≫ w ≫ pullback.fst πk v = pullback.snd _ _ ∧
      p ≫ w ≫ pullback.snd πk v = pullback.fst _ _ ≫ w' ≫ pullback.snd a v := by
  let g := w' ≫ pullback.snd a v
  let z : pullback (w' ≫ pullback.fst a v) πl ⟶ pullback πk v :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ g) (by
      rw [← hπ, ← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, pullback.condition (f := a) (g := v)])
  have hM : z ≫ β = pullback.fst _ _ ≫ w' := pullback.hom_ext
    (by rw [Category.assoc, hβ1, pullback.lift_fst_assoc, Category.assoc]; exact pullback.condition.symm)
    (by rw [Category.assoc, hβ2, pullback.lift_snd, Category.assoc])
  let M : pullback (w' ≫ pullback.fst a v) πl ⟶ pullback β w' := pullback.lift z (pullback.fst _ _) hM
  let N : pullback β w' ⟶ pullback (w' ≫ pullback.fst a v) πl :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.fst _ _) (by
      rw [← Category.assoc, ← pullback.condition (f := β) (g := w'), Category.assoc, hβ1, Category.assoc])
  have NM : N ≫ M = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
        show pullback.snd β w' ≫ w' ≫ pullback.snd a v = _
        rw [← Category.assoc, ← pullback.condition, Category.assoc, hβ2]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
  refine ⟨M ≫ b', ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    refine ⟨N q, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, NM, Category.id_comp]
  · rw [Category.assoc, reassoc_of% hb'w, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, reassoc_of% hb'w, pullback.lift_fst_assoc, pullback.lift_snd]
omit [IsCofiltered I] [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] in
lemma baseChangeCone_fst {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) (j : Over i) :
    (baseChangeCone F c v).π.app j ≫ pullback.fst (F.map j.hom) v = pullback.fst (c.π.app i) v ≫ c.π.app j.left :=
  pullback.lift_fst _ _ _
omit [IsCofiltered I] [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] in
lemma baseChangeCone_snd {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) (j : Over i) :
    (baseChangeCone F c v).π.app j ≫ pullback.snd (F.map j.hom) v = pullback.snd (c.π.app i) v :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
include hc
theorem desc_rel {k : I} (V : (F.obj k).Etale) [IsQuasiCompactSeparated V.left] (W : c.pt.Etale) (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ c.π.app k) (x : W.left) : ∃ (l : I) (a : l ⟶ k) (V' : (F.obj l).Etale)
      (g : V'.left ⟶ V.left) (_ : g ≫ eh V = eh V' ≫ F.map a) (p : (bcE (c.π.app l)).obj V' ⟶ W),
      x ∈ Set.range p.left ∧ p.left ≫ b = etaleBaseChangeFst (c.π.app l) V' ≫ g := by
  let w : W.left ⟶ pullback (c.π.app k) (eh V) := pullback.lift (eh W) b h.symm
  have : Etale (w ≫ pullback.fst _ _) := by rw [pullback.lift_fst]; infer_instance
  have : Etale w := Etale.of_comp w (pullback.fst _ _)
  have : Etale (X := W.left) (Y := (baseChangeCone F c (eh V)).pt) w := this
  obtain ⟨j, W', w', hw', hW', b', hb'o, hb'w, hx⟩ :=
    desc_nbhd (baseChangeDiagram F (eh V)) (baseChangeCone F c (eh V)) (baseChangeConeIsLimit F c hc (eh V)) (W := W.left) w x
  let w'' : W' ⟶ pullback (F.map j.hom) (eh V) := w'
  have : Etale w'' := hw'
  let V' : (F.obj j.left).Etale := Scheme.Etale.mk (w'' ≫ pullback.fst (F.map j.hom) (eh V))
  let g : V'.left ⟶ V.left := w'' ≫ pullback.snd _ _
  have hg : g ≫ eh V = eh V' ≫ F.map j.hom := by
    show (w'' ≫ pullback.snd _ _) ≫ eh V = (w'' ≫ pullback.fst _ _) ≫ F.map j.hom
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hπ : c.π.app j.left ≫ F.map j.hom = c.π.app k := c.w j.hom
  have hW : w ≫ pullback.fst _ _ = eh W := pullback.lift_fst _ _ _
  have hb : w ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  obtain ⟨p0, hr, h1, h2⟩ := exists_pullback_factorization (c.π.app j.left) (c.π.app k) (F.map j.hom) hπ (eh V)
    ((baseChangeCone F c (eh V)).π.app j) (baseChangeCone_fst F c (eh V) j) (baseChangeCone_snd F c (eh V) j) w'' w b' hb'w
  have e1 : p0 ≫ eh W = pullback.snd _ _ := by rw [← hW]; exact h1
  have e2 : p0 ≫ b = pullback.fst _ _ ≫ g := by rw [← hb]; exact h2
  exact ⟨j.left, j.hom, V', g, hg, etaleHomMk p0 e1, hr hx, e2⟩
end EtaleCohomologyTheory
end
end
