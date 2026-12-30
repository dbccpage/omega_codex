import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
lemma sec_etaleBaseChangeFst_eq_zero (f : X ⟶ Y) (G : Sh Λ Y) (V : Y.Etale) (t : G.obj.obj (op V))
    (hloc : ∀ u : ((bcE f).obj V).left, ∃ (V' : Y.Etale) (q : V' ⟶ V), etaleBaseChangeFst f V u ∈ Set.range q.left ∧
      G.obj.map q.op t = 0) :
    sec (𝟙 ((pb Λ f).obj G)) (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w t = 0 := by
  apply lb_zero_of_local
  intro u
  obtain ⟨V', q, ⟨y, hy⟩, hq⟩ := hloc u
  have hp : IsPullback (etaleBaseChangeFst f V') ((bcE f).map q).left q.left (etaleBaseChangeFst f V) := by
    refine IsPullback.of_bot ?_ (etaleBaseChange_map_fst f q).symm (etaleBaseChange_isPullback f V)
    rw [e_w, e_w]
    exact etaleBaseChange_isPullback f V'
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback hp y u hy
  refine ⟨(bcE f).obj V', (bcE f).map q, ⟨z, hz⟩, ?_⟩
  rw [← lb_sec_res (𝟙 _) ((bcE f).map q) q (etaleBaseChangeFst f V) _ (etaleBaseChangeFst f V') (etaleBaseChange_isPullback f V').w
    (etaleBaseChange_map_fst f q).symm t, hq, map_zero]

lemma lb_affine_zero {Z : SmallScheme₂} (G : Sh Λ Z) {V V' : Z.Etale} (q : V' ⟶ V) (t : G.obj.obj (op V))
    (ht : G.obj.map q.op t = 0) (v : V'.left) : ∃ (V'' : Z.Etale) (q' : V'' ⟶ V), IsAffine V''.left ∧
      q.left v ∈ Set.range q'.left ∧ G.obj.map q'.op t = 0 := by
  obtain ⟨O, hO, hvO, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  let V'' : Z.Etale := Scheme.Etale.mk (O.ι ≫ eh V')
  let r : V'' ⟶ V' := etaleHomMk O.ι rfl
  refine ⟨V'', r ≫ q, hO, ?_, ?_⟩
  · have : v ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hvO
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by rw [← ho]; rfl⟩
  · rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ht, map_zero]
end
lemma lb_iso_inj {A B : SmallScheme₂} (φ : A ⟶ B) [IsIso φ] : Function.Injective φ := by
  intro a b hab
  have := congrArg (inv φ) hab
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at this
  exact this
variable {Λ : Type} [CommRing Λ]
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SmallScheme₂) (c : Cone F)
  (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
omit [IsCofiltered I] [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)] in
lemma baseChangeDiagram_map_snd₂ {i : I} {V : SmallScheme₂} (v : V ⟶ F.obj i) {j j' : Over i} (a : j ⟶ j') :
    (baseChangeDiagram F v).map a ≫ pullback.snd (F.map j'.hom) v = pullback.snd (F.map j.hom) v := by
  exact pullback.lift_snd _ _ _
include hc
theorem lb_fin_cover {k : I} {Vs : SmallScheme₂} (v : Vs ⟶ F.obj k) [Etale v] [IsQuasiCompactSeparated Vs] {ι : Type} (Wt : ι → SmallScheme₂)
    (qt : ∀ r, Wt r ⟶ Vs) [∀ r, Etale (qt r)] [∀ r, IsAffine (Wt r)]
    (hcov : ∀ y : ↥(pullback v (c.π.app k)), ∃ r, pullback.fst v (c.π.app k) y ∈ Set.range (qt r)) :
    ∃ (l : I) (a : l ⟶ k), ∀ u : ↥(pullback v (F.map a)), ∃ r, pullback.fst v (F.map a) u ∈ Set.range (qt r) := by
  have hq := isQuasiCompactSeparated_limit_pt F c hc
  have : CompactSpace ↥(((Functor.const I).obj c.pt).obj k) := hq.qc
  have : CompactSpace ↥(pullback v (c.π.app k)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd v (c.π.app k))
  have hopen : ∀ r, IsOpen (pullback.fst v (c.π.app k) ⁻¹' Set.range (qt r)) := fun r =>
    ((qt r).isOpenMap.isOpen_range).preimage (pullback.fst v (c.π.app k)).continuous
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _ hopen (fun y _ => Set.mem_iUnion.2 (hcov y))
  let i0 : Over k := Over.mk (𝟙 k)
  let wr0 : (r : T) → Wt r.1 ⟶ pullback (F.map (𝟙 k)) v := fun r =>
    pullback.lift (qt r.1 ≫ v) (qt r.1) (by simp)
  have hwr0 : ∀ r, Etale (wr0 r) := fun r => by
    have : Etale (wr0 r ≫ pullback.fst (F.map (𝟙 k)) v) := by rw [pullback.lift_fst]; infer_instance
    have : Smooth (pullback.fst (F.map (𝟙 k)) v) := inferInstance
    exact Etale.of_comp (wr0 r) (pullback.fst (F.map (𝟙 k)) v)
  let wr : (r : T) → Wt r.1 ⟶ (baseChangeDiagram F v).obj i0 := wr0
  have hwr : ∀ r (z : Wt r.1), pullback.snd (F.map (𝟙 k)) v (wr r z) = qt r.1 z := fun r z =>
    congrArg (fun φ : Wt r.1 ⟶ Vs => φ z) (pullback.lift_snd (qt r.1 ≫ v) (qt r.1) _)
  have : ∀ r, Etale (wr r) := hwr0
  have : IsIso (pullback.snd (F.map (𝟙 k)) v) := inferInstance
  have hcov' : ∀ x : (baseChangeCone F c v).pt, ∃ r, (baseChangeCone F c v).π.app i0 x ∈ Set.range (wr r) := by
    intro x
    let y : ↥(pullback v (c.π.app k)) := (pullbackSymmetry (c.π.app k) v).hom x
    have hy : pullback.fst v (c.π.app k) y = pullback.snd (c.π.app k) v x :=
      congrArg (fun φ : pullback (c.π.app k) v ⟶ Vs => φ x) (pullbackSymmetry_hom_comp_fst _ _)
    obtain ⟨r, hrT, hyr⟩ : ∃ r ∈ T, y ∈ pullback.fst v (c.π.app k) ⁻¹' Set.range (qt r) := by
      simpa using hT (Set.mem_univ y)
    obtain ⟨z, hz⟩ := hyr
    refine ⟨⟨r, hrT⟩, z, lb_iso_inj (pullback.snd (F.map (𝟙 k)) v) ?_⟩
    have e : pullback.snd (F.map (𝟙 k)) v ((baseChangeCone F c v).π.app i0 x) = pullback.snd (c.π.app k) v x :=
      congrArg (fun φ : (baseChangeCone F c v).pt ⟶ Vs => φ x) (baseChangeCone_snd F c v i0)
    rw [hwr, e, hz, hy]
  obtain ⟨j, a', hj⟩ := desc_cover (baseChangeDiagram F v) (baseChangeCone F c v) (baseChangeConeIsLimit F c hc v) (i := i0) wr hcov'
  refine ⟨j.left, j.hom, fun u => ?_⟩
  let z : (baseChangeDiagram F v).obj j := (pullbackSymmetry v (F.map j.hom)).hom u
  obtain ⟨r, w, hw⟩ := hj z
  refine ⟨r.1, w, ?_⟩
  have e1 := congrArg (pullback.snd (F.map (𝟙 k)) v) hw
  have e2 : pullback.snd (F.map (𝟙 k)) v ((baseChangeDiagram F v).map a' z) = pullback.snd (F.map j.hom) v z :=
    congrArg (fun φ : (baseChangeDiagram F v).obj j ⟶ Vs => φ z) (baseChangeDiagram_map_snd₂ F v a')
  have e3 : pullback.snd (F.map j.hom) v z = pullback.fst v (F.map j.hom) u :=
    congrArg (fun φ : pullback v (F.map j.hom) ⟶ Vs => φ u) (pullbackSymmetry_hom_comp_snd _ _)
  rw [hwr] at e1
  rw [e1, e2, e3]
theorem lim_sec_inj {k : I} (G : Sh Λ (F.obj k)) (V : (F.obj k).Etale) [IsQuasiCompactSeparated V.left] (t : G.obj.obj (op V))
    (ht : sec (𝟙 ((pb Λ (c.π.app k)).obj G)) (etaleBaseChangeFst (c.π.app k) V) (etaleBaseChange_isPullback _ V).w t = 0) :
    ∃ (l : I) (a : l ⟶ k), sec (𝟙 ((pb Λ (F.map a)).obj G)) (etaleBaseChangeFst (F.map a) V) (etaleBaseChange_isPullback _ V).w t = 0 := by
  have hloc : ∀ y : ((bcE (c.π.app k)).obj V).left, ∃ (V'' : (F.obj k).Etale) (q : V'' ⟶ V),
      IsAffine V''.left ∧ etaleBaseChangeFst (c.π.app k) V y ∈ Set.range q.left ∧ G.obj.map q.op t = 0 := by
    intro y
    obtain ⟨V', q, ⟨v, hv⟩, hq⟩ := pullback_section_locally_injective (c.π.app k) G (etaleBaseChangeFst (c.π.app k) V) (etaleBaseChange_isPullback _ V).w t ht y
    obtain ⟨V'', q', hA, hr, hq'⟩ := lb_affine_zero G q t hq v
    exact ⟨V'', q', hA, hv ▸ hr, hq'⟩
  choose V'' q hA hr hq using hloc
  have : ∀ y, IsAffine (V'' y).left := hA
  obtain ⟨l, a, h⟩ := lb_fin_cover F c hc (eh V) (fun y => (V'' y).left) (fun y => (q y).left)
    (fun y => ⟨y, hr y⟩)
  refine ⟨l, a, sec_etaleBaseChangeFst_eq_zero _ G V t fun u => ?_⟩
  obtain ⟨r, hr'⟩ := h u
  exact ⟨V'' r, q r, hr', hq r⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {I : Type} [SmallCategory I] {F : I ⥤ SmallScheme₂} (c : Cone F)
theorem app_comp4l {A B C : ModuleCat.{0} Λ} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : f ≫ g = h) (s : A) :
    g (f s) = h s := by rw [← e]; rfl
theorem of_affine4l (X : SmallScheme₂) [IsAffine X] : IsQuasiCompactSeparated X := ⟨inferInstance, inferInstance⟩
def cπ (k : I) : c.pt ⟶ F.obj k := c.π.app k
theorem cπ_w {l k : I} (a : l ⟶ k) : cπ c l ≫ F.map a = cπ c k := c.w a
variable (J : Sh Λ c.pt)
abbrev jT (k : I) : Sh Λ (F.obj k) := (push Λ (cπ c k)).obj J
def jτ {l k : I} (a : l ⟶ k) : (pb Λ (F.map a)).obj (jT c J k) ⟶ jT c J l :=
  ((etalePullbackPushAdj Λ (F.map a)).homEquiv _ _).symm ((pushComp Λ (cπ c l) (F.map a) (cπ c k) (cπ_w c a)).inv.app J)
theorem sec_jτ {l k : I} (a : l ⟶ k) {W : (F.obj l).Etale} {V : (F.obj k).Etale} (b : W.left ⟶ V.left) (h)
    (m : (bcE (cπ c l)).obj W ⟶ (bcE (cπ c k)).obj V) (hm : m.left ≫ etaleBaseChangeFst _ V = etaleBaseChangeFst _ W ≫ b) :
    sec (jτ c J a) b h = J.obj.map m.op := by
  have : (bcE (cπ c l)).map (etaleBaseChangeLift (F.map a) b h) ≫ (etaleBaseChangeCompIso _ _ _ (cπ_w c a)).hom.app V = m := etaleBaseChangeLift_ext (by
    refine (Category.assoc _ _ _).trans ((congrArg _ (etaleBaseChangeCompIso_hom_fst _ _ _ (cπ_w c a) V)).trans ?_)
    rw [etaleBaseChange_map_fst_assoc, etaleBaseChangeLift_fst, hm])
  rw [← this, op_comp, J.obj.map_comp]
  exact congrArg (· ≫ (jT c J l).obj.map (etaleBaseChangeLift (F.map a) b h).op) (adjointOnSections_homEquiv_symm _ V)
def jC {l k : I} (a : l ⟶ k) : (pb Λ (cπ c k)).obj (jT c J k) ⟶ (pb Λ (cπ c l)).obj (jT c J l) :=
  (pbComp Λ (cπ c l) (F.map a) (cπ c k) (cπ_w c a)).inv.app _ ≫ (pb Λ (cπ c l)).map (jτ c J a) ≫ 𝟙 _
theorem sec_pullPushTransition {l k : I} (a : l ⟶ k) {W : c.pt.Etale} {V' : (F.obj l).Etale} {V : (F.obj k).Etale}
    (b₁ : W.left ⟶ V'.left) (h₁) (b₂ : V'.left ⟶ V.left) (h₂) (b) (h') (hb : b₁ ≫ b₂ = b) :
    sec (jC c J a) b h' = sec (jτ c J a) b₂ h₂ ≫ sec (𝟙 _) b₁ h₁ := (sec_comp _ _ _ b₁ h₁ b₂ h₂ b h' hb).symm
theorem exists_lift4l {l k : I} (a : l ⟶ k) {W : c.pt.Etale} {V : (F.obj k).Etale} (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ cπ c k) : ∃ b₁ : W.left ⟶ ((bcE (F.map a)).obj V).left,
      b₁ ≫ eh _ = eh W ≫ cπ c l ∧ b₁ ≫ etaleBaseChangeFst _ V = b :=
  ⟨(etaleBaseChange_isPullback (F.map a) V).lift b (eh W ≫ cπ c l) (by rw [h, Category.assoc, cπ_w]),
    IsPullback.lift_snd .., IsPullback.lift_fst ..⟩
def jm {l k : I} (a : l ⟶ k) {W : (F.obj l).Etale} {V : (F.obj k).Etale} (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ F.map a) : (bcE (cπ c l)).obj W ⟶ (bcE (cπ c k)).obj V :=
  etaleBaseChangeLift (cπ c k) (etaleBaseChangeFst _ W ≫ b) (by
    rw [Category.assoc, h, ← Category.assoc, (etaleBaseChange_isPullback _ W).w, Category.assoc, cπ_w])
@[reassoc] theorem jm_left_comp_etaleBaseChangeFst {l k : I} (a : l ⟶ k) {W : (F.obj l).Etale} {V : (F.obj k).Etale} (b : W.left ⟶ V.left) (h) :
    (jm c a b h).left ≫ etaleBaseChangeFst _ V = etaleBaseChangeFst _ W ≫ b := etaleBaseChangeLift_fst ..
theorem sec_id_post {X Y : SmallScheme₂} {f : X ⟶ Y} {G : Sh Λ Y} {H : Sh Λ X} (g : (pb Λ f).obj G ⟶ H) {W : X.Etale}
    {V : Y.Etale} (b : W.left ⟶ V.left) (h) : sec (𝟙 _) b h ≫ g.hom.app (op W) = sec g b h := by
  rw [← sec_post, Category.id_comp]
theorem jC_map_id (k : I) : jC c J (𝟙 k) = 𝟙 _ := sec_ext fun V => by
  rw [sec_pullPushTransition c J (𝟙 k) (etaleBaseChangeFst _ V) (etaleBaseChange_isPullback _ V).w (𝟙 _) (by simp) _ _ (Category.comp_id _),
    sec_jτ c J (𝟙 k) (𝟙 _) _ (𝟙 _) (by simp), op_id, J.obj.map_id]
  exact Category.id_comp _
theorem jC_map_comp {m l k : I} (b : m ⟶ l) (a : l ⟶ k) : jC c J (b ≫ a) = jC c J a ≫ jC c J b := sec_ext fun V => by
  obtain ⟨b₁, h₁, e₁⟩ := exists_lift4l c a (etaleBaseChangeFst _ V) (etaleBaseChange_isPullback _ V).w
  obtain ⟨b₂, h₂, e₂⟩ := exists_lift4l c b b₁ h₁
  have w₁ := (etaleBaseChange_isPullback (F.map a) V).w
  have w₂ := (etaleBaseChange_isPullback (F.map b) ((bcE (F.map a)).obj V)).w
  have w₃ : (etaleBaseChangeFst (F.map b) _ ≫ etaleBaseChangeFst (F.map a) V) ≫ eh V = eh _ ≫ F.map (b ≫ a) := by
    rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc, F.map_comp]
  rw [sec_post, sec_pullPushTransition c J a b₁ h₁ _ w₁ _ _ e₁, Category.assoc, sec_id_post, sec_pullPushTransition c J b b₂ h₂ _ w₂ _ _ e₂,
    sec_pullPushTransition c J (b ≫ a) b₂ h₂ _ w₃ _ _ (by rw [← Category.assoc, e₂, e₁]), ← Category.assoc,
    sec_jτ c J a _ _ _ (jm_left_comp_etaleBaseChangeFst c a _ w₁), sec_jτ c J b _ _ _ (jm_left_comp_etaleBaseChangeFst c b _ w₂),
    sec_jτ c J (b ≫ a) _ _ (jm c b _ w₂ ≫ jm c a _ w₁) (by
      rw [e_comp_left, Category.assoc, jm_left_comp_etaleBaseChangeFst, jm_left_comp_etaleBaseChangeFst_assoc]), op_comp, J.obj.map_comp]
  rfl
theorem jC_comp_cou {l k : I} (a : l ⟶ k) : jC c J a ≫ pullbackPushCounit (cπ c l) J = pullbackPushCounit (cπ c k) J := sec_ext fun V => by
  obtain ⟨b₁, h₁, e₁⟩ := exists_lift4l c a (etaleBaseChangeFst _ V) (etaleBaseChange_isPullback _ V).w
  have w₁ := (etaleBaseChange_isPullback (F.map a) V).w
  have : etaleBaseChangeLift (cπ c l) b₁ h₁ ≫ jm c a _ w₁ = etaleBaseChangeLift (cπ c k) (etaleBaseChangeFst _ V) (etaleBaseChange_isPullback _ V).w :=
    etaleBaseChangeLift_ext (by rw [e_comp_left, Category.assoc, jm_left_comp_etaleBaseChangeFst, etaleBaseChangeLift_fst_assoc, etaleBaseChangeLift_fst, e₁])
  rw [sec_post, sec_pullPushTransition c J a b₁ h₁ _ w₁ _ _ e₁, Category.assoc, sec_id_post, sec_counit, sec_counit,
    sec_jτ c J a _ _ _ (jm_left_comp_etaleBaseChangeFst c a _ w₁), ← this, op_comp, J.obj.map_comp]
  rfl
def pullPushFunctor : Iᵒᵖ ⥤ Sh Λ c.pt where
  obj k := (pb Λ (cπ c k.unop)).obj (jT c J k.unop)
  map a := jC c J a.unop
  map_id k := jC_map_id c J k.unop
  map_comp a b := jC_map_comp c J b.unop a.unop
def counitCocone : Cocone (pullPushFunctor c J) where
  pt := J
  ι := { app k := pullbackPushCounit (cπ c k.unop) J
         naturality _ _ a := (jC_comp_cou c J a.unop).trans (Category.comp_id _).symm }
variable [IsCofiltered I] (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc
theorem desc_rel' {k : I} (V : (F.obj k).Etale) [IsQuasiCompactSeparated V.left] (W : c.pt.Etale) (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ cπ c k) (x : W.left) : ∃ (l : I) (a : l ⟶ k) (V' : (F.obj l).Etale)
      (g : V'.left ⟶ V.left) (_ : g ≫ eh V = eh V' ≫ F.map a) (p : (bcE (cπ c l)).obj V' ⟶ W),
      x ∈ Set.range p.left ∧ p.left ≫ b = etaleBaseChangeFst (cπ c l) V' ≫ g := desc_rel F c hc V W b h x
theorem lim_sec_inj' {k : I} (G : Sh Λ (F.obj k)) (V : (F.obj k).Etale) [IsQuasiCompactSeparated V.left] (t : G.obj.obj (op V))
    (ht : sec (𝟙 ((pb Λ (cπ c k)).obj G)) (etaleBaseChangeFst (cπ c k) V) (etaleBaseChange_isPullback _ V).w t = 0) :
    ∃ (l : I) (a : l ⟶ k), sec (𝟙 ((pb Λ (F.map a)).obj G)) (etaleBaseChangeFst (F.map a) V) (etaleBaseChange_isPullback _ V).w t = 0 :=
  lim_sec_inj F c hc G V t ht
theorem isLocallySurjectiveCocone_counitCocone : IsLocallySurjectiveCocone (counitCocone c J) := by
  intro W s x
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have : IsQuasiCompactSeparated (top (F.obj k)).left := inferInstanceAs (IsQuasiCompactSeparated (F.obj k))
  obtain ⟨l, a, V', g, -, p, hx, -⟩ := desc_rel' c hc (top (F.obj k)) W (eh W ≫ cπ c k) (Category.comp_id _) x
  refine ⟨_, p, op l, sec (𝟙 ((pb Λ (cπ c l)).obj (jT c J l))) (etaleBaseChangeFst (cπ c l) V') (etaleBaseChange_isPullback _ V').w
    (J.obj.map p.op s), hx, ?_⟩
  refine (app_comp4l (sec_id_post (pullbackPushCounit (cπ c l) J) _ _) _).trans ?_
  rw [sec_counit, etaleBaseChangeLift_self₂, op_id, J.obj.map_id]
  rfl
theorem isLocallyInjectiveCocone_counitCocone : IsLocallyInjectiveCocone (counitCocone c J) := by
  intro W k s hs x
  obtain ⟨W', p, V, _, b, h, t, ⟨x, rfl⟩, ht⟩ := pullback_section_locally_surjective (cπ c k.unop) (jT c J k.unop) W s x
  have := of_affine4l V.left
  obtain ⟨l, a, V', g, hg, p', ⟨x, rfl⟩, hp⟩ := desc_rel' c hc V W' b h x
  have h0 : J.obj.map (etaleBaseChangeLift _ b h).op t = 0 := by
    have h1 := app_comp4l ((sec_id_post (pullbackPushCounit (cπ c k.unop) J) b h).trans (sec_counit b h)) t
    rw [ht] at h1
    refine h1.symm.trans ((app_comp4l ((pullbackPushCounit (cπ c k.unop) J).hom.naturality p.op) s).trans ?_)
    exact (congrArg (J.obj.map p.op) hs).trans (map_zero _)
  refine ⟨_, p' ≫ p, op l, a.op, ⟨x, rfl⟩, ?_⟩
  have h' : (p'.left ≫ b) ≫ eh V = eh ((bcE (cπ c l)).obj V') ≫ cπ c k.unop := by
    rw [Category.assoc, h, ← Category.assoc]; exact congrArg (· ≫ _) (e_w p')
  have e1 : ((pb Λ (cπ c k.unop)).obj (jT c J k.unop)).obj.map (p' ≫ p).op s = sec (𝟙 _) (p'.left ≫ b) h' t := by
    rw [← app_comp4l (sec_W (𝟙 _) b h p' _ h' rfl) t, ht]
    exact (app_comp4l (Functor.map_comp _ p.op p'.op).symm s).symm
  refine (congrArg _ e1).trans ((app_comp4l (sec_id_post (jC c J a) _ h') t).trans ?_)
  refine (app_comp4l (sec_pullPushTransition c J a (etaleBaseChangeFst _ V') (etaleBaseChange_isPullback _ V').w g hg _ h' hp.symm).symm t).symm.trans ?_
  have e2 : sec (jτ c J a) g hg t = 0 := by
    rw [sec_jτ c J a g hg (p' ≫ etaleBaseChangeLift _ b h) (by
      refine (Category.assoc _ _ _).trans ?_
      rw [etaleBaseChangeLift_fst]; exact hp)]
    refine (app_comp4l (J.obj.map_comp (etaleBaseChangeLift _ b h).op p'.op).symm t).symm.trans ?_
    rw [h0, map_zero]; rfl
  rw [e2, map_zero]; rfl
theorem jColim : Nonempty (IsColimit (counitCocone c J)) := isColimit_of_loc _ (isLocallySurjectiveCocone_counitCocone c J hc) (isLocallyInjectiveCocone_counitCocone c J hc)
end EtaleCohomologyTheory
end
end
