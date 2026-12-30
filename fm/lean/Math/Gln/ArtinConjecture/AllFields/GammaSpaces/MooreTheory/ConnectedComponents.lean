import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.MappingSpace
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace Moore

def emGrp (A : Type) [AddCommGroup A] : FinPt ⥤ GrpCat.{0} where
  obj K := .of (Multiplicative (K →₀ A))
  map f := GrpCat.ofHom (push A f).toMultiplicative
  map_id K := GrpCat.ext fun x => ConcreteCategory.congr_hom (((em ℤ).obj (.of ℤ A)).map_id K) x
  map_comp f g := GrpCat.ext fun x => ConcreteCategory.congr_hom (((em ℤ).obj (.of ℤ A)).map_comp f g) x

def emG (A : Type) [AddCommGroup A] : SimplicialGammaGroup := (Functor.const _).obj (emGrp A)

def emMap {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (φ : A →+ A') : emG A ⟶ emG A' :=
  (Functor.const _).map
    { app _ := GrpCat.ofHom (Finsupp.mapRange.addMonoidHom φ).toMultiplicative
      naturality _ _ f := GrpCat.ext fun x => ConcreteCategory.congr_hom (((em ℤ).map (ModuleCat.ofHom φ.toIntLinearMap)).naturality f) x }

lemma ofGrp_emG {R : Type} [CommRing R] (V : ModuleCat.{0} R) : ofGrp.obj (emG V) = disc.obj ((em R).obj V) := rfl

lemma exists_em (P : FinPt ⥤ GrpCat.{0}) (h0 : ∀ x : P.obj .nil, x = 1)
    (h : ∀ (K L : FinPt) x, P.map (K.prl L) x = 1 → P.map (K.prr L) x = 1 → x = 1) :
    ∃ (A : Type) (_ : AddCommGroup A) (c : P ⟶ emGrp A), ∀ K, Function.Bijective (c.app K) := by
  classical
  have mm {K L M : FinPt} (f : K ⟶ L) (g : L ⟶ M) (e : K ⟶ M) (x) (he : ∀ k, (f.fn k).bind g.fn = e.fn k) :
      P.map g (P.map f x) = P.map e x := by rw [← FinPt.hom_ext (f := f ≫ g) he]; simp
  have null {K L : FinPt} (e : K ⟶ L) (x) (he : ∀ k, e.fn k = none) : P.map e x = 1 := by
    rw [← mm (K.null .nil) (FinPt.null _ _) e x fun k => (he k).symm, h0 (P.map _ x), map_one]
  let c (K : FinPt) : P.obj K →* (K → P.obj .one) := MonoidHom.pi fun k => (P.map (FinPt.ind {k})).hom
  have inj K : Function.Injective (c K) := (injective_iff_map_eq_one _).2 fun x hx => by
    have (s : Finset K) : P.map (FinPt.hom fun k => if k ∈ s then some k else none : K ⟶ K) x = 1 := by
      refine Finset.induction_on s (null _ _ (by simp)) fun a s ha ih => ?_
      let u : K ⟶ FinPt.wedge .one K := FinPt.hom fun k => if k = a then some (.inl ()) else if k ∈ s then some (.inr k) else none
      rw [← mm u (FinPt.hom fun k => some (k.elim (fun _ => a) id)), h _ _ (P.map u x), map_one]
      · exact (mm _ _ _ _ fun k => by by_cases h : k = a <;> by_cases h' : k ∈ s <;> simp [u, FinPt.ind, FinPt.prl, h, h']).trans (congrFun hx a)
      · exact (mm _ _ _ _ fun k => by by_cases h : k = a <;> by_cases h' : k ∈ s <;> simp [u, FinPt.prr, h, h', ha]).trans ih
      · intro k; by_cases h : k = a <;> by_cases h' : k ∈ s <;> simp [u, h, h']
    have _ := Fintype.ofFinite K
    have := this .univ
    simp only [Finset.mem_univ, if_true] at this
    exact (ConcreteCategory.congr_hom (P.map_id K) x).symm.trans this
  let pt {K : FinPt} (k : Option K) : FinPt.one ⟶ K := FinPt.hom fun _ => k
  have cpt {K : FinPt} (k : Option K) (a l) : c K (P.map (pt k) a) l = if k = some l then a else 1 := by
    split_ifs with e
    · exact (mm _ _ (𝟙 _) a (by simp [pt, e, FinPt.ind])).trans (by simp)
    · refine (mm _ _ (FinPt.null _ _) a ?_).trans (null _ _ fun _ => rfl)
      cases k
      · exact fun _ => rfl
      · simpa [pt, FinPt.ind, FinPt.null] using e
  let _ : CommGroup (P.obj .one) := { mul_comm a b := by
                                        have e (k : Bool) a : P.map (FinPt.hom fun _ => some () : _ ⟶ FinPt.one) (P.map (pt (K := .of Bool) (some k)) a) = a :=
                                          (mm _ _ (𝟙 _) a fun _ => rfl).trans (by simp)
                                        rw [← e true a, ← e false b, ← map_mul, ← map_mul]
                                        refine congrArg _ (inj _ (funext fun k => ?_))
                                        simp only [map_mul, Pi.mul_apply, cpt]
                                        cases k <;> simp }
  let A := Additive (P.obj .one)
  let d (K : FinPt) (x : P.obj K) : K →₀ A := Finsupp.equivFunOnFinite.symm fun k => .ofMul (c K x k)
  have dmul K x y : d K (x * y) = d K x + d K y := Finsupp.ext fun k => congrFun (map_mul (c K) x y) k
  have dinj K : Function.Injective (d K) := fun x y e => inj K (funext fun k => DFunLike.congr_fun e k)
  have dpt {K : FinPt} (k : Option K) (a : A) : d K (P.map (pt k) a.toMul) = k.elim 0 (.single · a) := Finsupp.ext fun l => by
    change Additive.ofMul (c K _ l) = _
    rw [cpt]
    cases k
    · simp
    · simp [Finsupp.single_apply, apply_ite Additive.ofMul]
  have key (K : FinPt) (v : K →₀ A) : ∃ x, d K x = v ∧ ∀ L (f : K ⟶ L), d L (P.map f x) = push A f v := by
    have d1 K : d K 1 = 0 := by simpa using dmul K 1 1
    refine Finsupp.induction_linear v ⟨1, d1 K, by simp [d1]⟩ ?_ fun k a => ⟨_, dpt (some k) a, fun L f => ?_⟩
    · rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
      exact ⟨x * y, dmul _ _ _, by simp [dmul, hx, hy]⟩
    · rw [mm _ f (pt (f.fn k)) _ fun _ => rfl, dpt, push_single]
  refine ⟨A, inferInstance, ⟨fun K => GrpCat.ofHom (MonoidHom.mk' (fun x => Multiplicative.ofAdd (d K x)) (dmul K)),
    fun K L f => GrpCat.ext fun x => ?_⟩, fun K => ⟨dinj K, fun v => (key K v).imp fun _ => And.left⟩⟩
  obtain ⟨y, hy, e⟩ := key K (d K x)
  obtain rfl := dinj K hy
  exact e L f

def comp1 (G : SimplicialGroup) : Subgroup (G.obj (op ⦋0⦌)) := (G.δ 1).hom.ker.map (G.δ 0).hom

lemma map_zero_zero {G : SimplicialGroup} {k} (u : ⦋0⦌ ⟶ k) (v : k ⟶ ⦋0⦌) (x) : G.map u.op (G.map v.op x) = x := by
  rw [map_map, Subsingleton.elim (u ≫ v) (𝟙 _)]; simp

lemma δ_σ {G : SimplicialGroup} (i : Fin 2) (x : G.obj (op ⦋0⦌)) : G.δ i (G.σ 0 x) = x := map_zero_zero _ _ x

instance (G : SimplicialGroup) : (comp1 G).Normal := Subgroup.Normal.map inferInstance _ fun x => ⟨_, δ_σ 0 x⟩

lemma mk_vertex (G : SimplicialGroup) {k : SimplexCategory} (u v : ⦋0⦌ ⟶ k) (x) : (G.map u.op x : _ ⧸ comp1 G) = G.map v.op x := by
  wlog h : v.toOrderHom 0 ≤ u.toOrderHom 0
  · exact (this G v u x (le_of_not_ge h)).symm
  have e (y : G.obj (op ⦋1⦌)) : (G.δ 0 y : _ ⧸ comp1 G) = G.δ 1 y :=
    QuotientGroup.eq_iff_div_mem.2 ⟨y / G.σ 0 (G.δ 1 y), by simp [δ_σ], by simp [δ_σ]⟩
  have := e (G.map (SimplexCategory.mkOfLe _ _ h).op x)
  simp only [SimplicialObject.δ, map_map] at this
  rwa [SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 0 ≫ _) u rfl, SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 1 ≫ _) v rfl] at this

def pi0 : SimplicialGroup ⥤ GrpCat.{0} where
  obj G := .of (_ ⧸ comp1 G)
  map f := GrpCat.ofHom (QuotientGroup.map _ _ (f.app _).hom (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f.app _ y, (app_map f _ y).symm.trans ((congrArg _ hy).trans (map_one _)), (app_map f _ y).symm⟩))
  map_id _ := GrpCat.ext (by rintro ⟨x⟩; rfl)
  map_comp _ _ := GrpCat.ext (by rintro ⟨x⟩; rfl)

variable {G : SimplicialGammaGroup}

def toPi0 (G : SimplicialGammaGroup) : G ⟶ (Functor.const _).obj (G.flip ⋙ pi0) where
  app m := G.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫
    { app K := GrpCat.ofHom (QuotientGroup.mk' (comp1 ((groupLevel K).obj G))), naturality _ _ _ := rfl }
  naturality _ _ θ := by
    rw [← G.map_comp_assoc]
    exact NatTrans.ext (funext fun K => GrpCat.ext (mk_vertex ((groupLevel K).obj G) (_ ≫ θ.unop) _))

theorem exists_pi0 (hG : Special (ofGrp.obj G)) : ∃ (A : Type) (_ : AddCommGroup A) (c : G ⟶ emG A),
    (∀ m K, Function.Surjective ((c.app m).app K)) ∧ ∀ K x, (c.app (op ⦋0⦌)).app K x = 1 → x ∈ comp1 ((groupLevel K).obj G) := by
  obtain ⟨h0, h⟩ := special_iff.1 hG
  obtain ⟨A, _, c, hc⟩ := exists_em (G.flip ⋙ pi0) (by rintro ⟨x⟩; obtain rfl := h0 _ x; rfl) (by
    intro K L x h1 h2
    let S := (groupLevel (K.wedge L)).obj G
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := comp1 S) x
    obtain ⟨a, ha, ha'⟩ := (QuotientGroup.eq_one_iff _).1 h1
    obtain ⟨b, hb, hb'⟩ := (QuotientGroup.eq_one_iff _).1 h2
    obtain ⟨y, hy⟩ := (h K L).1 (op ⦋1⦌) (a, b)
    have e (x z : S.obj (op ⦋0⦌)) (e : (segal G K L).app _ x = (segal G K L).app _ z) : (x : _ ⧸ comp1 S) = z := by
      obtain ⟨w, -, hw⟩ := (h K L).2 0 (x / z) (by rw [map_div, e, div_self']) trivial
      exact QuotientGroup.eq_iff_div_mem.2 ⟨w, hw.2 0, hw.1⟩
    refine (e (S.map (SimplexCategory.δ 0).op y) x ?_).symm.trans ((mk_vertex S _ (SimplexCategory.δ 1) y).trans (e _ 1 ?_))
    · rw [app_map, hy]; exact Prod.ext ha' hb'
    · rw [app_map, hy, map_one]; exact Prod.ext ha hb)
  refine ⟨A, _, toPi0 G ≫ (Functor.const _).map c, fun m K => (hc K).2.comp ?_, fun K x hx => ?_⟩
  · exact (QuotientGroup.mk_surjective (s := comp1 ((groupLevel K).obj G))).comp fun x =>
      ⟨_, map_zero_zero (G := (groupLevel K).obj G) _ (SimplexCategory.const m.unop _ 0) x⟩
  · have := (mk_vertex ((groupLevel K).obj G) (𝟙 _) _ x).trans ((injective_iff_map_eq_one _).1 (hc K).1 _ hx)
    rwa [op_id, CategoryTheory.Functor.map_id, QuotientGroup.eq_one_iff] at this

structure IsShortExactGammaGroups {A B C : SimplicialGammaGroup} (f : A ⟶ B) (g : B ⟶ C) : Prop where
  red : ∀ n (x : (B.obj n).obj .nil), x = 1
  inj : ∀ n K, Function.Injective ((f.app n).app K)
  surj : ∀ n K, Function.Surjective ((g.app n).app K)
  exact : ∀ n K x, (g.app n).app K x = 1 ↔ ∃ y, (f.app n).app K y = x

lemma exists_image {A B : SimplicialGammaGroup} (f : A ⟶ B) : ∃ (C : SimplicialGammaGroup) (g : A ⟶ C) (i : C ⟶ B), g ≫ i = f ∧
    (∀ n K, Function.Surjective ((g.app n).app K)) ∧ ∀ n K, Function.Injective ((i.app n).app K) := by
  let I : Arrow GrpCat.{0} ⥤ GrpCat.{0} :=
    { obj u := .of u.hom.hom.range
      map s := GrpCat.ofHom ((s.right.hom.comp (Subgroup.subtype _)).codRestrict _ (by
        rintro ⟨_, x, rfl⟩; exact ⟨_, ConcreteCategory.congr_hom (Arrow.w s) x⟩))
      map_id _ := rfl
      map_comp _ _ := rfl }
  let F : SimplexCategoryᵒᵖ × FinPt ⥤ Arrow GrpCat.{0} :=
    { obj x := Arrow.mk ((Functor.uncurry.map f).app x)
      map u := Arrow.homMk _ _ ((Functor.uncurry.map f).naturality u)
      map_id _ := Arrow.hom_ext _ _ ((Functor.uncurry.obj A).map_id _) ((Functor.uncurry.obj B).map_id _)
      map_comp _ _ := Arrow.hom_ext _ _ ((Functor.uncurry.obj A).map_comp _ _) ((Functor.uncurry.obj B).map_comp _ _) }
  let g : Functor.uncurry.obj A ⟶ F ⋙ I :=
    { app x := GrpCat.ofHom (F.obj x).hom.hom.rangeRestrict
      naturality _ _ u := GrpCat.ext fun x => Subtype.ext (ConcreteCategory.congr_hom ((Functor.uncurry.map f).naturality u) x) }
  let i : F ⋙ I ⟶ Functor.uncurry.obj B := { app x := GrpCat.ofHom (F.obj x).hom.hom.range.subtype, naturality _ _ _ := rfl }
  exact ⟨Functor.curry.obj (F ⋙ I), Functor.currying.unitIso.hom.app A ≫ Functor.curry.map g,
    Functor.curry.map i ≫ Functor.currying.unitIso.inv.app B, rfl, fun n K => (F.obj (n, K)).hom.hom.rangeRestrict_surjective,
    fun _ _ => Subtype.val_injective⟩

theorem exists_seq (hG : Special (ofGrp.obj G)) (n : ℕ) : ∃ (A : Type) (_ : AddCommGroup A) (C : SimplicialGammaGroup) (g : path G n ⟶ C)
    (i : C ⟶ (loop n).obj G) (c : (loop n).obj G ⟶ emG A), g ≫ i = pathOut G n ∧ IsShortExactGammaGroups (pathIn G n) g ∧ IsShortExactGammaGroups i c := by
  obtain ⟨A, _, c, hc, hk⟩ := exists_pi0 (special_mapGrp hG (SSet.boundary n))
  obtain ⟨C, g, i, e, hg, hi⟩ := exists_image (pathOut G n)
  refine ⟨A, _, C, g, i, c, e, ⟨reduced_iff.1 (special_mapGrp hG _).1, pathIn_injective G n, hg, fun m K x => ?_⟩,
    reduced_iff.1 (special_mapGrp hG _).1, hi, hc, ?_⟩
  · rw [← path_exact, ← e]; exact (map_eq_one_iff _ (hi m K)).symm
  rintro ⟨⟨m⟩⟩ K x
  rw [(hg _ K).exists]
  change _ ↔ ∃ y, ((g ≫ i).app _).app K y = x
  rw [e]
  constructor
  · refine fun hx => mem_range ((groupLevel K).map (pathOut G n)) (path_lift G n K) x fun v => ?_
    obtain ⟨y, h1, h2⟩ := hk K _ ((app_map ((groupLevel K).map c) v.op x).trans hx)
    obtain ⟨z, rfl⟩ := path_lift G n K 0 y (bounds_iff.1 ⟨rfl, Fin.forall_fin_one.2 h1⟩).2
    exact ⟨_, (app_map _ _ z).trans h2⟩
  · rintro ⟨y, rfl⟩
    let f := (groupLevel K).map (pathOut G n ≫ c)
    let v := (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
    obtain ⟨z, h1, h2⟩ := contr_path G n K 0 (((groupLevel K).obj (path G n)).map v y) trivial
    exact (app_map f v y).symm.trans <| (congrArg (f.app _) h1).symm.trans <| (app_map f _ z).trans <|
      (app_map f (SimplexCategory.δ 1).op z).symm.trans <| (congrArg (f.app _) (h2 0)).trans (map_one _)

end Moore
end ArtinAllFields.GammaSpaceModel
