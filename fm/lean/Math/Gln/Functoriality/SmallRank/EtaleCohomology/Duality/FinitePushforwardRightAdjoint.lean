import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredLimits
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FinitePushforwardColimits
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem gm {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {a b c : C} {d : D} (x : a ⟶ b) (y : b ⟶ c) (z : a ⟶ c)
    (w : G.obj c ⟶ d) (h : x ≫ y = z) : G.map x ≫ G.map y ≫ w = G.map z ≫ w := by
  rw [← h, G.map_comp, Category.assoc]

open CoproductsFromFiniteFiltered in
def copColim {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) [HasFiniteCoproducts C] [PreservesFiniteColimits G]
    {α : Type} [HasColimitsOfShape (Finset (Discrete α)) C] [PreservesColimitsOfShape (Finset (Discrete α)) G]
    (f : α → C) [HasCoproduct f] : IsColimit (G.mapCocone (colimit.cocone (Discrete.functor f))) := by
  have E := isColimitOfPreserves G (isColimitFiniteSubproductsCocone f)
  let g (I : Finset (Discrete α)) : I → C := fun x => (Discrete.functor f).obj x.1
  have P : ∀ I : Finset (Discrete α), IsColimit (G.mapCocone (colimit.cocone (Discrete.functor (g I)))) :=
    fun I => isColimitOfPreserves G (colimit.isColimit _)
  let s' (s : Cocone (Discrete.functor f ⋙ G)) (I : Finset (Discrete α)) : Cocone (Discrete.functor (g I) ⋙ G) :=
    Cocone.mk s.pt (Discrete.natTrans fun x => s.ι.app x.as.1)
  let t (s : Cocone (Discrete.functor f ⋙ G)) : Cocone (liftToFinsetObj (Discrete.functor f) ⋙ G) :=
    { pt := s.pt
      ι :=
        { app := fun I => (P I).desc (s' s I)
          naturality := by
            intro I I' h
            refine (P I).hom_ext fun ⟨x⟩ => ?_
            have h1 := (P I').fac (s' s I') ⟨⟨x.1, h.down.down x.2⟩⟩
            have h2 := (P I).fac (s' s I) ⟨x⟩
            have e : Sigma.ι (g I) x ≫ (liftToFinsetObj (Discrete.functor f)).map h =
                Sigma.ι (g I') ⟨x.1, h.down.down x.2⟩ :=
              Sigma.ι_desc (f := g I) (fun y => Sigma.ι (g I') ⟨y.1, h.down.down y.2⟩) x
            change G.map (Sigma.ι (g I) x) ≫ G.map ((liftToFinsetObj _).map h) ≫ (P I').desc (s' s I') =
              G.map (Sigma.ι (g I) x) ≫ (P I).desc (s' s I) ≫ 𝟙 _
            rw [Category.comp_id]
            exact (gm G _ _ _ _ e).trans (h1.trans h2.symm) } }
  have e : ∀ (I : Finset (Discrete α)) (x : I),
      Sigma.ι (g I) x ≫ (finiteSubcoproductsCocone f).ι.app I = Sigma.ι f x.1.as := by
    intro I x
    exact Sigma.ι_desc (f := g I) (fun y => Sigma.ι f y.1.as) x
  have key : ∀ (s : Cocone (Discrete.functor f ⋙ G)) (I : Finset (Discrete α)) (x : I),
      G.map (Sigma.ι f x.1.as) ≫ E.desc (t s) = s.ι.app x.1 := by
    intro s I x
    have h1 := E.fac (t s) I
    have h2 := (P I).fac (s' s I) ⟨x⟩
    calc _ = G.map (Sigma.ι (g I) x) ≫ G.map ((finiteSubcoproductsCocone f).ι.app I) ≫ E.desc (t s) :=
            (gm G _ _ _ _ (e I x)).symm
      _ = G.map (Sigma.ι (g I) x) ≫ (P I).desc (s' s I) := congrArg (G.map (Sigma.ι (g I) x) ≫ ·) h1
      _ = _ := h2
  refine { desc := fun s => E.desc (t s), fac := ?_, uniq := ?_ }
  · rintro s ⟨j⟩
    classical
    exact key s {⟨j⟩} ⟨⟨j⟩, by simp⟩
  · intro s m hm
    refine E.hom_ext fun I => (P I).hom_ext fun ⟨x⟩ => ?_
    change G.map (Sigma.ι (g I) x) ≫ G.map ((finiteSubcoproductsCocone f).ι.app I) ≫ m =
      G.map (Sigma.ι (g I) x) ≫ G.map ((finiteSubcoproductsCocone f).ι.app I) ≫ E.desc (t s)
    exact (gm G _ _ _ _ (e I x)).trans ((hm x.1).trans ((key s I x).symm.trans (gm G _ _ _ _ (e I x)).symm))

theorem sec_nat {F G : Sh Λ X} (a : F ⟶ G) {U V : X.Etale} (p : U ⟶ V) (s : F.obj.obj (op V)) :
    a.hom.app (op U) (F.obj.map p.op s) = G.obj.map p.op (a.hom.app (op V) s) :=
  ConcreteCategory.congr_hom (a.hom.naturality p.op) s

theorem push_fil (ν : X ⟶ Y) [IsFinite ν] {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sh Λ X} (c : Cocone F)
    (hc : IsColimit c) : Nonempty (IsColimit ((push Λ ν).mapCocone c)) := by
  have aff : ∀ (W : Y.Etale) (x : W.left), ∃ (W' : Y.Etale) (p : W' ⟶ W), x ∈ Set.range p.left ∧
      IsQuasiCompactSeparated ((bcE ν).obj W').left := by
    intro W x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := W.left) (U := ⊤) (x := x) trivial
    have hA : IsAffine (Scheme.Etale.mk (U.ι ≫ eh W)).left := (hU : IsAffine U)
    have : IsQuasiCompactSeparated (Scheme.Etale.mk (U.ι ≫ eh W)).left := of_affine4l _
    have : IsAffineHom (etaleBaseChangeFst ν (Scheme.Etale.mk (U.ι ≫ eh W))) :=
      inferInstanceAs (IsAffineHom (pullback.fst (eh _) ν))
    refine ⟨Scheme.Etale.mk (U.ι ≫ eh W), etaleHomMk U.ι rfl, ?_, isQuasiCompactSeparated_of_isAffineHom (etaleBaseChangeFst ν _)⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine isColimit_of_loc _ ?_ ?_
  · intro W s x
    obtain ⟨W', p, hx, hq⟩ := aff W x
    obtain ⟨j, t, ht⟩ := col_sec_surj c hc ((bcE ν).obj W') (c.pt.obj.map ((bcE ν).map p).op s)
    exact ⟨W', p, j, t, hx, ht⟩
  · intro W j s hs x
    obtain ⟨W', p, hx, hq⟩ := aff W x
    obtain ⟨k, a, h⟩ := col_sec_inj c hc ((bcE ν).obj W') j ((F.obj j).obj.map ((bcE ν).map p).op s) 
      ((sec_nat (c.ι.app j) ((bcE ν).map p) s).trans ((congrArg _ hs).trans (map_zero _)))
    exact ⟨W', p, k, a, hx, h⟩

theorem special_adjoint_functor_isLeftAdjoint {C D : Type*} [Category* C] [Category* D] [Abelian C] [IsGrothendieckAbelian.{0} C]
    [LocallySmall.{0} D] (G : C ⥤ D) [PreservesColimitsOfSize.{0,0} G] : G.IsLeftAdjoint := by
  let eC := ShrinkHoms.equivalence.{0} C
  let eD := ShrinkHoms.equivalence.{0} D
  let G' : ShrinkHoms C ⥤ ShrinkHoms D := eC.inverse ⋙ G ⋙ eD.functor
  have : PreservesColimits G' := inferInstance
  have : G'.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating.{0} (isSeparator_separator _) _
  have h2 : (G ⋙ eD.functor).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (F := eC.functor ⋙ G')
      (Functor.isoWhiskerRight eC.unitIso.symm (G ⋙ eD.functor))
  exact Functor.isLeftAdjoint_of_iso (F := (G ⋙ eD.functor) ⋙ eD.inverse)
    (Functor.isoWhiskerLeft G eD.unitIso.symm ≪≫ Functor.rightUnitor G)

theorem pres_cop {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) [HasFiniteCoproducts C] [PreservesFiniteColimits G]
    (α : Type) [HasColimitsOfShape (Finset (Discrete α)) C] [PreservesColimitsOfShape (Finset (Discrete α)) G]
    [HasColimitsOfShape (Discrete α) C] : PreservesColimitsOfShape (Discrete α) G := by
  refine ⟨fun {K} => ?_⟩
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) G :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _) (copColim G _)
  exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm

theorem finite_push_preservesFilteredColimits (ν : X ⟶ Y) [IsFinite ν] (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (push Λ ν) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (push_fil ν _ (colimit.isColimit F)).some⟩

theorem push_isLeft (ν : X ⟶ Y) [IsFinite ν] : (push Λ ν).IsLeftAdjoint := by
  classical
  have h0 : HasColimitsOfSize.{0,0} (Sh Λ X) := inferInstance
  have h1 : PreservesFiniteColimits (push Λ ν) := push_exact ν
  have h4 : HasFiniteCoproducts (Sh Λ X) := ⟨fun _ => HasColimitsOfSize.has_colimits_of_shape _⟩
  have hd : ∀ α : Type, PreservesColimitsOfShape (Discrete α) (push Λ ν) := fun α => by
    have h2 : IsFiltered (Finset (Discrete α)) := inferInstance
    have h3 := finite_push_preservesFilteredColimits (Λ := Λ) ν (Finset (Discrete α))
    have h5 : HasColimitsOfShape (Finset (Discrete α)) (Sh Λ X) := HasColimitsOfSize.has_colimits_of_shape _
    have h6 : HasColimitsOfShape (Discrete α) (Sh Λ X) := HasColimitsOfSize.has_colimits_of_shape _
    exact pres_cop (push Λ ν) α
  have h7 : HasCoequalizers (Sh Λ X) := HasColimitsOfSize.has_colimits_of_shape _
  have h8 : HasCoproducts.{0} (Sh Λ X) := fun _ => HasColimitsOfSize.has_colimits_of_shape _
  have h9 : PreservesColimitsOfShape WalkingParallelPair (push Λ ν) :=
    PreservesFiniteColimits.preservesFiniteColimits _
  have : PreservesColimitsOfSize.{0,0} (push Λ ν) :=
    preservesColimits_of_preservesCoequalizers_and_coproducts _
  exact special_adjoint_functor_isLeftAdjoint _
end FinitePushforwardColimits
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FinitePushforwardColimits
section dadj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem counit_eq : (dAdj adj).counit = dC adj.counit ≫ (dId A).hom := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have h1 := dC_app_Q_obj (F := G) (G := F) (H := 𝟭 A) adj.counit K
  have h2 := congr_app (whiskerLeft_derivedId (A := A)) K
  have e : (mid A).app K = 𝟙 K := by ext; simp [mid]; skip
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, e, Category.comp_id] at h2
  rw [dAdj_counit_app, NatTrans.comp_app, h1, h2]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

theorem counit_cs : NatTrans.CommShift (dAdj adj).counit ℤ := by
  rw [counit_eq]; unfold dC; infer_instance

theorem counit_shift {B' ω' : DerivedCategory A} (n : ℤ) (v : ShiftedHom B' ω' n) :
    ((v.map G.mapDerivedCategory).map F.mapDerivedCategory).comp
        (ShiftedHom.mk₀ 0 rfl ((dAdj adj).counit.app ω')) (zero_add n) =
      (ShiftedHom.mk₀ 0 rfl ((dAdj adj).counit.app B')).comp v (add_zero n) := by
  have := counit_cs adj
  have c := NatTrans.shift_app_comm (dAdj adj).counit n ω'
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app] at c
  replace c := c.trans (Category.comp_id _)
  rw [Category.assoc] at c
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  have nat := (dAdj adj).counit.naturality v
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.comp_map, Functor.id_map] at nat ⊢
  rw [c, nat]
end dadj
section up
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

def cu (ν : X ⟶ Y) [IsFinite ν] (K : D Λ X) : DerivedArrowOver ν 0 K ((push Λ ν).mapDerivedCategory.obj K) :=
  DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl ((dAdj (etalePullbackPushAdj Λ ν)).counit.app K))

theorem cu_comp_ofD_map_push (ν : X ⟶ Y) [IsFinite ν] {B' ω' : D Λ X} {n : ℤ} (v : ShiftedHom B' ω' n) :
    (cu ν ω').comp (DerivedArrowOver.ofD (v.map (push Λ ν).mapDerivedCategory)) ν n =
      (DerivedArrowOver.ofD v).comp (cu ν B') ν n := by
  have h := counit_shift (etalePullbackPushAdj Λ ν) n v
  have h1 := DerivedArrowOver.comp_ofD_hom (cu ν ω') (v.map (push Λ ν).mapDerivedCategory) (zero_add n)
  have h2 := DerivedArrowOver.ofD_comp_hom v (cu ν B') (add_zero n)
  exact h1.trans (h.trans h2.symm)

end up
end FinitePushforwardColimits

theorem stUp (Λ : Type) [CommRing Λ] : StUp Λ := by
  intro X Y ν _ ω ⟨a, ha⟩
  have : (push Λ ν).IsLeftAdjoint := FinitePushforwardColimits.push_isLeft ν
  let adj : push Λ ν ⊣ (push Λ ν).rightAdjoint := Adjunction.ofIsLeftAdjoint _
  have : (push Λ ν).rightAdjoint.Additive := adj.right_adjoint_additive
  obtain ⟨ω', ε, hge, hU⟩ := abs_exists_push adj ω a
  have hc : ∀ K : D Λ X, (FinitePushforwardColimits.cu ν K).IsPush := fun K => DerivedArrowOver.dCounit_isPush K
  refine ⟨ω', (push Λ ν).mapDerivedCategory.obj ω', FinitePushforwardColimits.cu ν ω', DerivedArrowOver.ofD₀ ε, ⟨hc ω', ?_⟩, ⟨a, hge⟩⟩
  intro B' B b hb n y
  obtain ⟨r, hr⟩ := (hc B' 0 0 rfl B).2 b
  replace hr : (FinitePushforwardColimits.cu ν B').comp r ν 0 = b := hr
  have hrc : r.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id ν) (by omega) (hr ▸ hb) (hc B'))
  have hr1 := hrc.bij (𝟙 Y) (𝟙 Y) (by simp) n n (add_zero n) ω
  have hB : Function.Bijective fun v : ShiftedHom B' ω' n =>
      (v.map (push Λ ν).mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ε) (zero_add n) := by
    have := univ_shift _ hU n B'
    convert this using 1
    funext v
    rw [ShiftedHom.comp_mk₀, ShiftedHom.map, Category.assoc]
  obtain ⟨y', rfl⟩ := hr1.2 y
  obtain ⟨y₀, rfl⟩ := (DerivedArrowOver.ofD_bijective _ _ n).2 y'
  have c1 : ∀ w : ShiftedHom B' ω' n,
      (FinitePushforwardColimits.cu ν ω').comp ((DerivedArrowOver.ofD (w.map (push Λ ν).mapDerivedCategory)).comp r (𝟙 Y) n) ν n =
        (DerivedArrowOver.ofD w).comp b ν n := fun w =>
    (DerivedArrowOver.comp_assoc (FinitePushforwardColimits.cu ν ω') (DerivedArrowOver.ofD (w.map (push Λ ν).mapDerivedCategory)) r (Category.comp_id ν)
      (Category.comp_id _) (Category.comp_id ν) (zero_add n) (add_zero n) (add_zero n)).symm.trans (by
        rw [FinitePushforwardColimits.cu_comp_ofD_map_push, DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD w) (FinitePushforwardColimits.cu ν B') r (Category.id_comp ν) (Category.comp_id ν)
          (Category.comp_id ν) (add_zero n) (add_zero 0) (add_zero n), hr])
  have c2 : ∀ w : ShiftedHom B' ω' n,
      (DerivedArrowOver.ofD₀ ε).comp ((DerivedArrowOver.ofD (w.map (push Λ ν).mapDerivedCategory)).comp r (𝟙 Y) n) (𝟙 Y) n =
        (DerivedArrowOver.ofD ((w.map (push Λ ν).mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ε) (zero_add n))).comp r (𝟙 Y) n := fun w =>
    (DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD₀ ε) (DerivedArrowOver.ofD (w.map (push Λ ν).mapDerivedCategory)) r (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (zero_add n) (add_zero n) (add_zero n)).symm.trans (by
        rw [DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp _ _ (zero_add n)])
  obtain ⟨v₀, hv₀⟩ := hB.2 y₀
  replace hv₀ : (v₀.map (push Λ ν).mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ε) (zero_add n) = y₀ := hv₀
  refine ⟨DerivedArrowOver.ofD v₀, ⟨(DerivedArrowOver.ofD (v₀.map (push Λ ν).mapDerivedCategory)).comp r (𝟙 Y) n, c1 v₀, ?_⟩, ?_⟩
  · change (DerivedArrowOver.ofD y₀).comp r (𝟙 Y) n = _
    rw [c2 v₀, hv₀]
  · rintro v ⟨u, h1, h2⟩
    obtain ⟨w, rfl⟩ := (DerivedArrowOver.ofD_bijective _ _ n).2 v
    have hu : u = (DerivedArrowOver.ofD (w.map (push Λ ν).mapDerivedCategory)).comp r (𝟙 Y) n :=
      (hc ω' n n (zero_add n) B).1 (h1.trans (c1 w).symm)
    rw [hu, c2 w] at h2
    have h3 := (DerivedArrowOver.ofD_bijective _ _ n).1 (hr1.1 h2)
    exact congrArg DerivedArrowOver.ofD (hB.1 (h3.symm.trans hv₀.symm))
end EtaleDuality
end
end
