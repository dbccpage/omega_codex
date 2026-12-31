import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]
theorem barChainFunctor_ext_iff {a : ℕ} {c : C} {z z' : (barChainFunctor C a).obj c} : z = z' ↔
    ∃ ho : ∀ i, z.1.obj i = z'.1.obj i, (∀ i j (f : i ⟶ j), z.1.map f =
      eqToHom (ho i) ≫ z'.1.map f ≫ eqToHom (ho j).symm) ∧
      ∀ i, z.2.app i = eqToHom (ho i) ≫ z'.2.app i := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, by simp, by simp⟩
  · obtain ⟨s, g⟩ := z
    obtain ⟨s', g'⟩ := z'
    rintro ⟨ho, hm, hg⟩
    obtain rfl : s = s' := CategoryTheory.Functor.ext ho hm
    exact congrArg (Sigma.mk s) (NatTrans.ext (funext fun i => (hg i).trans (Category.id_comp _)))
def IsLastObject {a : ℕ} {c : C} (z : (barChainFunctor C a).obj c) : Prop :=
  ∃ e : z.1.obj (Fin.last a) = c, z.2.app (Fin.last a) = eqToHom e
theorem bar_uniq {a : ℕ} {c : C} {w w' : (barChainFunctor C (a + 1)).obj c} (h : IsLastObject w) (h' : IsLastObject w')
    (e : (barChainRestrict C Fin.castSuccOrderEmb.toOrderHom).app c w =
      (barChainRestrict C Fin.castSuccOrderEmb.toOrderHom).app c w') : w = w' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  obtain ⟨ho, hm, hg⟩ := barChainFunctor_ext_iff.1 e
  have ho' : ∀ i, w.1.obj i = w'.1.obj i := Fin.lastCases (l.trans l'.symm) ho
  have hg' : ∀ i, w.2.app i = eqToHom (ho' i) ≫ w'.2.app i :=
    Fin.lastCases (by rw [hl, hl']; exact (eqToHom_trans _ _).symm) hg
  refine barChainFunctor_ext_iff.2 ⟨ho', fun i j => ?_, hg'⟩
  induction j using Fin.lastCases with
  | last =>
    intro f
    have e₁ : w.1.map f ≫ eqToHom l = w.2.app i := by
      rw [← hl]; exact (w.2.naturality f).trans (Category.comp_id _)
    have e₂ : w'.1.map f ≫ eqToHom l' = w'.2.app i := by
      rw [← hl']; exact (w'.2.naturality f).trans (Category.comp_id _)
    rw [← cancel_mono (eqToHom l), e₁, hg', ← e₂]; simp
  | cast j =>
    induction i using Fin.lastCases with
    | last => intro f; exact absurd f.le (Fin.castSucc_lt_last j).not_ge
    | cast i => intro f; exact hm i j (homOfLE (Fin.castSucc_le_castSucc_iff.1 f.le))
section
variable {a : ℕ} {c : C} (z : (barChainFunctor C a).obj c)
def extendedChainObj (i : Fin (a + 2)) : C := if h : i.1 < a + 1 then z.1.obj ⟨i.1, h⟩ else c
theorem extendedChainObj_of_lt {i : Fin (a + 2)} (h : i.1 < a + 1) : extendedChainObj z i = z.1.obj ⟨i.1, h⟩ := dif_pos h
theorem extendedChainObj_of_not_lt {i : Fin (a + 2)} (h : ¬ i.1 < a + 1) : extendedChainObj z i = c := dif_neg h
def extendedChainToLast (i : Fin (a + 2)) : extendedChainObj z i ⟶ c :=
  if h : i.1 < a + 1 then eqToHom (extendedChainObj_of_lt z h) ≫ z.2.app ⟨i.1, h⟩ else eqToHom (extendedChainObj_of_not_lt z h)
def extendedChainMap {i j : Fin (a + 2)} (f : i ≤ j) : extendedChainObj z i ⟶ extendedChainObj z j :=
  if h : j.1 < a + 1 then eqToHom (extendedChainObj_of_lt z (lt_of_le_of_lt f h)) ≫
    z.1.map (homOfLE (show (⟨i.1, lt_of_le_of_lt f h⟩ : Fin (a + 1)) ≤ ⟨j.1, h⟩ from f)) ≫
      eqToHom (extendedChainObj_of_lt z h).symm
  else extendedChainToLast z i ≫ eqToHom (extendedChainObj_of_not_lt z h).symm
theorem extendedChainMap_comp_toLast {i j : Fin (a + 2)} (f : i ≤ j) : extendedChainMap z f ≫ extendedChainToLast z j = extendedChainToLast z i := by
  by_cases h : j.1 < a + 1
  · have := z.2.naturality
      (homOfLE (show (⟨i.1, lt_of_le_of_lt f h⟩ : Fin (a + 1)) ≤ ⟨j.1, h⟩ from f))
    rw [extendedChainMap, extendedChainToLast, extendedChainToLast, dif_pos h, dif_pos h, dif_pos (show i.1 < a + 1 from lt_of_le_of_lt f h)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg _ (this.trans (Category.comp_id _))
  · rw [extendedChainMap, dif_neg h, show extendedChainToLast z j = eqToHom (extendedChainObj_of_not_lt z h) from dif_neg h]; simp
def sn : (barChainFunctor C (a + 1)).obj c :=
  ⟨{ obj := extendedChainObj z
     map f := extendedChainMap z f.le
     map_id i := by
       by_cases h : i.1 < a + 1
       · rw [extendedChainMap, dif_pos h]; simp
       · rw [extendedChainMap, extendedChainToLast, dif_neg h, dif_neg h]; simp
     map_comp {i j k} f g := by
       by_cases h : k.1 < a + 1
       · rw [extendedChainMap, extendedChainMap, extendedChainMap, dif_pos h, dif_pos h, dif_pos (show j.1 < a + 1 from lt_of_le_of_lt g.le h)]
         simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
         exact congrArg _ ((congrArg (· ≫ _) (z.1.map_comp _ _)).trans (Category.assoc _ _ _))
       · rw [show ∀ {i} (f : i ≤ k), extendedChainMap z f = extendedChainToLast z i ≫ eqToHom (extendedChainObj_of_not_lt z h).symm from
           fun _ => dif_neg h, show extendedChainMap z g.le = extendedChainToLast z j ≫ eqToHom (extendedChainObj_of_not_lt z h).symm from dif_neg h,
           ← Category.assoc, extendedChainMap_comp_toLast] },
    ⟨extendedChainToLast z, fun _ _ f => (extendedChainMap_comp_toLast z f.le).trans (Category.comp_id _).symm⟩⟩
theorem isLastObject_extendedChain : IsLastObject (sn z) := ⟨dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)⟩
theorem barF_castSucc_sn : (barChainRestrict C Fin.castSuccOrderEmb.toOrderHom).app c (sn z) = z :=
  barChainFunctor_ext_iff.2 ⟨fun i => dif_pos i.2, fun _ j _ => dif_pos j.2, fun i => dif_pos i.2⟩
end
theorem IsLastObject.face {a b : ℕ} {c : C} {z : (barChainFunctor C b).obj c} (h : IsLastObject z)
    (f : Fin (a + 1) →o Fin (b + 1)) (e : f (Fin.last a) = Fin.last b) : IsLastObject ((barChainRestrict C f).app c z) := by
  change ∃ e : z.1.obj (f (Fin.last a)) = c, z.2.app (f (Fin.last a)) = eqToHom e
  rw [e]; exact h
variable (C) in
def barSemisimplicial : ContractibleSemisimplicialFunctor.{1} C where
  X := barChainFunctor C
  T := ptF C ⋙ CategoryTheory.uliftFunctor.{1}
  f _ i := barChainRestrict C (cf i)
  ε := ⟨fun _ => TypeCat.ofHom fun _ => ⟨⟨⟩⟩, fun _ _ _ => rfl⟩
  ff _ i j e := congrArg (barChainRestrict C) (show (cf j.succ).comp (cf i) = (cf i.castSucc).comp (cf j) from
    OrderHom.ext _ _ (funext (sA_sA e)))
  fε := rfl
  ctr c := by
    refine ⟨fun _ => barChainOverLast ((Functor.const _).obj c), fun _ => sn, fun _ => rfl, fun a z => ?_,
      fun z => ?_, fun a i z => ?_⟩
    · rw [show cf (Fin.last (a + 1)) = Fin.castSuccOrderEmb.toOrderHom from
        OrderHom.ext _ _ (funext fun k => Fin.succAbove_last_apply k)]
      exact barF_castSucc_sn z
    · obtain ⟨e, he⟩ := (isLastObject_extendedChain z).face (cf 0) rfl
      refine barChainFunctor_ext_iff.2 ⟨fun i => by rw [Fin.fin_one_eq_zero i]; exact e, fun i j f => ?_, fun i => ?_⟩
      · obtain rfl := Fin.fin_one_eq_zero i
        obtain rfl := Fin.fin_one_eq_zero j
        rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
      · obtain rfl := Fin.fin_one_eq_zero i
        exact he.trans (Category.comp_id _).symm
    · refine bar_uniq ((isLastObject_extendedChain z).face _ ?_) (isLastObject_extendedChain _) (Eq.trans ?_ (barF_castSucc_sn _).symm)
      · exact (Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)).trans (Fin.succ_last _)
      · refine Eq.trans ?_ (congrArg ((barChainRestrict C (cf i)).app c) (barF_castSucc_sn z))
        exact congrArg (fun f => (barChainRestrict C f).app c (sn z)) (show (cf i.castSucc).comp
          Fin.castSuccOrderEmb.toOrderHom = Fin.castSuccOrderEmb.toOrderHom.comp (cf i) from
            OrderHom.ext _ _ (funext fun k => Fin.castSucc_succAbove_castSucc))
variable (C) in
def bar : Res C := (barSemisimplicial C).res AddCommGrpCat.free
theorem bar_Z : (bar C).Z 0 = FreeAbelianFunctor.obj (ptF C) := rfl
theorem bar_proj : (bar C).Proj := fun a => (barBas a).proj
theorem FunctorExtGroup.ev_alt (S : ContractibleSemisimplicialFunctor.{1} C) (F : C ⥤ ModuleCat.{0} R) (a : ℕ) (x : FunctorExtGroup (Z1.obj (S.X a)) F 0) (c y) :
    FunctorExtGroup.ev c y (FunctorExtGroup.pb (S.d AddCommGrpCat.free a) x) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • FunctorExtGroup.ev c ((S.f a i).app c y) x := by
  let Ψ : (Z1.obj (S.X (a + 1)) ⟶ Z1.obj (S.X a)) →+ F.obj c := AddMonoidHom.mk'
    (fun u => FunctorExtGroup.ev c y (FunctorExtGroup.pb u x)) fun u v => by
      rw [← map_add]
      exact congrArg _ ((congrArg (Ext.comp · x (zero_add 0)) (Ext.mk₀_add u v)).trans
        (Ext.add_comp _ _ _ _))
  change Ψ (S.d _ a) = _
  rw [ContractibleSemisimplicialFunctor.d, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (FunctorExtGroup.functorExtGroup_eval_pullback _ _ _ _)
def barEv (F : C ⥤ ModuleCat.{0} R) :
    Cx.Hom (RingHom.id R) (((bar C).resolutionCouple F).row 0) (barCochainComplex F) where
  f a := ((barBas a).eqv F).toLinearMap
  comm a x := by
    refine Eq.trans ?_ (Cx.alt_d (barCochainFace F) (barCochainFace_barCochainFace F) a _).symm
    funext s
    rw [Finset.sum_apply]
    refine (congrArg (FunctorExtGroup.ev _ (barChainOverLast s)) ((bar C).resolutionCouple_row_d F 0 a x)).trans ?_
    refine (congrArg (fun u => FunctorExtGroup.ev _ (barChainOverLast s) (FunctorExtGroup.pb u x)) ((barSemisimplicial C).res_d _ a)).trans
      ((FunctorExtGroup.ev_alt (barSemisimplicial C) F a x _ _).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
    refine Eq.trans (congrArg (FunctorExtGroup.ev _ · x) ?_) (FunctorExtGroup.ev_nat _ (barChainOverLast (fc (cf i) ⋙ s)) x)
    exact congrArg (Sigma.mk _) (NatTrans.ext (funext fun k => s.map_comp (homOfLE
      ((cf i).monotone k.le_last)) (homOfLE (Fin.le_last _))))
theorem barEv_bij (F : C ⥤ ModuleCat.{0} R) (a : ℕ) : Bijective ((barEv F).f a) :=
  ((barBas a).eqv F).bijective
def barHom {h₀ : C ⥤ Type} (u : h₀ ⟶ ptF C) (hu) (ρ : ∀ c, h₀.obj c) :
    Res.Hom (bar C) (nerve u hu) :=
  (nv u hu).resHom Φ₀ (barSemisimplicial C) (𝟭 C) (fun a => Z1.map (barToNerve u ρ a)) (𝟙 _)
    (fun a i => (Z1.map_comp _ _).symm.trans (Z1.map_comp (barToNerve u ρ (a + 1))
      (Functor.whiskerRight ((nv u hu).f a i) CategoryTheory.uliftFunctor.{1})))
    ((Category.comp_id _).trans (Z1.map_comp (barToNerve u ρ 0)
      (Functor.whiskerRight (nv u hu).ε CategoryTheory.uliftFunctor.{1})))
theorem barHom_z {h₀ : C ⥤ Type} (u : h₀ ⟶ ptF C) (hu ρ) : (barHom u hu ρ).z 0 = 𝟙 _ := rfl
theorem barHom_x {h₀ : C ⥤ Type} (u : h₀ ⟶ ptF C) (hu ρ a) :
    (barHom u hu ρ).x a = Z1.map (barToNerve u ρ a) := rfl
end
end PerfectRingCohomology
