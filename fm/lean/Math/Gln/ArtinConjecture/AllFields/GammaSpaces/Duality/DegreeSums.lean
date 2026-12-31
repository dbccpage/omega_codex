import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence
variable {Λ I : Type} [CommRing Λ] {k : GSp ⥤ ModuleCat.{0} Λ} {X Y Z : GSp} {ι : I → (X ⟶ Y)}

def Gen (k : GSp ⥤ ModuleCat.{0} Λ) (ι : I → (X ⟶ Y)) : Prop := ∀ M : Submodule Λ (k.obj Y), (∀ i x, k.map (ι i) x ∈ M) → ∀ v, v ∈ M

theorem mm (k : GSp ⥤ ModuleCat.{0} Λ) (f : X ⟶ Y) (g : Y ⟶ Z) (x) : k.map g (k.map f x) = k.map (f ≫ g) x := by simp
theorem Gen.comp (h : Gen k ι) (f : Y ⟶ Z) (s : Surjective (k.map f)) : Gen k fun i => ι i ≫ f := fun M hM =>
  s.forall.2 (h (M.comap (k.map f).hom) (by simpa using hM))
theorem Gen.ext (h : Gen k ι) {Q} {f g : k.obj Y ⟶ Q} (e : ∀ i, k.map (ι i) ≫ f = k.map (ι i) ≫ g) : f = g :=
  ConcreteCategory.hom_ext _ _ (h (LinearMap.eqLocus f.hom g.hom) fun i => ConcreteCategory.congr_hom (e i))
theorem gen_of_preserves (k : GSp ⥤ ModuleCat.{0} Λ) [PreservesColimitsOfShape (Discrete I) k] (c : IsColimit (Cofan.mk Y ι)) : Gen k ι := fun M hM v => by
  have : (ModuleCat.ofHom M.mkQ : k.obj Y ⟶ _) = 0 := (isColimitOfPreserves k c).hom_ext fun i =>
    ConcreteCategory.hom_ext _ _ fun x => (Submodule.Quotient.mk_eq_zero M).2 (hM i.as x)
  exact (Submodule.Quotient.mk_eq_zero M).1 (ConcreteCategory.congr_hom this v)

structure Good (p : ℕ) (k : GSp ⥤ ModuleCat.{0} Λ) : Prop where
  iso : ∀ {X Y} {f : X ⟶ Y}, IsEqv (ZMod p) f → IsIso (k.map f)
  zero : Subsingleton (k.obj (𝟙_ GSp))
  gen : ∀ {I : Type} {X Y} {ι : I → (X ⟶ Y)}, IsColimit (Cofan.mk Y ι) → Gen k ι

variable {p : ℕ}
theorem Good.bij (h : Good p k) {f : X ⟶ Y} (e : IsEqv (ZMod p) f) : Bijective (k.map f) :=
  have := h.iso e; ConcreteCategory.bijective_of_isIso _
theorem Good.null (h : Good p k) (f : X ⟶ 𝟙_ GSp) : k.map f = 0 := ConcreteCategory.hom_ext _ _ fun _ => h.zero.elim _ _

theorem Good.coord [DecidableEq I] (h : Good p k) (c : IsColimit (Cofan.mk Y ι)) (i : I) :
    ∃ q : k.obj Y →ₗ[Λ] k.obj X, ∀ j x, q (k.map (ι j) x) = if j = i then x else 0 := by
  obtain ⟨Z, f, o, e⟩ : ∃ (Z : GSp) (f : X ⟶ Z) (_ : 𝟙_ GSp ⟶ Z), IsEqv (ZMod p) f :=
    ⟨_, _, collapse.pt _, collapse.isEqv_π _ (Formal.baseIncl.app X) (acyclic_cst _ ((level .nil).obj X))⟩
  have := h.iso e
  obtain ⟨d, hd⟩ : ∃ d : Y ⟶ Z, ∀ j, ι j ≫ d = if j = i then f else toUnit _ ≫ o := ⟨_, Cofan.IsColimit.fac c _⟩
  refine ⟨(k.map d ≫ inv (k.map f)).hom, fun j x => ?_⟩
  change inv (k.map f) (k.map d _) = _
  rw [mm, hd]; split_ifs <;> simp [h.null]

theorem Good.desc (h : Good p k) (c : IsColimit (Cofan.mk Y ι)) {f : Y ⟶ Z} (e : IsEqv (ZMod p) f) (a : I → Λ) :
    ∃ τ : k.obj Z ⟶ k.obj X, ∀ i, k.map (ι i ≫ f) ≫ τ = a i • 𝟙 _ := by
  classical
  have := h.iso e
  let s : (I →₀ k.obj X) →ₗ[Λ] k.obj Y := Finsupp.lsum Λ fun i => (k.map (ι i)).hom
  have hs : ∀ i x, s (.single i x) = k.map (ι i) x := by simp [s]
  have b : Bijective s := ⟨fun v w e => Finsupp.ext fun i => by
    obtain ⟨q, hq⟩ := h.coord c i
    have : q ∘ₗ s = Finsupp.lapply i := Finsupp.lhom_ext fun j x => by simp [hs, hq, Finsupp.single_apply]
    exact (LinearMap.congr_fun this v).symm.trans ((congrArg q e).trans (LinearMap.congr_fun this w)),
    h.gen c (LinearMap.range s) fun i x => ⟨_, hs i x⟩⟩
  refine ⟨inv (k.map f) ≫ ModuleCat.ofHom (Finsupp.lsum Λ (fun i => a i • .id) ∘ₗ (LinearEquiv.ofBijective s b).symm.toLinearMap), fun i => ?_⟩
  rw [k.map_comp_assoc, IsIso.hom_inv_id_assoc]
  ext x; simp [← hs]

theorem Good.diag (h : Good p k) (r : Reduced X) (o : 𝟙_ GSp ⟶ X) :
    k.map (lift (𝟙 X) (𝟙 X)) = k.map (lift (𝟙 X) (toUnit _ ≫ o)) + k.map (lift (toUnit _ ≫ o) (𝟙 X)) := by
  let j : Bool → (X ⟶ X ⊗ X) := fun b => bif b then lift (𝟙 X) (toUnit _ ≫ o) else lift (toUnit _ ≫ o) (𝟙 X)
  have g := (h.gen (coproductIsCoproduct fun _ : Bool => X)).comp (Sigma.desc j) ((h.bij (isEqv_sum_prod _ r r o o)).2.forall.2 fun v =>
    ⟨k.map (coprod.desc (Sigma.ι (fun _ => X) true) (Sigma.ι (fun _ => X) false)) v, by rw [mm, coprod.desc_comp, Sigma.ι_desc, Sigma.ι_desc]; rfl⟩)
  have : 𝟙 _ = k.map (fst X X) ≫ k.map (j true) + k.map (snd X X) ≫ k.map (j false) := g.ext fun b => by
    rw [Sigma.ι_desc, Preadditive.comp_add, ← k.map_comp_assoc, ← k.map_comp_assoc]
    cases b <;> simp only [j, cond_true, cond_false, lift_fst, lift_snd] <;> simp [h.null]
  have := k.map (lift (𝟙 X) (𝟙 X)) ≫= this
  rw [Preadditive.comp_add, ← k.map_comp_assoc, ← k.map_comp_assoc, lift_fst, lift_snd] at this
  simpa [j] using this

theorem Good.ker_fold (h : Good p k) {ι : Fin 2 → (X ⟶ Y)} (c : IsColimit (Cofan.mk Y ι)) (f : Y ⟶ Z) {r : Z ⟶ X} (e : IsEqv (ZMod p) r)
    (w : ∀ i, ι i ≫ f ≫ r = 𝟙 X) {W} (δ : W ⟶ k.obj Y) (inj : Injective δ) (ex : ∀ x, k.map f x = 0 ↔ ∃ w, δ w = x) :
    ∃ a : k.obj X ≅ W, a.hom ≫ δ = k.map (ι 0) - k.map (ι 1) := by
  obtain ⟨q, hq⟩ := h.coord c 0
  have w' : ∀ i x, k.map r (k.map f (k.map (ι i) x)) = x := fun i x => by rw [mm, mm, w]; simp
  have dec : 𝟙 (k.obj Y) = ModuleCat.ofHom q ≫ (k.map (ι 0) - k.map (ι 1)) + k.map f ≫ k.map r ≫ k.map (ι 1) :=
    (h.gen c).ext fun i => by ext x; fin_cases i <;> simp [hq, w']
  have d : ∀ v, δ v = k.map (ι 0) (q (δ v)) - k.map (ι 1) (q (δ v)) := fun v => by
    simpa [(ex _).2 ⟨v, rfl⟩] using ConcreteCategory.congr_hom dec (δ v)
  have b : Bijective (q ∘ₗ δ.hom) := ⟨fun v w (e : q (δ v) = q (δ w)) => inj (by rw [d v, e, ← d]), fun x => by
    obtain ⟨v, hv⟩ := (ex (k.map (ι 0) x - k.map (ι 1) x)).1 ((h.bij e).1 (by simp [w']))
    exact ⟨v, by simp [hv, hq]⟩⟩
  exact ⟨(LinearEquiv.ofBijective _ b).toModuleIso.symm, (Iso.inv_comp_eq _).2 (ConcreteCategory.hom_ext _ _ d)⟩

variable [Fact p.Prime] (S : StableTheory p) (j : ℤ)

theorem gen_theory (c : IsColimit (Cofan.mk Y ι)) : Gen (S.H j) ι := fun M hM v => by
  classical
  have fin : ∀ J : Finset (Discrete I), ∃ (P : GSp) (u : P ⟶ Y), (∀ x, (S.H j).map u x ∈ M) ∧ ∀ i ∈ J, ∃ t, t ≫ u = ι i.as := fun J => by
    induction J using Finset.induction with
    | empty =>
      have := S.acyclic j (acyclic_cst _ ((level .nil).obj Y))
      have u : cst.obj ((level .nil).obj Y) ⟶ Y := Formal.baseIncl.app Y
      exact ⟨_, u, fun x => by rw [this.elim x 0, map_zero]; exact zero_mem _, by simp⟩
    | insert i J _ ih =>
      obtain ⟨P, u, h1, h2⟩ := ih
      let B : SSet.{0} := (Functor.const _).obj Empty
      have : Mono (initial.to P) := (GSp.mono_iff _).2 fun n K x => Empty.elim (((initial.to (cst.obj B)).app n).app K x)
      have z : ∀ x : (S.H (j - 1)).obj (⊥_ GSp), x = 0 := fun x => by
        have u : cst.obj ((level .nil).obj (⊥_ GSp)) ⟶ ⊥_ GSp := Formal.baseIncl.app _
        have := mm (S.H (j - 1)) (initial.to _) u x
        rw [(S.acyclic _ (acyclic_cst _ _)).elim ((S.H (j - 1)).map (initial.to _) x) 0, map_zero, initial.hom_ext (_ ≫ u) (𝟙 _)] at this
        simpa using this.symm
      have e := fun w => (S.exact₃ (IsPushout.of_hasBinaryCoproduct' P X) (j - 1) w).1 (z _)
      rw [sub_add_cancel] at e
      refine ⟨_, coprod.desc u (ι i.as), fun x => ?_, (Finset.forall_mem_insert _ _ _).2 ⟨⟨_, coprod.inr_desc _ _⟩, fun i hi => ?_⟩⟩
      · obtain ⟨a, b, rfl⟩ := e x
        rw [map_add, mm, mm, coprod.inl_desc, coprod.inr_desc]; exact add_mem (h1 _) (hM _ _)
      · obtain ⟨t, ht⟩ := h2 i hi
        exact ⟨t ≫ coprod.inl, by rwa [Category.assoc, coprod.inl_desc]⟩
  have : IsIso (Sigma.desc ι) := ((colimit.isColimit _).coconePointUniqueUpToIso c).isIso_hom
  obtain ⟨v, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((S.H j).map (Sigma.desc ι))).2 v
  have := S.finitary j
  obtain ⟨J, y, rfl⟩ : ∃ (J : Finset (Discrete I)) (y : _), (S.H j).map (Sigma.desc fun i : J => Sigma.ι (fun _ : I => X) i.1.as) y = v :=
    Concrete.isColimit_exists_rep _ (isColimitOfPreserves (S.H j) (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone fun _ : I => X)) v
  obtain ⟨P, u, h1, h2⟩ := fin J
  choose t ht using fun i : J => h2 i i.2
  have e : (Sigma.desc fun i : J => Sigma.ι (fun _ : I => X) i.1.as) ≫ Sigma.desc ι = Sigma.desc t ≫ u :=
    Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, ht]
  rw [mm, e, ← mm]; exact h1 _

instance colimits_tensorLeft (X : GSp) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_of_evaluation _ fun n => preservesColimits_of_evaluation _ fun K =>
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} ((evaluation _ GammaSet₂).obj n ⋙ (evaluation _ Type).obj K ⋙ tensorLeft ((X.obj n).obj K)))

def sm : SSet.{0} ⥤ GSp ⥤ ModuleCat.{0} ℤ_[p] := cst ⋙ curriedTensor GSp ⋙ (Functor.whiskeringRight _ _ _).obj (S.H j)

theorem good_smash_obj (B) : Good p ((sm S j).obj B) where
  iso e := S.isIso j (e.cst_tensor _ B)
  zero := have := S.acyclic j (acyclic_cst _ B); ((S.H j).mapIso (ρ_ (cst.obj B))).toLinearEquiv.toEquiv.subsingleton
  gen c := gen_theory S j (isColimitCofanMkObjOfIsColimit (tensorLeft (cst.obj B)) _ _ c)

theorem exists_δ {A A' : SSet.{0}} (i : A ⟶ A') [Mono i] :
    ∃ δ : ∀ B X, ((sm S (j + 1)).obj B).obj ((smashPair i).obj X) ⟶ ((sm S j).obj B).obj (cst.obj A ⊗ X),
      (∀ B X Y (f : X ⟶ Y), δ B X ≫ ((sm S j).obj B).map (_ ◁ f) = ((sm S (j + 1)).obj B).map ((smashPair i).map f) ≫ δ B Y) ∧
      (∀ B B' (f : B ⟶ B') X, δ B X ≫ ((sm S j).map f).app _ = ((sm S (j + 1)).map f).app _ ≫ δ B' X) ∧
      ∀ B X, (∀ x, ((sm S j).obj B).map (cst.map i ▷ X) x = 0 ↔ ∃ w, δ B X w = x) ∧
        (Surjective (((sm S (j + 1)).obj B).map (cst.map i ▷ X)) → Injective (δ B X)) := by
  have m : ∀ B X, Mono (cst.obj B ◁ cst.map i ▷ X) := fun B X => (GSp.mono_iff _).2 fun n K =>
    injective_id.prodMap ((GSp.mono_iff (cst.map i ▷ X)).1 inferInstance n K)
  have s : ∀ B X, IsPushout (cst.obj B ◁ cst.map i ▷ X) (_ ◁ toUnit _) (_ ◁ collapse.π (cst.map i ▷ X)) (_ ◁ collapse.pt _) :=
    fun B X => (collapse.isPushout (cst.map i ▷ X)).map (tensorLeft (cst.obj B))
  have z : ∀ j B (x : (S.H j).obj (cst.obj B ⊗ 𝟙_ GSp)), x = 0 := fun j B _ => (good_smash_obj S j B).zero.elim _ _
  refine ⟨fun B X => S.δ (s B X) j, fun B X Y f => ?_, fun B B' f X => ?_, fun B X => ⟨fun x => ?_, fun su => ?_⟩⟩
  · let u : Arrow.mk (cst.map i ▷ X) ⟶ .mk (cst.map i ▷ Y) := Arrow.homMk (cst.obj A ◁ f) (cst.obj A' ◁ f) rfl
    exact S.δ_natural (s B X) (s B Y) (_ ◁ _ ◁ f) (_ ◁ _ ◁ f) (𝟙 _) (_ ◁ collapse.map u) rfl rfl
      (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, collapse.π_map]; rfl) (by rw [← whiskerLeft_comp, collapse.pt_map, Category.id_comp]) j
  · exact S.δ_natural (s B X) (s B' X) (cst.map f ▷ _) (cst.map f ▷ _) (cst.map f ▷ _) (cst.map f ▷ _)
      (whisker_exchange _ _) (whisker_exchange _ _) (whisker_exchange _ _) (whisker_exchange _ _) j
  · exact (and_iff_left (z j B _)).symm.trans (S.exact₁ (s B X) j x)
  · refine (injective_iff_map_eq_zero (S.δ (s B X) j).hom).2 fun w hw => ?_
    obtain ⟨a, b, rfl⟩ := (S.exact₃ (s B X) j w).1 hw
    obtain ⟨a, rfl⟩ : ∃ c, (S.H (j + 1)).map (cst.obj B ◁ cst.map i ▷ X) c = a := su a
    rw [mm, (s B X).w, ← mm, ← map_add, z _ B (_ + b), map_zero]
end ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence
