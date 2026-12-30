import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtFunctoriality
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
lemma ext_mapExactFunctor_counit_naturality {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] [HasExt.{0} C] [HasExt.{0} E]
    [EnoughInjectives C] (L : E ⥤ C) (R : C ⥤ E) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] (adj : L ⊣ R) {A B : C} {n : ℕ}
    (x : Ext.{0} A B n) :
    ((x.mapExactFunctor R : Ext.{0} _ _ n).mapExactFunctor L).comp
      (Ext.mk₀ (show L.obj (R.obj B) ⟶ B from adj.counit.app B)) (add_zero n) =
      (Ext.mk₀ (show L.obj (R.obj A) ⟶ A from adj.counit.app A)).comp x (zero_add n) := by
  have h := ext_map_nat adj.counit x
  rw [ext_map_id, ext_map_comp] at h
  exact h.symm
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} {M N : ModuleCat.{0} Λ}
lemma derivedArrow_comp_assoc_degree_zero {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {Q : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L Q) {ef fg efg} (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg)
    (h₃ : ef ≫ g = efg) : (α.comp φ ef 0).comp ψ efg 0 = α.comp (φ.comp ψ fg 0) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ rfl rfl rfl
def counitArrow (c : X ⟶ Y) (F : Sh Λ X) : DerivedArrowOver c 0 ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ Y).obj ((push Λ c).obj F)) :=
  DerivedArrowOver.ofSh (G := (push Λ c).obj F) ((etalePullbackPushAdj Λ c).counit.app F)
lemma counitArrow_isPush (c : X ⟶ Y) [IsFinite c] (F : Sh Λ X) : (counitArrow c F).IsPush := DerivedArrowOver.counit_isPush F
lemma counitArrow_fact (c : X ⟶ Y) (F : Sh Λ X) : counitArrow c F =
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (show (pb Λ c).obj ((push Λ c).obj F) ⟶ F from (etalePullbackPushAdj Λ c).counit.app F))).comp
      (DerivedArrowOver.ofSh (𝟙 ((pb Λ c).obj ((push Λ c).obj F)))) c 0 := ofSh_fact _
lemma counitArrow_ext (c : X ⟶ Y) [IsFinite c] {F G : Sh Λ X} {i : ℕ} (x : Ext F G i) :
    (counitArrow c G).comp (extEquiv _ _ i (x.mapExactFunctor (push Λ c))) c i =
      (extEquiv _ _ i x).comp (counitArrow c F) c i := by
  rw [counitArrow_fact, counitArrow_fact,
    DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp c) (Category.comp_id c) (Category.comp_id c) (add_zero (0 : ℤ)) (zero_add (i : ℤ))
      (zero_add (i : ℤ)), ← extEquiv_map,
    ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp (𝟙 X)) (Category.id_comp c) (Category.id_comp c) (zero_add (i : ℤ))
      (add_zero (i : ℤ)) (add_zero (i : ℤ)),
    ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp (𝟙 X)) (Category.id_comp c) (Category.id_comp c) (add_zero (i : ℤ))
      (add_zero (0 : ℤ)) (add_zero (i : ℤ))]
  have h0 := ext_mapExactFunctor_counit_naturality (pb Λ c) (push Λ c) (etalePullbackPushAdj Λ c) x
  have h := congrArg (extEquiv _ _ i) h0
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀] at h
  exact congrArg (fun z => DerivedArrowOver.comp z (DerivedArrowOver.ofSh (𝟙 ((pb Λ c).obj ((push Λ c).obj F)))) c i) h
lemma counitArrow_unit (c : X ⟶ Y) :
    (counitArrow c (one Λ X)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (unitOne c))) c 0 = DerivedArrowOver.u c := by
  refine (ofSh_comp_ofD₀ _ _).trans (congrArg DerivedArrowOver.ofSh ?_)
  exact ((etalePullbackPushAdj Λ c).homEquiv_counit _ _ _).symm.trans (((etalePullbackPushAdj Λ c).homEquiv _ _).symm_apply_apply _)
lemma etaleExt_tr_eq_unitOne_comp_trSh (c : X ⟶ Y) [IsFinite c] (i : ℕ) (x : ConstantSheafCohomology X M i) : ConstantSheafCohomology.tr c M i x =
    ((Ext.mk₀ (unitOne c)).comp (x.mapExactFunctor (push Λ c)) (zero_add i)).comp (Ext.mk₀ (trSh c M)) (add_zero i) := by
  unfold ConstantSheafCohomology.tr
  rw [dif_pos (inferInstanceAs (PreservesFiniteColimits (push Λ c)))]
  rfl
lemma extCohomologyEquiv_tr (c : X ⟶ Y) [IsFinite c] (i : ℕ) (x : ConstantSheafCohomology X M i)
    (w : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((push Λ c).obj ((cst Λ X).obj M))) i)
    (hw : (counitArrow c _).act w i = extCohomologyEquiv X M i x) :
    extCohomologyEquiv Y M i (ConstantSheafCohomology.tr c M i x) = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c M))).act w i := by
  have h : w = (extEquiv _ _ i (x.mapExactFunctor (push Λ c))).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (unitOne c))) (𝟙 Y) i := by
    apply ((counitArrow_isPush c _).acyc i i (zero_add _)).1
    show DerivedArrowOver.act _ _ _ = DerivedArrowOver.act _ _ _
    rw [hw]
    apply comp_u_injective c
    rw [DerivedArrowOver.act_comp_u, ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id c) (Category.id_comp (𝟙 Y)) (Category.comp_id c)
      (zero_add (i : ℤ)) (add_zero (i : ℤ)) (add_zero (i : ℤ)), counitArrow_ext,
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp c) (Category.comp_id c) (Category.comp_id c) (add_zero (i : ℤ)) (add_zero (0 : ℤ))
        (add_zero (i : ℤ)), counitArrow_unit]
    rfl
  rw [h, DerivedArrowOver.act_id_map _ _ (zero_add _), etaleExt_tr_eq_unitOne_comp_trSh]
  show extEquiv _ _ i _ = _
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀]
lemma exists_counitArrow_act_eq (c : X ⟶ Y) [IsFinite c] (i : ℕ) (x : ConstantSheafCohomology X M i) :
    ∃ w : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((push Λ c).obj ((cst Λ X).obj M))) i, (counitArrow c _).act w i = extCohomologyEquiv X M i x :=
  ((counitArrow_isPush c _).acyc i i (zero_add _)).2 _
theorem ConstantSheafCohomology.mul_tr (c : X ⟶ Y) [IsFinite c] {i j k : ℕ} (h : i + j = k) (x : ConstantSheafCohomology Y (ModuleCat.of Λ Λ) i) (y : ConstantSheafCohomology X M j) :
    x.comp (ConstantSheafCohomology.tr c M j y) h = ConstantSheafCohomology.tr c M k ((ConstantSheafCohomology.pull c _ i x).comp y h) := by
  apply (extCohomologyEquiv Y M k).injective
  obtain ⟨w, hw⟩ := exists_counitArrow_act_eq c j y
  have hk : (j : ℤ) + i = k := by omega
  rw [extCohomologyEquiv_mul, extCohomologyEquiv_tr c j y w hw, extCohomologyEquiv_tr c k _ (w.comp (extCohomologyEquiv Y _ i x) (𝟙 Y) k)
    (by rw [act_comp_eq_comp_u_act _ hk, hw, extCohomologyEquiv_mul, extCohomologyEquiv_pull]),
    DerivedArrowOver.act_id_map _ _ (zero_add _), DerivedArrowOver.act_id_map _ _ (zero_add _)]
  exact DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (zero_add _) hk hk
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} {M N : ModuleCat.{0} Λ}
section sums
variable {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {Q : D Λ Z} {ι : Type} (s : Finset ι)
lemma derivedArrow_sum_comp (φ : ι → DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L Q) {fg k} (h hk) :
    (∑ j ∈ s, φ j).comp ψ fg k h hk = ∑ j ∈ s, (φ j).comp ψ fg k h hk :=
  map_sum (AddMonoidHom.mk' (fun a : DerivedArrowOver f n K L => a.comp ψ fg k h hk) fun a b => DerivedArrowOver.add_comp a b ψ h hk) φ s
lemma derivedArrow_comp_sum (φ : DerivedArrowOver f n K L) (ψ : ι → DerivedArrowOver g m L Q) {fg k} (h hk) :
    φ.comp (∑ j ∈ s, ψ j) fg k h hk = ∑ j ∈ s, φ.comp (ψ j) fg k h hk :=
  map_sum (AddMonoidHom.mk' (fun a : DerivedArrowOver g m L Q => φ.comp a fg k h hk) fun a b => DerivedArrowOver.comp_add φ a b h hk) ψ s
lemma derivedArrow_sum_act (φ : ι → DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) :
    (∑ j ∈ s, φ j).act c k = ∑ j ∈ s, (φ j).act c k :=
  map_sum (AddMonoidHom.mk' (fun a : DerivedArrowOver f m K L => a.act c k) fun a b => DerivedArrowOver.add_act a b c h) φ s
lemma ofSh_sum {F : Sh Λ X} {G : Sh Λ Y} (a : ι → ((pb Λ f).obj G ⟶ F)) :
    DerivedArrowOver.ofSh (∑ j ∈ s, a j) = ∑ j ∈ s, DerivedArrowOver.ofSh (a j) :=
  map_sum (AddMonoidHom.mk' (fun a : (pb Λ f).obj G ⟶ F => DerivedArrowOver.ofSh a) fun a b => DerivedArrowOver.ofSh_add a b) a s
end sums
def IsTraceArrow (c : X ⟶ Y) (M : ModuleCat.{0} Λ)
    (τ : DerivedArrowOver (𝟙 Y) 0 ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) ((singleTerm₂ Λ Y).obj ((push Λ c).obj ((cst Λ X).obj M)))) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y) (ι : Type) [Fintype ι] (a : ι → (Sp Ω ⟶ X))
    (h : ∀ j, a j ≫ c = y), (∀ x : Sp Ω ⟶ X, x ≫ c = y → ∃! j, a j = x) →
    (DerivedArrowOver.cst y M).comp τ y 0 = ∑ j, (DerivedArrowOver.cst (a j) M).comp (counitArrow c _) y 0 (h j)
lemma eq_sum_iff_ofSh_eq_sum {y : W ⟶ Y} {F : Sh Λ W} {G : Sh Λ Y} {ι : Type} [Fintype ι] (s : (pb Λ y).obj G ⟶ F)
    (t : ι → ((pb Λ y).obj G ⟶ F)) {S} {T : ι → _} (e₁ : S = DerivedArrowOver.ofSh s) (e₂ : ∀ j, T j = DerivedArrowOver.ofSh (t j)) :
    s = ∑ j, t j ↔ S = ∑ j, T j := by
  rw [e₁, Finset.sum_congr rfl fun j _ => e₂ j, ← ofSh_sum]
  exact DerivedArrowOver.ofSh_bij.1.eq_iff.symm
lemma isTrSh_iff (c : X ⟶ Y) (τ : (push Λ c).obj ((cst Λ X).obj M) ⟶ (cst Λ Y).obj M) :
    IsTrSh c M τ ↔ IsTraceArrow c M (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map τ)) :=
  ⟨fun H Ω _ _ y ι _ a h hu => (eq_sum_iff_ofSh_eq_sum _ _ (ofSh_comp_ofD₀ _ _) fun j => DerivedArrowOver.ofSh_comp _ _ (h j)).1
      (H ⟨Ω, y⟩ ι a h hu),
   fun H y ι _ a h hu => (eq_sum_iff_ofSh_eq_sum _ _ (ofSh_comp_ofD₀ _ _) fun j => DerivedArrowOver.ofSh_comp _ _ (h j)).2
      (H y.Ω y.x ι a h hu)⟩
lemma isTrSh_trSh (c : X ⟶ Y) (h : ∃ τ, IsTrSh c M τ) : IsTrSh c M (trSh c M) := by
  unfold trSh; rw [dif_pos h]; exact h.choose_spec
lemma pt_aux {b : X ⟶ Y} {G : Sh Λ Y} (α β : (pb Λ b).obj G ⟶ (cst Λ X).obj M) (p : W ⟶ X)
    (h : (DerivedArrowOver.cst p M).comp (DerivedArrowOver.ofSh α) (p ≫ b) 0 = (DerivedArrowOver.cst p M).comp (DerivedArrowOver.ofSh β) (p ≫ b) 0) :
    (pb Λ p).map α = (pb Λ p).map β := by
  have h' := DerivedArrowOver.ofSh_bij.1 (((DerivedArrowOver.ofSh_comp _ α rfl).symm.trans h).trans (DerivedArrowOver.ofSh_comp _ β rfl))
  exact (Iso.cancel_iso_hom_right _ _ ((constantSheafPullbackIso Λ p).app M)).1
    ((Iso.cancel_iso_inv_left ((pbComp Λ p b (p ≫ b) rfl).app G) _ _).1 h')
lemma ext_small {b : X ⟶ Y} {G : Sh Λ Y} (α β : DerivedArrowOver b 0 ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) ((singleTerm₂ Λ Y).obj G))
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (p : Sp Ω ⟶ X),
      (DerivedArrowOver.cst p M).comp α (p ≫ b) 0 = (DerivedArrowOver.cst p M).comp β (p ≫ b) 0) : α = β := by
  obtain ⟨α, rfl⟩ := DerivedArrowOver.ofSh_bij.2 α
  obtain ⟨β, rfl⟩ := DerivedArrowOver.ofSh_bij.2 β
  exact congrArg _ (sh_ext_small _ _ fun x _ => pt_aux α β x.x (h x.Ω x.x))
lemma ext_closed {κ : Type} [Field κ] [IsAlgClosed κ] (s : X ⟶ Sp κ) [LocallyOfFiniteType s]
    {b : X ⟶ Y} {G : Sh Λ Y} (α β : DerivedArrowOver b 0 ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) ((singleTerm₂ Λ Y).obj G))
    (h : ∀ p : Sp κ ⟶ X, p ≫ s = 𝟙 _ → (DerivedArrowOver.cst p M).comp α (p ≫ b) 0 = (DerivedArrowOver.cst p M).comp β (p ≫ b) 0) : α = β := by
  obtain ⟨α, rfl⟩ := DerivedArrowOver.ofSh_bij.2 α
  obtain ⟨β, rfl⟩ := DerivedArrowOver.ofSh_bij.2 β
  exact congrArg _ (sh_ext_closed s _ _ fun x hx => pt_aux α β x (h x hx))
lemma derivedArrow_comp_congr {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {Q : D Λ Z} {L' : D Λ Y} {fg fg' : X ⟶ Z}
    {φ : DerivedArrowOver f 0 K L} {ψ : DerivedArrowOver g 0 L Q} {φ' : DerivedArrowOver f 0 K L'} {ψ' : DerivedArrowOver g 0 L' Q} (h : f ≫ g = fg) (h' : f ≫ g = fg')
    (e : φ.comp ψ fg 0 = φ'.comp ψ' fg 0) : φ.comp ψ fg' 0 = φ'.comp ψ' fg' 0 := by
  obtain rfl : fg = fg' := h.symm.trans h'
  exact e
lemma finite_geometric_fiber_of_isFinite (c : X ⟶ Y) [IsFinite c] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y) :
    Finite {x : Sp Ω ⟶ X // x ≫ c = y} := by
  have := (HH_finite_scheme_bijective_points (pullback.snd c y) (done ℤ _) 0).1
  refine Finite.of_injective (β := {x : Sp Ω ⟶ pullback c y // x ≫ pullback.snd c y = 𝟙 _})
    (fun x => ⟨pullback.lift x.1 (𝟙 _) (by simp [x.2]), pullback.lift_snd _ _ _⟩) fun x x' h => Subtype.ext ?_
  exact ((pullback.lift_fst _ _ _).symm.trans (congrArg (fun z => z.1 ≫ pullback.fst c y) h)).trans
    (pullback.lift_fst _ _ _)
lemma IsTraceArrow.trace_stalk_eq_sum_fibre {c : X ⟶ Y} {τ} (H : IsTraceArrow c M τ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y)
    [Fintype {x : Sp Ω ⟶ X // x ≫ c = y}] :
    (DerivedArrowOver.cst y M).comp τ y 0 = ∑ j : {x : Sp Ω ⟶ X // x ≫ c = y}, (DerivedArrowOver.cst j.1 M).comp (counitArrow c _) y 0 j.2 :=
  H Ω y _ Subtype.val (fun j => j.2) fun x hx => ⟨⟨x, hx⟩, rfl, fun _ hj => Subtype.ext hj⟩
lemma ofD0_sgl_map_injective {F G : Sh Λ X} {a b : F ⟶ G} (h : DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a) = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map b)) :
    a = b := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map] at h
  exact (cancel_epi _).1 (DerivedArrowOver.ofSh_bij.1 h)
lemma ofD0_sgl_map_surjective {F G : Sh Λ X} (α : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj G) ((singleTerm₂ Λ X).obj F)) :
    ∃ a : F ⟶ G, DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a) = α := by
  obtain ⟨a, rfl⟩ := DerivedArrowOver.ofSh_bij.2 α
  refine ⟨(etalePullbackIdIso Λ X).inv.app F ≫ a, ?_⟩
  rw [DerivedArrowOver.ofD_degreeZero_single_map]
  exact congrArg DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom_inv_id_app_assoc F a)
theorem IsTrSh.unique {c : X ⟶ Y} [IsFinite c] {τ τ'} (h : IsTrSh c M τ) (h' : IsTrSh c M τ') : τ = τ' := by
  refine ofD0_sgl_map_injective (ext_small _ _ fun Ω _ _ p => ?_)
  have := finite_geometric_fiber_of_isFinite c p
  have := Fintype.ofFinite {x : Sp Ω ⟶ X // x ≫ c = p}
  exact derivedArrow_comp_congr (Category.comp_id p) rfl
    ((((isTrSh_iff c τ).1 h).trace_stalk_eq_sum_fibre p).trans (((isTrSh_iff c τ').1 h').trace_stalk_eq_sum_fibre p).symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} {M N : ModuleCat.{0} Λ}
lemma isTraceArrow_trSh (c : X ⟶ Y) (h : ∃ τ, IsTrSh c M τ) : IsTraceArrow c M (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c M))) :=
  (isTrSh_iff c _).1 (isTrSh_trSh c h)
lemma act_act_degree_zero {e : W ⟶ X} {f : X ⟶ Y} {J : D Λ W} {K : D Λ X} {L : D Λ Y} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L)
    {n : ℤ} (c : EtaleHypercohomology L n) {ef} (h : e ≫ f = ef) : α.act (φ.act c n) n = (α.comp φ ef 0).act c n :=
  DerivedArrowOver.act_act α φ c h (zero_add n) (zero_add n) (add_zero 0)
lemma IsTraceArrow.cst_comp_trace_eq_sum_fiber {c : X ⟶ Y} {τ} (H : IsTraceArrow c M τ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y)
    [Fintype {x : Sp Ω ⟶ X // x ≫ c = y}] {Q : D Λ Y} (ψ : DerivedArrowOver (𝟙 Y) 0 _ Q) :
    (DerivedArrowOver.cst y M).comp (τ.comp ψ (𝟙 Y) 0) y 0 =
      ∑ j : {x : Sp Ω ⟶ X // x ≫ c = y}, (DerivedArrowOver.cst j.1 M).comp ((counitArrow c _).comp ψ c 0) y 0 j.2 := by
  rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id y) (Category.id_comp _) (Category.comp_id y), H.trace_stalk_eq_sum_fibre y,
    derivedArrow_sum_comp]
  exact Finset.sum_congr rfl fun j _ => derivedArrow_comp_assoc_degree_zero _ _ _ j.2 (Category.comp_id c) (Category.comp_id y)
lemma cst_comp_naturality (a : M ⟶ N) (p : W ⟶ X) {g : X ⟶ Y} {Q : D Λ Y} (ψ : DerivedArrowOver g 0 _ Q) {pg} (h : p ≫ g = pg) :
    (DerivedArrowOver.cst p N).comp ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).comp ψ g 0) pg 0 =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ W).map ((cst Λ W).map a))).comp ((DerivedArrowOver.cst p M).comp ψ pg 0) pg 0 := by
  rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id p) (Category.id_comp g) h, DerivedArrowOver.cst_nat,
    derivedArrow_comp_assoc_degree_zero _ _ _ (Category.id_comp p) h h]
theorem ConstantSheafCohomology.tr_map (c : X ⟶ Y) [IsFinite c] (h : ∃ τ, IsTrSh c M τ) (h' : ∃ τ, IsTrSh c N τ) (a : M ⟶ N) (i : ℕ)
    (x : ConstantSheafCohomology X M i) : ConstantSheafCohomology.tr c N i (ConstantSheafCohomology.map X a i x) = ConstantSheafCohomology.map Y a i (ConstantSheafCohomology.tr c M i x) := by
  obtain ⟨ι, hι⟩ := (counitArrow_isPush c ((cst Λ X).obj N) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).comp (counitArrow c ((cst Λ X).obj M)) c 0)
  dsimp only at hι
  have key : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c N))).comp ι (𝟙 Y) 0 =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map ((cst Λ Y).map a))).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c M))) (𝟙 Y) 0 := by
    refine ext_small _ _ fun Ω _ _ p => derivedArrow_comp_congr (Category.comp_id p) rfl ?_
    have := finite_geometric_fiber_of_isFinite c p
    have := Fintype.ofFinite {x : Sp Ω ⟶ X // x ≫ c = p}
    rw [(isTraceArrow_trSh c h').cst_comp_trace_eq_sum_fiber p, cst_comp_naturality a p _ (Category.comp_id p), (isTraceArrow_trSh c h).trace_stalk_eq_sum_fibre p,
      derivedArrow_comp_sum, hι]
    exact Finset.sum_congr rfl fun j _ => cst_comp_naturality a j.1 _ j.2
  obtain ⟨w, hw⟩ := exists_counitArrow_act_eq c i x
  apply (extCohomologyEquiv Y N i).injective
  rw [extCohomologyEquiv_map, extCohomologyEquiv_tr c i x w hw, extCohomologyEquiv_tr c i _ (ι.act w i)
    (by rw [act_act_degree_zero _ _ _ (Category.comp_id c), hι, extCohomologyEquiv_map, ← hw, act_act_degree_zero _ _ _ (Category.id_comp c)]),
    act_act_degree_zero _ _ _ (Category.id_comp _), act_act_degree_zero _ _ _ (Category.id_comp _), key]
theorem ConstantSheafCohomology.pull_tr {κ : Type} [Field κ] [IsAlgClosed κ] {Y' : SmallScheme₂} (y' : Y' ⟶ Sp κ) [LocallyOfFiniteType y']
    (c : X ⟶ Y) [IsFinite c] (h : ∃ τ, IsTrSh c M τ) (b : Y' ⟶ Y) (I : Type) [Fintype I] (a : I → (Y' ⟶ X))
    (ha : ∀ j, a j ≫ c = b)
    (hp : ∀ (p : Sp κ ⟶ Y') (x : Sp κ ⟶ X), p ≫ y' = 𝟙 _ → x ≫ c = p ≫ b → ∃! j, p ≫ a j = x) (i : ℕ) :
    ConstantSheafCohomology.pull b M i ∘ₗ ConstantSheafCohomology.tr c M i = ∑ j, ConstantSheafCohomology.pull (a j) M i := by
  have key : (DerivedArrowOver.cst b M).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c M))) b 0 =
      ∑ j, (DerivedArrowOver.cst (a j) M).comp (counitArrow c _) b 0 (ha j) := by
    refine ext_closed y' _ _ fun p hs => ?_
    have e : ∀ j, (p ≫ a j) ≫ c = p ≫ b := fun j => by rw [Category.assoc, ha]
    rw [← derivedArrow_comp_assoc_degree_zero _ _ _ rfl (Category.comp_id b) (Category.comp_id _), DerivedArrowOver.cst_comp _ rfl,
      isTraceArrow_trSh c h κ (p ≫ b) I (fun j => p ≫ a j) e (fun x hx => hp p x hs hx), derivedArrow_comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← derivedArrow_comp_assoc_degree_zero _ _ _ rfl (ha j) (e j), DerivedArrowOver.cst_comp _ rfl]
  refine LinearMap.ext fun x => (extCohomologyEquiv Y' M i).injective ?_
  obtain ⟨w, hw⟩ := exists_counitArrow_act_eq c i x
  rw [LinearMap.comp_apply, extCohomologyEquiv_pull, extCohomologyEquiv_tr c i x w hw, act_act_degree_zero _ _ _ (Category.comp_id b), key,
    derivedArrow_sum_act _ _ _ (zero_add _), LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extCohomologyEquiv_pull, ← hw, act_act_degree_zero _ _ _ (ha j)]
theorem ConstantSheafCohomology.tr_pull {κ : Type} [Field κ] [IsAlgClosed κ] (y : Y ⟶ Sp κ) [LocallyOfFiniteType y] (c : X ⟶ Y)
    [IsFinite c] (h : ∃ τ, IsTrSh c M τ) (m : ℕ)
    (hp : ∀ p : Sp κ ⟶ Y, p ≫ y = 𝟙 _ → Nat.card {x : Sp κ ⟶ X // x ≫ c = p} = m) (i : ℕ) :
    ConstantSheafCohomology.tr c M i ∘ₗ ConstantSheafCohomology.pull c M i = (m : Λ) • LinearMap.id := by
  obtain ⟨η, hη⟩ := (counitArrow_isPush c ((cst Λ X).obj M) 0 0 (add_zero 0) _).2 (DerivedArrowOver.cst c M)
  dsimp only at hη
  have key : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c M))).comp η (𝟙 Y) 0 = (m : Λ) • DerivedArrowOver.id _ := by
    refine ext_closed y _ _ fun p hs => derivedArrow_comp_congr (Category.comp_id p) rfl ?_
    have := finite_geometric_fiber_of_isFinite c p
    have := Fintype.ofFinite {x : Sp κ ⟶ X // x ≫ c = p}
    rw [(isTraceArrow_trSh c h).cst_comp_trace_eq_sum_fiber p, hη, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id,
      Finset.sum_congr rfl fun j _ => DerivedArrowOver.cst_comp M j.2, Finset.sum_const, Finset.card_univ, ← hp p hs,
      Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  refine LinearMap.ext fun x => (extCohomologyEquiv Y M i).injective ?_
  rw [LinearMap.comp_apply, extCohomologyEquiv_tr c i _ (η.act (extCohomologyEquiv Y M i x) i)
    (by rw [act_act_degree_zero _ _ _ (Category.comp_id c), hη, extCohomologyEquiv_pull]),
    act_act_degree_zero _ _ _ (Category.id_comp _), key, DerivedArrowOver.smul_act _ _ _ (zero_add _), DerivedArrowOver.act_id_map _ _ (zero_add _),
    DerivedArrowOver.id_comp, LinearMap.smul_apply, map_smul]
  rfl
end EtaleCohomologyTheory
end
end
