import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.ProductValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.HallTypes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Tests.Limit Cardinal ZeroObject
open FormsAsCovers.Bound.Flat (Values)
open Transport.Frame (points length_points_obj erank_points)
open scoped NNReal ENNReal

section
variable {C D G : Type*} [Category C] [Category D] {X Y Z X' Y' : C} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} {c : G → (Z ⟶ Z)}

variable (a b) in
def Conj : Prop := ∃ e : X ≅ Y, ∀ g, a g ≫ e.hom = e.hom ≫ b g

theorem Conj.symm : Conj a b → Conj b a := fun ⟨e, h⟩ => ⟨e.symm, fun g => e.comp_inv_eq.2 (by simp [h])⟩
theorem Conj.trans : Conj a b → Conj b c → Conj a c := fun ⟨e, h⟩ ⟨f, k⟩ => ⟨e ≪≫ f, by simp [reassoc_of% h, k]⟩
theorem Conj.map (F : C ⥤ D) : Conj a b → Conj (F.map <| a ·) (F.map <| b ·) := fun ⟨e, h⟩ => ⟨F.mapIso e, fun g => by simpa using F.congr_map (h g)⟩

theorem Conj.split (r : Retract X X') (s : Retract Y Y') (o : G) (u : a o = 𝟙 X) (v : b o = 𝟙 Y) : Conj (r.r ≫ a · ≫ r.i) (s.r ≫ b · ≫ s.i) → Conj a b := by
  rintro ⟨e, h⟩
  have k : r.r ≫ r.i ≫ e.hom = e.hom ≫ s.r ≫ s.i := by simpa [u, v] using h o
  exact ⟨⟨r.i ≫ e.hom ≫ s.r, s.i ≫ e.inv ≫ r.r, by simp [← reassoc_of% k], by simp [reassoc_of% k]⟩, fun g => by simpa using r.i ≫= h g =≫ s.r⟩

end

variable {V U T : Values} {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P]

abbrev pts (V : Values) : Spaces V.R ⥤ ModuleCat.{0} V.R := (isFinite V.R).ι ⋙ points V.R

open FormsAsCovers.Near.Inverse in
theorem exists_card (V : Values) : ∃ κ : Cardinal.{0}, ∀ X, #((pts V).obj X) ≤ κ := by
  obtain ⟨κ, u⟩ := bddAbove_of_small (s := .range fun N : Submodule V.R (Cover V.R) => #((points V.R).obj ((toQuot _).obj (.of V.R (_ ⧸ N)))))
  refine ⟨κ, fun ⟨X, fin⟩ => ?_⟩
  obtain ⟨M, rfl⟩ := toQuot_surjective X
  obtain ⟨p, z⟩ := exists_dense M (serreQuotientLength_obj.symm.trans_ne fin)
  let i : ModuleCat.of V.R (_ ⧸ p.hom.ker) ⟶ M := ModuleCat.ofHom (p.hom.ker.liftQ p.hom le_rfl)
  have : Mono i := (ModuleCat.mono_iff_ker_eq_bot _).2 (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  have := (ObjectProperty.SerreClassLocalization.epi_map_iff (toQuot _) (BigLength.null _) p).2 z
  have : Epi ((toQuot _).map i) := epi_of_epi_fac (h := (toQuot _).map p) ((toQuot _).map_comp (ModuleCat.ofHom p.hom.ker.mkQ) i).symm
  have := isIso_of_mono_of_epi ((toQuot _).map i)
  exact (mk_congr ((points _).mapIso (asIso ((toQuot _).map i))).toLinearEquiv.toEquiv).ge.trans (u ⟨_, rfl⟩)

variable (V U) in
structure Carry : Type 1 where
  Φ : ModuleCat.{0} V.R ⥤ ModuleCat.{0} U.R
  [additive : Φ.Additive]
  exact {X : ShortComplex _} : X.Exact → (X.map Φ).Exact
  c : ℝ≥0
  κ : Cardinal.{0}
  large (X : Spaces V.R) : #((pts V).obj X) ≤ κ
  sees {M : ModuleCat.{0} V.R} : #M ≤ κ → elen M ≠ ∞ → elen (Φ.obj M) = c * elen M

namespace Carry
attribute [instance] additive
variable (F : Carry V U) {X Y : Spaces V.R}

instance : F.Φ.PreservesHomology := F.Φ.preservesHomology_of_map_exact fun _ => F.exact
instance : PreservesFiniteLimits F.Φ := F.Φ.preservesFiniteLimits_of_preservesHomology
instance : PreservesFiniteColimits F.Φ := F.Φ.preservesFiniteColimits_of_preservesHomology

variable (V U) in
def zero : Carry V U where
  Φ := ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  additive := ⟨by simp⟩
  exact _ := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
  c := 0
  κ := _
  large := (exists_card V).choose_spec
  sees _ _ := (elength_zero (isZero_zero _)).trans (by simp)

theorem erank_map (f : X ⟶ Y) : erank (F.Φ.map ((pts V).map f)) = .ofReal (F.c * rank f) := by
  have e : elen (ModuleCat.of V.R ((pts V).map f).hom.range) = _ := erank_points f
  refine (objectLength_congr ((ModuleCat.imageIsoRange _).symm ≪≫ PreservesImage.iso F.Φ _ ≪≫ F.Φ.mapIso (ModuleCat.imageIsoRange _))).trans ?_
  rw [F.sees ((mk_subtype_le _).trans (F.large Y)) (e.trans_ne ENNReal.ofReal_ne_top), e, ENNReal.ofReal_mul F.c.coe_nonneg]; simp

theorem extendedLength_obj (X) : elen (F.Φ.obj ((pts V).obj X)) = .ofReal (F.c * len X) := by
  have := F.erank_map (𝟙 X)
  rwa [(pts V).map_id, F.Φ.map_id, imageLength_of_epi, rank_id] at this

def J : Spaces V.R ⥤ Spaces U.R := (isFinite _).lift (pts V ⋙ F.Φ ⋙ toQuot _) fun X => (serreQuotientLength_obj.trans (F.extendedLength_obj X)).trans_ne ENNReal.ofReal_ne_top

instance : F.J.Additive := ⟨ObjectProperty.hom_ext _ (pts V ⋙ F.Φ ⋙ toQuot _).map_add⟩

theorem rank_J (f : X ⟶ Y) : rank (F.J.map f) = F.c * rank f := by
  rw [Language.Thick.rank_eq_erank (F.J.map f) (F.Φ.map ((pts V).map f)) (.refl _), erank_map, ENNReal.toReal_ofReal (mul_nonneg F.c.coe_nonneg (rank_nonneg f))]

instance : Scales F.J F.c := ⟨fun X => by simpa using F.rank_J (𝟙 X)⟩

instance : F.J.PreservesHomology := F.J.preservesHomology_of_map_exact fun T t => by
  simp only [exact_iff_len, ShortComplex.map, rank_J, len_obj F.J] at t ⊢; simp only [← mul_add, t]

instance : PreservesFiniteLimits F.J := F.J.preservesFiniteLimits_of_preservesHomology
instance : PreservesFiniteColimits F.J := F.J.preservesFiniteColimits_of_preservesHomology

theorem exists_comp : ∃ κ, ∀ {T} (G : Carry U T), ∃ H : Carry V T, κ ≤ G.κ → H.c = G.c * F.c ∧ H.κ = F.κ ∧ H.Φ = F.Φ ⋙ G.Φ := by
  obtain ⟨ι, X, h⟩ := exists_models V.R F.κ
  obtain ⟨κ, u⟩ := bddAbove_of_small (s := .range fun i => #(F.Φ.obj (X i)))
  refine ⟨κ, fun G => (em (κ ≤ G.κ)).symm.elim (fun n => ⟨zero .., (absurd · n)⟩) fun l =>
    ⟨⟨F.Φ ⋙ G.Φ, (G.exact <| F.exact ·), _, _, F.large, fun {M} s f => ?_⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  obtain ⟨i, ⟨e⟩⟩ := h M s
  rw [mul_comm G.c, ENNReal.coe_mul, mul_right_comm, mul_comm, ← F.sees s f]
  exact G.sees ((mk_congr (F.Φ.mapIso e).toLinearEquiv.toEquiv).ge.trans ((u ⟨i, rfl⟩).trans l)) (by rw [F.sees s f]; finiteness)

end Carry

theorem exists_pair {V : Bool → Values} (c : Bool → ℝ≥0) (F : ∀ k, P ⥤ ModuleCat.{0} (V k).R) (add : ∀ k, (F k).Additive) (X : P) (κ : Cardinal.{0})
    (same : ∀ {A B} (f : A ⟶ B), ∃ x ≠ ∞, ∀ k, c k * erank ((F k).map f) = x) : ∃ (U : _) (G : ∀ k, Carry (V k) U), (∀ k, (G k).c = c k ∧ κ ≤ (G k).κ) ∧
      Conj (fun f : X ⟶ X => (G true).Φ.map ((F true).map f)) fun f => (G false).Φ.map ((F false).map f) := by
  let K k : ModuleCat.{0} (V k).R ⥤ Fam fun _ : Unit => (V k).R := ⟨fun M _ => M, fun f _ => f, fun _ => rfl, fun _ _ => rfl⟩
  have _ k : (K k).Additive := ⟨rfl⟩
  choose m large using exists_card
  obtain ⟨S, _, _, _, Φ, _, _, p, e, n⟩ := exists_lims (U := pure ()) (R := fun k _ => (V k).R) (c := fun k _ => c k) (fun k => F k ⋙ K k) (fun _ : Unit => X)
    (fun f => (same f).imp fun _ => .imp_right fun h k => tendsto_const_nhds.congr fun _ => (h k).symm) fun k => (eventually_ge_atTop (κ ⊔ m (V k))).comap Lim.κ
  choose κ' t l using p
  exact ⟨⟨S⟩, fun k => ⟨K k ⋙ Φ k, fun {T} h => (exact_of_ev _ (T := T.map (K k)) fun _ => h).map (Φ k), c k, κ' k, fun X => (large _ X).trans (le_sup_right.trans (l k)),
    fun {M} s f => tendsto_nhds_unique (@t k ((K k).obj M) (c k * elen M) (fun _ => s) (by finiteness) (.of_forall fun _ => le_rfl)) tendsto_const_nhds⟩,
    fun k => ⟨rfl, le_sup_left.trans (l k)⟩, e (), n () ()⟩

theorem erank_biprod {A B C D : ModuleCat.{0} V.R} (f : A ⟶ B) (g : C ⟶ D) : erank (biprod.map f g) = erank f + erank g := by
  rw [show biprod.map f g = biprod.map (factorThruImage f) (factorThruImage g) ≫ biprod.map (image.ι f) (image.ι g) by apply biprod.hom_ext <;> simp,
    imageLength_comp_mono, imageLength_of_epi]
  exact (elength_add _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact).trans
    (congrArg₂ _ (objectLength_congr (ModuleCat.imageIsoRange f)) (objectLength_congr (ModuleCat.imageIsoRange g)))

theorem exists_self (F : Bool → P ⥤ ModuleCat.{0} V.R) (add : ∀ k, (F k).Additive) (X : P) (κ : Cardinal.{0})
    (same : ∀ {A B} (f : A ⟶ B), ∃ x ≠ ∞, ∀ k, erank ((F k).map f) = x) : ∃ (U : _) (G : Carry V U), G.c = 1 ∧ κ ≤ G.κ ∧
      Conj (fun f : X ⟶ X => G.Φ.map ((F true).map f)) fun f => G.Φ.map ((F false).map f) := by
  have : HasFiniteBiproducts (Discrete Bool ⥤ P) := .of_hasFiniteProducts
  let E k : (Discrete Bool ⥤ P) ⥤ ModuleCat.{0} V.R := ⟨fun Z => (F true).obj (Z.obj ⟨true⟩) ⊞ (F k).obj (Z.obj ⟨false⟩),
    fun f => biprod.map ((F _).map (f.app _)) ((F k).map (f.app _)), fun _ => by apply biprod.hom_ext <;> simp, fun _ _ => by apply biprod.hom_ext <;> simp⟩
  obtain ⟨U, G, l, e, h⟩ := exists_pair (V := fun _ => V) 1 E (fun k => ⟨by intros; apply biprod.hom_ext <;> simp [E]⟩) ((Functor.const _).obj X) κ fun f => by
    obtain ⟨⟨x, _, a⟩, y, _, b⟩ := And.intro (same (f.app ⟨true⟩)) (same (f.app ⟨false⟩))
    exact ⟨x + y, by finiteness, fun k => by rw [← a true, ← b k, ← erank_biprod]; exact one_mul _⟩
  replace h (f g : X ⟶ X) : (G true).Φ.map (biprod.map ((F true).map f) ((F true).map g)) ≫ e.hom = e.hom ≫ (G false).Φ.map (biprod.map ((F true).map f) ((F false).map g)) :=
    h (Discrete.natTrans (cond ·.as f g))
  let a k : Retract _ ((F true).obj X ⊞ (F k).obj X) := ⟨biprod.inl, biprod.fst, by simp⟩
  let b k : Retract _ ((F true).obj X ⊞ (F k).obj X) := ⟨biprod.inr, biprod.snd, by simp⟩
  exact ⟨U, G false, (l _).1, (l _).2, .trans (b := fun f => (G true).Φ.map ((F true).map f))
    (.symm <| .split ((a true).map _) ((a false).map _) (𝟙 X) (by simp) (by simp) ⟨e, fun f => by simpa [a, biprod.map_eq] using h f 0⟩)
    (.split ((b true).map _) ((b false).map _) (𝟙 X) (by simp) (by simp) ⟨e, fun f => by simpa [b, biprod.map_eq] using h 0 f⟩)⟩

structure LimitModel : Type 1 where
  U : Values
  carry (s : Values × ℝ≥0) : Carry s.1 U

structure Twin : Type 2 where
  {P : Type 1}
  [category : Category.{0} P]
  [preadditive : Preadditive P]
  [sums : HasFiniteBiproducts P]
  s : Bool → Values × ℝ≥0
  F (k : Bool) : P ⥤ Spaces (s k).1.R
  additive (k : Bool) : (F k).Additive
  X : P
  same {A B : P} (f : A ⟶ B) : ∃ x, ∀ k, (s k).2 * rank ((F k).map f) = x

attribute [instance] Twin.category Twin.preadditive Twin.sums Twin.additive

def Twin.Holds (t : Twin) (Φ : ∀ k, ModuleCat.{0} (t.s k).1.R ⥤ ModuleCat.{0} U.R) : Prop :=
  Conj (fun f : t.X ⟶ t.X => (t.F true ⋙ pts _ ⋙ Φ true).map f) (t.F false ⋙ pts _ ⋙ Φ false).map

theorem exists_limitModel (T : Finset Twin) (S : Finset (Values × ℝ≥0)) (κ : Cardinal.{0}) :
    ∃ W : LimitModel, (∀ s ∈ S, (W.carry s).c = s.2 ∧ κ ≤ (W.carry s).κ) ∧ ∀ t ∈ T, t.Holds fun k => (W.carry (t.s k)).Φ := by
  classical
  have comp (W : LimitModel) (S : Finset (Values × ℝ≥0)) : ∃ κ, ∀ {U} (G : Carry W.U U), G.c = 1 → κ ≤ G.κ → ∃ H : ∀ s : Values × ℝ≥0, Carry s.1 U,
      ∀ s ∈ S, (H s).c = (W.carry s).c ∧ (H s).κ = (W.carry s).κ ∧ (H s).Φ = (W.carry s).Φ ⋙ G.Φ := by
    choose κ H h using fun s => (W.carry s).exists_comp
    exact ⟨S.sup κ, fun G o l => ⟨(H · G), fun s m => by simpa [o] using h s G ((Finset.le_sup m).trans l)⟩⟩
  induction T using Finset.induction generalizing S with
  | empty =>
    induction S using Finset.induction with
    | empty => exact ⟨⟨@Values.mk ℚ _ _ ⟨fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩, fun _ => .zero ..⟩, by simp, by simp⟩
    | insert s S n ih =>
      obtain ⟨W, w, -⟩ := ih
      obtain ⟨μ, h⟩ := comp W S
      obtain ⟨U, G, l, -⟩ := exists_pair (V := (cond · W.U s.1)) (cond · 1 s.2) (fun _ => (Carry.zero W.U _).Φ) inferInstance 0 (κ ⊔ μ)
        fun _ => ⟨0, by simp [Carry.zero]⟩
      obtain ⟨H, h⟩ := h (G true) (l _).1 (le_sup_right.trans (l _).2)
      refine ⟨⟨U, Function.update H s (G false)⟩, (Finset.forall_mem_insert ..).2 ⟨?_, fun a m => ?_⟩, by simp⟩
      · simp only [Function.update_self]; exact (l false).imp_right le_sup_left.trans
      · simpa [ne_of_mem_of_not_mem m n, h a m] using w a m
  | insert t T _ ih =>
    let S' := S ∪ ((insert t T) ×ˢ Finset.univ).image fun x => x.1.s x.2
    have mem {a} (m : a ∈ insert t T) (k) : a.s k ∈ S' := Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, k), by simpa using m, rfl⟩)
    obtain ⟨W, w, old⟩ := ih S'
    obtain ⟨μ, h⟩ := comp W S'
    obtain ⟨U, G, o, l, new⟩ := exists_self (fun k => t.F k ⋙ pts _ ⋙ (W.carry (t.s k)).Φ) inferInstance t.X μ fun f => let ⟨x, e⟩ := t.same f
      ⟨.ofReal x, by simp, fun k => (Carry.erank_map ..).trans (by rw [(w _ (mem (by simp) k)).1, e])⟩
    obtain ⟨H, h⟩ := h G o l
    refine ⟨⟨U, H⟩, fun s m => have m : s ∈ S' := Finset.mem_union_left _ m; by simpa [h s m] using w s m, fun a m => ?_⟩
    rw [show (fun k => (H (a.s k)).Φ) = _ from funext fun k => (h _ (mem m k)).2.2]
    obtain rfl | m := Finset.mem_insert.1 m
    exacts [new, Conj.map G.Φ (old a m)]

instance : (atTop : Filter (Finset Twin × Finset (Values × ℝ≥0) × Cardinal.{0})).NeBot := by classical infer_instance

def valueSystemUltrafilter : Ultrafilter LimitModel := (Ultrafilter.of atTop).map fun x : Finset Twin × Finset (Values × ℝ≥0) × Cardinal.{0} => (exists_limitModel x.1 x.2.1 x.2.2).choose

theorem eventually_sees (V c) (κ : Cardinal.{0} := 0) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, (W.carry (V, c)).c = c ∧ κ ≤ (W.carry (V, c)).κ :=
  Ultrafilter.of_le atTop <| (eventually_ge_atTop ((∅ : Finset Twin), ({(V, c)} : Finset _), κ)).mono fun x l =>
    ((exists_limitModel x.1 x.2.1 x.2.2).choose_spec.1 (V, c) (l.2.1 (by simp))).imp_right l.2.2.trans

abbrev LimitModel.J (W : LimitModel) (V : Values) (c : ℝ≥0) : Spaces V.R ⥤ Spaces W.U.R := (W.carry (V, c)).J

theorem Twin.eventually (t : Twin) : ∀ᶠ W : LimitModel in valueSystemUltrafilter,
    Conj (fun f : t.X ⟶ t.X => (W.carry (t.s true)).J.map ((t.F true).map f)) fun f => (W.carry (t.s false)).J.map ((t.F false).map f) :=
  Ultrafilter.of_le atTop <| (eventually_ge_atTop (({t} : Finset Twin), (∅ : Finset (Values × ℝ≥0)), (0 : Cardinal.{0}))).mono fun x l =>
    let ⟨e, h⟩ := Conj.map (toQuot _) ((exists_limitModel x.1 x.2.1 x.2.2).choose_spec.2 t (l.1 (by simp)))
    ⟨ObjectProperty.isoMk _ e, fun f => ObjectProperty.hom_ext _ (h f)⟩

attribute [irreducible] valueSystemUltrafilter Carry.J

theorem eventually_twin {s s' : ℝ≥0} (F : P ⥤ Spaces V.R) (F' : P ⥤ Spaces U.R) (a : F.Additive) (a' : F'.Additive) (X : P)
    (same : ∀ {A B} (f : A ⟶ B), s * rank (F.map f) = s' * rank (F'.map f)) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, Conj (fun f : X ⟶ X => (W.J V s).map (F.map f)) fun f => (W.J U s').map (F'.map f) :=
  Twin.eventually ⟨Bool.rec (U, s') (V, s), Bool.rec F' F, Bool.rec a' a, X, fun f => ⟨s' * rank (F'.map f), Bool.rec rfl (same f)⟩⟩

end FormsAsCovers.Summit.Far.Lift.Worlds
