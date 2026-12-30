import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.SylvesterRule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RelatedWords

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Hall
open FormsAsCovers.Bound.Flat (Values)
open Words (System typeOf Layout)
open Words.Ops (stable_int)
open scoped NNReal ModuleCat.Algebra

variable {C D : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D] {A B G K : Type} [Fintype K] {V : Values}
  {T : Set (FreeRing G)} {γ δ : ℝ} {t t' : System G → ℝ} {L : Layout G A B}

section
variable {U X X' : C} {p : U ⟶ X} {p' : U ⟶ X'} {ω : G → (X ⟶ X)} {ω' : G → (X' ⟶ X')} (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

variable (T γ p p' ω ω') in
structure IsBond : Prop where
  left : isoError p ≤ γ
  right : isoError p' ≤ γ
  leak : ∀ y ∈ T, imageInvarianceDefectLeak p p' (act (poly ω) y) (act (poly ω') y) ≤ γ

variable (T γ t t') in
def AreLinkedTypes : Prop := ∃ (D : Big.{1}) (U X X' : D.V) (p : U ⟶ X) (p' : U ⟶ X') (ω ω' : _), IsBond T γ p p' ω ω' ∧ typeOf ω = t ∧ typeOf ω' = t'

theorem imageInvarianceDefectLeak_map (e e') : imageInvarianceDefectLeak (F.map p) (F.map p') (F.map e) (F.map e') = rank (F.map (biprod.lift (p ≫ e) (p' ≫ e') ≫ cokernel.π (biprod.lift p p'))) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  refine rank_congr (.refl _) (cokernel.mapIso _ _ (.refl _) (F.mapBiprod X X').symm ((biprod.lift_mapBiprod ..).trans (Category.id_comp _).symm) ≪≫
    (PreservesCokernel.iso F _).symm) ?_
  simp [← biprod.lift_mapBiprod F X X' (p ≫ e)]

theorem imageInvarianceDefectLeak_le {W e e'} (k l : W ⟶ U) (a : k ≫ p ≫ e = l ≫ p) (b : k ≫ p' ≫ e' = l ≫ p') : imageInvarianceDefectLeak p p' e e' ≤ len U - rank k :=
  have z : k ≫ biprod.lift (p ≫ e) (p' ≫ e') = l ≫ biprod.lift p p' := by ext <;> simpa
  le_sub_iff_add_le'.2 (rank_add_rank_le (by simp [reassoc_of% z]))

omit [PreservesFiniteColimits F] in
theorem act_map (y) : act (poly (F.map <| ω ·)) y = F.map (act (poly ω) y) := by rw [poly_map, act_mapAction]

theorem IsBond.map (h : IsBond T γ p p' ω ω') (e : ∀ ⦃X Y⦄ (f : X ⟶ Y), rank (F.map f) = rank f) : IsBond T γ (F.map p) (F.map p') (F.map <| ω ·) (F.map <| ω' ·) :=
  have l (X) : len (F.obj X) = len X := by simpa using e (𝟙 X)
  ⟨by simpa only [isoError_eq, l, e] using h.1, by simpa only [isoError_eq, l, e] using h.2, fun y m => by rw [act_map, act_map, imageInvarianceDefectLeak_map, e]; exact h.3 y m⟩

end

theorem AreLinkedTypes.limit {τ τ' : LimitModel → System G → ℝ} (h : ∀ᶠ W in valueSystemUltrafilter, AreLinkedTypes T γ (τ W) (τ' W)) (a : ∀ p, Tendsto (τ · p) valueSystemUltrafilter (𝓝 (t p)))
    (a' : ∀ p, Tendsto (τ' · p) valueSystemUltrafilter (𝓝 (t' p))) : AreLinkedTypes T γ t t' := by
  choose ρ good fix using show ∀ W, ∃ W', AreLinkedTypes T γ (τ W') (τ' W') ∧ (AreLinkedTypes T γ (τ W) (τ' W) → W' = W) from fun W =>
    (em _).elim (⟨W, ·, fun _ => rfl⟩) fun n => h.exists.imp fun _ => (⟨·, (absurd · n)⟩)
  choose D U X X' p p' ω ω' b e e' using good
  replace a (q) : Tendsto (fun W => typeOf (ω W) q) valueSystemUltrafilter (𝓝 (t q)) := (a q).congr' (h.mono fun W k => by simp only [e, fix W k])
  replace a' (q) : Tendsto (fun W => typeOf (ω' W) q) valueSystemUltrafilter (𝓝 (t' q)) := (a' q).congr' (h.mono fun W k => by simp only [e', fix W k])
  let E := BddFamily valueSystemUltrafilter fun W => (D W).V
  let Y : E := ⟨X, isBdd_of_tendsto (by simpa only [typeOf_one] using a (.image 1))⟩
  let Y' : E := ⟨X', isBdd_of_tendsto (by simpa only [typeOf_one] using a' (.image 1))⟩
  let Z : E := ⟨U, let ⟨c, l⟩ := Y.2; ⟨γ + c, l.mono fun W l => (sub_le_iff_le_add.1 (le_of_abs_le ((abs_len_sub_le (p W)).trans (b W).1))).trans (add_le_add le_rfl l)⟩⟩
  have error {X Y : E} (f : X ⟶ Y) (l : ∀ W, isoError (f.hom W) ≤ γ) : isoError f ≤ γ := by
    simp only [isoError_eq] at l ⊢
    exact le_of_tendsto' (((BddFamily.tendsto_len X).add (BddFamily.tendsto_len Y)).sub ((BddFamily.tendsto_rank f).const_mul 2)) l
  have type {X : E} (ω : G → (X ⟶ X)) {t : _ → ℝ} (a : ∀ q, Tendsto (fun W => typeOf (fun g => (BddFamily.eval valueSystemUltrafilter (D · |>.V) W).map (ω g)) q) valueSystemUltrafilter (𝓝 (t q))) :
      typeOf ((NullSerreQuotient.Q E).map <| ω ·) = t := funext fun q => by
    have b := (a q).congr fun W => congrFun (typeOf_comap (BddFamily.eval valueSystemUltrafilter (D · |>.V) W) ω) q
    have c {X Y : E} (f : X ⟶ Y) := BddFamily.tendsto_rank f
    rw [typeOf_comap]; simp only [typeBy, NullSerreQuotient.rank_map] at b ⊢
    exact tendsto_nhds_unique ((c _).sub (c _)) b
  let x (g) : Y ⟶ Y := BddFamily.homMk (ω · g)
  let x' (g) : Y' ⟶ Y' := BddFamily.homMk (ω' · g)
  have k : IsBond (U := Z) T γ (BddFamily.homMk p) (BddFamily.homMk p') x x' := ⟨error _ (b · |>.1), error _ (b · |>.2), fun y m =>
    le_of_tendsto' (BddFamily.tendsto_rank _) fun W => (imageInvarianceDefectLeak_map (BddFamily.eval valueSystemUltrafilter (D · |>.V) W) ..).ge.trans (by rw [← act_map, ← act_map]; exact (b W).3 y m)⟩
  exact ⟨.of (NullSerreQuotient E), _, _, _, _, _, _, _, k.map (NullSerreQuotient.Q E) fun _ _ => NullSerreQuotient.rank_map, type x a, type x' a'⟩

theorem AreLinkedTypes.sum {t t' : K → System G → ℝ} (h : ∀ k, AreLinkedTypes T γ (t k) (t' k)) : AreLinkedTypes T (Fintype.card K * γ) (∑ k, t k) (∑ k, t' k) := by
  choose D U X X' p p' ω ω' b e e' using h
  have le {f : K → ℝ} (l : ∀ k, f k ≤ γ) : ∑ k, f k ≤ Fintype.card K * γ := (Finset.sum_le_sum fun k _ => l k).trans (by simp)
  have error {X Y : ∀ k, (D k).V} (f : X ⟶ Y) : isoError f = ∑ k, isoError (f k) := by
    simp [isoError_eq, PiCat.len_eq, PiCat.rank_eq, Finset.mul_sum, Finset.sum_add_distrib]
  exact ⟨.of (∀ k, (D k).V), U, X, X', p, p', fun g => (ω · g), fun g => (ω' · g), ⟨(error _).trans_le (le (b · |>.1)), (error _).trans_le (le (b · |>.2)), fun y m =>
    (PiCat.rank_eq _).trans_le (le fun k => (imageInvarianceDefectLeak_map (Pi.eval (D · |>.V) k) ..).ge.trans (by rw [← act_map, ← act_map]; exact (b k).3 y m))⟩,
    (typeOf_pi _).trans (by simp only [e]), (typeOf_pi _).trans (by simp only [e'])⟩

theorem dim_out {P Q : FormsAsCovers.Bound.Flat.Mod ℤ V} (f : P.M →ₗ[V.R] Q.M) (Γ) : Q.dim (f.range ⊔ Γ) + P.dim (Γ.comap f) = Q.dim Γ + P.len := by
  have a := P.dim_map f ⊤; have b := P.dim_map f (Γ.comap f)
  rw [Submodule.map_comap_eq, inf_eq_right.2 (LinearMap.ker_le_comap f)] at b
  simp at a; linarith [Q.dim_sup f.range Γ]

theorem AreLinkedTypes.tied {V'} {P : Words.Ops G V} {P' : Words.Ops G V'} (h : AreLinkedTypes T γ P.type P'.type) (v : L.Valid P) (v' : L.Valid P') : L.Tied T γ P.type P'.type := by
  obtain ⟨D, U, X, X', p, p', ω, ω', b, e, e'⟩ := h
  choose W k l x x' le using fun y => exists_keep p p' (act (poly ω) y) (act (poly ω') y)
  let Z : Bool ⊕ Option (FreeRing G) → D.V := Sum.elim (cond · X X') (·.elim U W)
  obtain ⟨R, h, all, same, -, type⟩ := Words.exists_copy_with_same_types (X := Z) (J := Bool × Option (G ⊕ FreeRing G)) fun
    | (true, none) => ⟨.inr none, .inl true, p⟩ | (true, some (.inl g)) => ⟨.inl true, .inl true, ω g⟩ | (true, some (.inr y)) => ⟨.inr (some y), .inr none, k y⟩
    | (false, none) => ⟨.inr none, .inl false, p'⟩ | (false, some (.inl g)) => ⟨.inl false, .inl false, ω' g⟩ | (false, some (.inr y)) => ⟨.inr (some y), .inr none, l y⟩
  have side {V i} {P : Words.Ops G V} {ω : G → (Z i ⟶ Z i)} (v : L.Valid P) (e : typeOf ω = P.type) (a : ∀ g, ∃ u, h.Rel (ω g) u) :
      ∃ u, L.Valid ⟨h.obj i, u⟩ ∧ Words.Ops.type ⟨_, u⟩ = P.type ∧ ∀ y, h.Rel (act (poly ω) y) (Words.Ops.act ⟨_, u⟩ y) := by
    choose u a using a
    refine ⟨u, v.like (r := 1) ⟨by simp [type a, e], fun y z => same (h.act a y) ?_⟩, (type a).trans e, h.act a⟩
    rw [rank_eq_zero_iff.1 ((typeOf_image ω y).symm.trans (by rw [e, P.type_image, z]; simp))]; exact h.zero i i
  obtain ⟨u, v, e, a⟩ := side (i := .inl true) v e fun g => all (true, some (.inl g))
  obtain ⟨u', v', e', a'⟩ := side (i := .inl false) v' e' fun g => all (false, some (.inl g))
  obtain ⟨f, r⟩ : ∃ f, h.Rel (i := .inr none) (j := .inl true) p f := all (true, none)
  obtain ⟨f', r'⟩ : ∃ f, h.Rel (i := .inr none) (j := .inl false) p' f := all (false, none)
  let Y := Words.Ops.prod ⟨_, u⟩ ⟨_, u'⟩
  let g : _ →ₗ[R.R] Y.M := f.prod f'
  have size (i) : (h.obj i).len = len (Z i) := by simpa [Module.End.one_eq_id] using h.rank (h.id i)
  have near {i} {p : Z (.inr none) ⟶ Z i} (π : Y.M →ₗ[R.R] (h.obj i).M) (r : h.Rel p (π ∘ₗ g)) (l : isoError p ≤ γ) :
      Y.space.dim (g.range ⊓ π.ker) ≤ γ ∧ (h.obj i).len ≤ (h.obj i).dim (g.range.map π) + γ := by
    have a := (h.obj _).dim_map g ⊤; have b := h.rank r
    simp [size, LinearMap.range_comp, isoError_eq] at a b l ⊢
    constructor <;> linarith [Y.space.dim_map π g.range, rank_le_src p, rank_le_tgt p, (h.obj _).dim_nonneg g.ker]
  obtain ⟨⟨i, j⟩, i', j'⟩ := And.intro (near (i := .inl true) (.fst ..) r b.1) (near (i := .inl false) (.snd ..) r' b.2)
  refine ⟨R, _, _, g.range, v, v', e, e', ⟨i, i'⟩, ⟨j, j'⟩, fun y m => ?_⟩
  obtain ⟨c, s⟩ : ∃ f, h.Rel (i := .inr (some y)) (j := .inr none) (k y) f := all (true, some (.inr y))
  obtain ⟨d, s'⟩ : ∃ f, h.Rel (i := .inr (some y)) (j := .inr none) (l y) f := all (false, some (.inr y))
  have one := same (x y ▸ h.comp s (h.comp r (a y))) (h.comp s' r)
  have two := same (x' y ▸ h.comp s (h.comp r' (a' y))) (h.comp s' r')
  have sub : c.range ≤ g.range.comap (Y.act y ∘ₗ g) := fun _ ⟨z, e⟩ => e ▸ ⟨d z, .symm <| Prod.ext
    ((Words.Ops.IsHom.act (X := Y) (Y := ⟨_, u⟩) (f := .fst ..) (fun _ _ _ => rfl) y _).trans (LinearMap.congr_fun one z))
    ((Words.Ops.IsHom.act (X := Y) (Y := ⟨_, u'⟩) (f := .snd ..) (fun _ _ _ => rfl) y _).trans (LinearMap.congr_fun two z))⟩
  have out := dim_out (Y.act y ∘ₗ g) g.range
  have more : len (Z (.inr none)) ≤ _ := (le y).trans (add_le_add ((h.rank s).ge.trans ((h.obj _).dim_mono sub)) (b.3 y m))
  rw [LinearMap.range_comp, size] at out
  change Y.space.dim (g.range.map (Y.act y) ⊔ _) ≤ Y.space.dim _ + _; linarith

variable {X Y : Words.Ops G V}

theorem act_spaces (y) : act (poly X.spaces.e) y = spaceMap (X.act y) := by
  have e : act (poly X.ends) y = Words.toHom (X.act y) := RingHom.congr_fun X.lift_ends y
  rw [X.ends_eq] at e; exact (act_map (toSpace V) y).trans (congrArg _ e)

theorem exists_bond {Γ} (h : X.IsApproximateGraph Y T γ Γ) : ∃ (U : _) (p : U ⟶ _) (p' : _), IsBond T (2 * γ) p p' X.spaces.e Y.spaces.e := by
  let Z := X.prod Y
  let U := (stable_int Z.space Γ).sub
  let g : U.M →ₗ[V.R] Z.M := Γ.subtype
  have e : g.range = Γ := Γ.range_subtype
  have size : Z.space.dim Γ = U.len := by simpa [e, show g.ker = ⊥ from Γ.ker_subtype] using U.dim_map g ⊤
  have near {P : FormsAsCovers.Bound.Flat.Mod ℤ V} (π : Z.M →ₗ[V.R] P.M) (a : Z.space.dim (Γ ⊓ π.ker) ≤ γ) (b : P.len ≤ P.dim (Γ.map π) + γ) :
      isoError (spaceMap (π ∘ₗ g)) ≤ 2 * γ := by
    simp only [isoError_eq, rank_spaceMap, len_toSpace, LinearMap.range_comp, e]; linarith [Z.space.dim_map π Γ]
  refine ⟨_, _, _, near (P := X.space) (.fst ..) h.ker.1 h.coker.1, near (P := Y.space) (.snd ..) h.ker.2 h.coker.2, fun y m => ?_⟩
  let W := (stable_int U (Γ.comap (Z.act y ∘ₗ g))).sub
  let k : W.M →ₗ[V.R] U.M := Submodule.subtype _
  refine (imageInvarianceDefectLeak_le (spaceMap k) (spaceMap (P := W) (Q := U) ((Z.act y ∘ₗ g ∘ₗ k).codRestrict Γ Subtype.prop)) ?_ ?_).trans ?_
  on_goal 1 => have e := Words.Ops.IsHom.act (X := Z) (Y := X) (f := .fst ..) (fun _ _ _ => rfl) y
  on_goal 2 => have e := Words.Ops.IsHom.act (X := Z) (Y := Y) (f := .snd ..) (fun _ _ _ => rfl) y
  iterate 2 rw [act_spaces]; simp only [← spaceMap_comp]; refine spaceMap_ext fun z => ?_; exact (e (g (k z))).symm
  have out := dim_out (Z.act y ∘ₗ g) Γ
  rw [LinearMap.range_comp, e] at out
  rw [rank_spaceMap, len_toSpace, show k.range = _ from Submodule.range_subtype _]
  linarith [h.leak y m, (Z.space.dim_nonneg _).trans h.ker.1]

variable (γ δ) in
def Passes (𝓐 : Set (FreeRing A)) (c c' : Ops A C → ℝ) (X X' : Ops A C) : Prop := ∀ ⦃U⦄ ⦃p : U ⟶ _⦄ ⦃p'⦄, IsBond 𝓐 γ p p' X.e X'.e →
  ∃ (D : Big.{1}) (H H' : Ops A C ⥤ D.V), Lifts H c ∧ Lifts H' c' ∧ ∃ (Z : _) (q : Z ⟶ H.obj X) (q' : Z ⟶ H'.obj X'), isoError q ≤ δ ∧ isoError q' ≤ δ ∧
    ∀ x x', imageInvarianceDefectLeak p p' x.f x'.f ≤ γ → imageInvarianceDefectLeak q q' (H.map x) (H'.map x') ≤ δ

theorem rule_tied {C m 𝓐 Γ} {f f' : K → Family A C} (w : K → B → ℤ) (v : L.Valid X) (v' : L.Valid Y)
    (sub : T ⊆ (Orders.polys {g | L.tag m g = 1} : Set (FreeRing G)) ∪ .range .of) (tie : X.IsApproximateGraph Y (FreeRing.map (L.arr m) '' 𝓐 ∪ T) γ Γ)
    (h : ∀ k, ∀ᶠ W : LimitModel in valueSystemUltrafilter, Passes (2 * γ) δ 𝓐 ((f k).c W.U) ((f' k).c W.U) ((W.ops V 1).obj (X.comap (L.arr m)).spaces)
      ((W.ops V 1).obj (Y.comap (L.arr m)).spaces)) : L.Tied T (Fintype.card K * δ) ((rule f w).type L [m] X) ((rule f' w).type L [m] Y) := by
  obtain ⟨⟨_, P, u, e⟩, _, P', u', e'⟩ := And.intro ((rule f w).exists_word v [m]) ((rule f' w).exists_word v' [m])
  rw [← e, ← e']; refine AreLinkedTypes.tied ?_ u u'
  rw [e, e', rule_type, rule_type]
  refine .sum fun k => ?_
  let ω (X : Words.Ops G V) (g) := FreeRing.lift (w k) (L.tag m g) • hom (X.comap (L.arr m)) (X.comap (L.arr m)) (X.op g)
  have key (y) (mem : y ∈ T) : ∃ n : ℤ, ∀ {X}, L.Valid X → (act (poly (ω X)) y).f = n • act (poly X.spaces.e) y := by
    have one {X} (v : L.Valid X) (g) : (ω X g).f = FreeRing.lift (w k) (L.tag m g) • X.spaces.e g := by
      rw [zsmul_f]
      by_cases z : L.tag m g = 0
      · simp [z]
      · rw [hom_eq (v.isHom_comap (X := X.comap _) rfl z)]
    obtain p | ⟨g, rfl⟩ := sub mem
    swap; · exact ⟨_, fun v => by simpa only [poly_of] using one v g⟩
    refine ⟨1, fun {X} v => .trans ?_ (one_smul ..).symm⟩
    clear mem
    induction p using Subring.closure_induction with
    | mem _ p => obtain ⟨g, (p : _ = _), rfl⟩ := p; simp [one v, p]
    | mul _ _ _ _ a b => rw [← act_comp, ← act_comp, Ops.comp_f, a, b]
    | add _ _ _ _ a b => simp [a, b]
    | neg _ _ a => simp [a]
    | _ => simp
  obtain ⟨U, p, p', b⟩ := exists_bond tie
  refine .limit ?_ (fun q => one_mul (_ : ℝ) ▸ (f k).tendsto_type 1 (ω X) q) fun q => one_mul (_ : ℝ) ▸ (f' k).tendsto_type 1 (ω Y) q
  filter_upwards [h k, eventually_unit V 1] with W h o
  have rk ⦃X Y⦄ (f : X ⟶ Y) : rank ((W.J V 1).map f) = rank f := by simp [Carry.rank_J, o]
  have re (X : Words.Ops G V) (y) : act (poly (X.comap (L.arr m)).spaces.e) y = act (poly X.spaces.e) (FreeRing.map (L.arr m) y) :=
    RingHom.congr_fun (FreeRing.hom_ext (f := poly _) (g := (poly X.spaces.e).comp (FreeRing.map (L.arr m))) (by simp)) y
  obtain ⟨D, H, H', l, l', Z, q, q', a, a', keep⟩ := h (IsBond.map (W.J V 1) (ω := (X.comap (L.arr m)).spaces.e) (ω' := (Y.comap (L.arr m)).spaces.e)
    ⟨b.1, b.2, fun y n => by rw [re, re]; exact b.3 _ (.inl ⟨y, n, rfl⟩)⟩ rk)
  refine ⟨D, Z, _, _, q, q', _, _, ⟨a, a', fun y mem => ?_⟩, typeOf_lifts l _, typeOf_lifts l' _⟩
  have := l.1; have := l'.1
  obtain ⟨n, e⟩ := key y mem
  rw [act_map H, act_map H', act_map (W.ops V 1), act_map (W.ops V 1)]
  refine keep _ _ ((imageInvarianceDefectLeak_map (W.J V 1) ..).trans_le (le_trans ?_ (b.3 y (.inr mem))))
  rw [rk, e v, e v']
  exact le_of_eq_of_le (congrArg rank (by rw [← Preadditive.zsmul_comp]; congr 1; apply biprod.hom_ext <;> simp)) (rank_smul_le n _)

end FormsAsCovers.Summit.Far.Lift.Worlds
