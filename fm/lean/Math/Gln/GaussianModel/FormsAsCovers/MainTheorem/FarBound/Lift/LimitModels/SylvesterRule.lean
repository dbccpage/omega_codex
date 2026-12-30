import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.LimitLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Hall
open FormsAsCovers.Bound.Flat (Values)
open Words (System typeOf Stage Layout Onto)
open scoped NNReal ModuleCat.Algebra

variable {A B G K ι : Type} [Fintype K] {V V' : Values} {C : ℝ≥0} {X Y Z : Words.Ops A V}

open Classical in
variable (X Y) in
def hom (f : X.M →ₗ[V.R] Y.M) : X.spaces ⟶ Y.spaces := if h : X.IsHom Y .univ f then h.spaces else 0

theorem hom_eq {f} (h : X.IsHom Y .univ f) : hom X Y f = h.spaces := dite_eq_left h

theorem zsmul_f {D : Type*} [Category D] [Abelian D] {X Y : Ops A D} (n : ℤ) (f : X ⟶ Y) : (n • f).f = n • f.f := (Ops.forget A D).map_zsmul

theorem epi_spaces {f} (h : X.IsHom Y .univ f) (o : Function.Surjective f) : Epi h.spaces :=
  have := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom f)).2 o
  (Ops.forget A _ ⋙ (isFinite V.R).ι).epi_of_epi_map ((toQuot _).map_epi (ModuleCat.ofHom f))

variable (f f' : K → Family A C) (w : K → B → ℤ)

def wordType (X : Words.Ops A V) (ω : G → Module.End V.R X.M) (tag : G → FreeRing B) : System G → ℝ :=
  ∑ k, lifted ((f k).c V) fun g => FreeRing.lift (w k) (tag g) • hom X X (ω g)

theorem typeOf_pi {D : K → Type*} [∀ k, Category (D k)] [∀ k, Abelian (D k)] [∀ k, SemiLength (D k)] {X : ∀ k, D k} (ω : G → (X ⟶ X)) :
    typeOf ω = ∑ k, typeOf (X := X k) (ω · k) := by
  refine .trans ?_ (Finset.sum_congr rfl fun k _ => typeOf_comap (Pi.eval D k) ω).symm
  ext; simp [typeOf_eq, typeBy, PiCat.rank_eq]

theorem exists_stage (X : ι → Words.Ops A V) : ∃ s : Stage .univ B X, ∀ ⦃G⦄ i ω tag, (s.word (G' := G) i ω tag).type = wordType f w (X i) ω tag := by
  choose D H l using fun k => ((f k).sylvester V).exists_lift
  have _ k := (l k).1
  let Z (i) : ∀ k, (D k).V := fun k => (H k).obj (X i).spaces
  let m {i j} (u : (X i).spaces ⟶ (X j).spaces) : Z i ⟶ Z j := fun k => (H k).map u
  let e (i) (y : FreeRing B) : Z i ⟶ Z i := fun k => FreeRing.lift (w k) y • 𝟙 _
  obtain ⟨U, h, all, same, ex, type⟩ := Words.exists_copy_with_same_types (X := Z)
    (Sum.elim (fun x : Σ i j, (X i).M →ₗ[V.R] (X j).M => ⟨_, _, m (hom (X x.1) (X x.2.1) x.2.2)⟩) fun x : ι × B => ⟨_, _, e x.1 (.of x.2)⟩)
  choose map rel using show ∀ i j u, ∃ v, h.Rel (m (hom (X i) (X j) u)) v from fun i j u => all (.inl ⟨i, j, u⟩)
  choose op ops using show ∀ i b, ∃ v, h.Rel (e i (.of b)) v from fun i b => all (.inr (i, b))
  have good {i j u} (k : (X i).IsHom (X j) .univ u) : h.Rel (m k.spaces) (map i j u) := hom_eq k ▸ rel i j u
  have eq {i j} {a b : Z i ⟶ Z j} {u v} (x : h.Rel a u) (y : h.Rel b v) (e : ∀ k, a k = b k) : u = v := same x (funext e ▸ y)
  have full {i j} (u : (X i).spaces ⟶ (X j).spaces) (_ : Epi u) : rank (m u) = len (Z j) := by
    simp [PiCat.rank_eq, PiCat.len_eq, m, Z, (l _).rank, (l _).len, ((f _).sylvester V).zero (isZero_cokernel_of_epi u)]
  refine ⟨⟨U, fun i => ⟨h.obj i, op i⟩, map, fun {i j u} _ b _ => LinearMap.congr_fun (eq (h.comp (ops i b) (rel i j u)) (h.comp (rel i j u) (ops j b)) (by simp [e])),
    fun i => eq (good .one) (h.id i) fun k => ((H k).congr_map (Ops.hom_ext spaceMap_one)).trans ((H k).map_id _),
    fun a b => eq (good (b.comp a)) (h.comp (good a) (good b)) fun k => ((H k).congr_map (Ops.hom_ext (spaceMap_comp ..))).trans ((H k).map_comp a.spaces b.spaces),
    fun a b => eq (good (a.add b)) (h.add (good a) (good b)) fun k =>
      ((H k).congr_map (Ops.hom_ext (spaceMap_add ..))).trans ((H k).map_add (f := a.spaces) (g := b.spaces)), fun {i j _ u v} a b x o => ?_, fun {i j _} a o y => ?_⟩,
    fun G i ω tag => ?_⟩
  · let T := ShortComplex.moduleCatMk u v x.linearMap_comp_eq_zero
    have z : a.spaces ≫ b.spaces = 0 := Ops.hom_ext (ObjectProperty.hom_ext _ (T.map (toQuot _)).zero)
    have t : (ShortComplex.mk _ _ z).Exact := (Ops.forget A _ ⋙ (isFinite V.R).ι).reflects_exact_of_faithful _
      (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 x).map (toQuot _))
    have := epi_spaces b o
    refine ex (funext fun k => ((ShortComplex.mk _ _ z).map (H k)).zero) (good a) (good b) ((exact_iff_len _).2 ?_)
    simp [PiCat.rank_eq, PiCat.len_eq, m, Z, (l _).rank, (l _).len, ((f _).sylvester V).coker t.gIsCokernel, ((f _).sylvester V).zero (isZero_cokernel_of_epi b.spaces)]
  · exact (ex comp_zero (good a) (h.zero j j) ((exact_iff_len _).2 (by simp [full _ (epi_spaces a o)])) y).1 rfl
  · have key (y) : act (poly fun b => e i (.of b)) y = e i y := by
      induction y with
      | neg_one => rw [map_neg, act_one]; exact funext fun k => by simp [e]
      | of => simp
      | add _ _ a b => rw [map_add, a, b]; exact funext fun k => by simp [e, add_smul]
      | mul _ _ a b => rw [← act_comp, a, b]; exact funext fun k => by simp [e, smul_smul]
    refine (type fun g => h.comp (key _ ▸ h.act (ops i) (tag g)) (rel i i (ω g))).trans ((typeOf_pi _).trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← typeOf_lifts (l k)]; simp [e, m, Z]

theorem wordType_one (ω) (tag : G → FreeRing B) : wordType f w X ω tag (.image 1) = ∑ k, (f k).c V X.spaces := by
  simp only [wordType, Finset.sum_apply, lifted_one ((f _).sylvester V)]

def rule : Words.Rule A B where
  IsLift _ _ X s := ∀ ⦃G⦄ i ω tag, (s.word (G' := G) i ω tag).type = wordType (f · |>.limit) w (X i) ω tag
  C := Fintype.card K * C
  nonempty := exists_stage _ w
  len_le {V _ X _} h i := by
    have e := congrFun (h (G := Unit) i 0 0) (.image 1)
    rw [Words.Ops.type_one, wordType_one] at e
    exact e.trans_le ((Finset.sum_le_sum fun k _ => (f k).limit.le V _).trans (by simp [mul_assoc]))
  unique {V V' _ _ X X' _ _} h h' G arr tag i i' ω ω' r a a' c c' pos e := by
    lift r to ℝ≥0 using pos.le
    rw [h, h', wordType, wordType, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => (f k).lifted_eq ?_
    filter_upwards [eventually_conj (s := 1) (s' := r) (a := (Words.Ops.mk _ ω).spaces.e) (b := (Words.Ops.mk _ ω').spaces.e)
      (by rw [typeOf_spaces, typeOf_spaces, e]; simp)] with W ⟨e, k⟩
    refine ⟨Ops.isoMk e fun x => by simpa [← a, ← a'] using k (arr x), fun g => ?_⟩
    refine Ops.hom_ext ?_
    simp only [Ops.comp_f, zsmul_f, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    by_cases z : tag g = 0
    · simp only [z, map_zero, zero_smul]
    rw [hom_eq ((X i).isHom_iff (f := ω g) |>.2 fun x _ => congrFun a x ▸ c g z x), hom_eq ((X' i').isHom_iff (f := ω' g) |>.2 fun x _ => congrFun a' x ▸ c' g z x)]
    congr 1; exact k g

theorem rule_type (L : Layout G A B) (m) (X : Words.Ops G V) : (rule f w).type L [m] X = wordType (f · |>.limit) w (X.comap (L.arr m)) X.op (L.tag m) :=
  (rule f w).isLift_stage (L := L) (m := m) (X := X) () X.op (L.tag m)

theorem rule_len (X : Words.Ops A V) : (rule f w).len X = ∑ k, (f k).limit.c V X.spaces := by
  have e := congrFun (((rule f w).nonempty fun _ : Unit => X).choose_spec (G := Unit) () 0 0) (.image 1)
  rwa [Words.Ops.type_one, wordType_one] at e

open Words (keep) in
theorem rule_agrees {L : Layout G A B} {m T} (h : ∀ k, f k = f' k ∨ ∀ g ∈ T, L.tag m g ≠ 1 → FreeRing.lift (w k) (L.tag m g) = 0) (X : Words.Ops G V) (p : System G) :
    (rule f w).type L [m] X (p.subst (keep T)) + (rule f' w).type L [m] X (p.subst (keep (T ∩ {g | L.tag m g = 1}))) =
      (rule f' w).type L [m] X (p.subst (keep T)) + (rule f w).type L [m] X (p.subst (keep (T ∩ {g | L.tag m g = 1}))) := by
  have mask {Z : Ops A (Spaces V.R)} (c) (ω : G → (Z ⟶ Z)) (S) : lifted c ω (p.subst (keep S)) = lifted c (S.indicator ω) p := by
    have e : poly (S.indicator ω) = (poly ω).comp (keep S) := FreeRing.hom_ext fun g => (poly_of _ g).trans (show _ = act (poly ω) (keep S (.of g)) by
      by_cases m : g ∈ S <;> simp [keep, m])
    have k : (.of fun (j : Option p.κ) i => j.elim (keep S (p.a i)) (keep S <| p.b · i)) = Matrix.of fun (j : Option p.κ) i => keep S (j.elim (p.a i) (p.b · i)) := by
      ext (_ | _) <;> rfl
    unfold lifted typeBy; rw [e, k]; rfl
  simp only [rule_type, wordType, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => (h k).elim (fun e => by rw [e]) fun z => ?_
  rw [mask, mask, mask, mask, add_comm]
  congr 2 <;> funext g <;> by_cases a : g ∈ T <;> by_cases b : L.tag m g = 1 <;> simp [a, b, z]

def Family.Below (f g : Family A C) : Prop := ∀ V {X Y} (u : X ⟶ Y), f.c V Y - f.c V (cokernel u) ≤ g.c V Y - g.c V (cokernel u)

theorem Family.tendsto_coker (f : Family A C) {X Y : Ops A (Spaces V.R)} (u : X ⟶ Y) :
    Tendsto (fun W : LimitModel => f.c W.U (cokernel ((W.ops V 1).map u))) valueSystemUltrafilter (𝓝 (f.limit.c V (cokernel u))) :=
  (f.tendsto_one V _).congr fun W => (f.sylvester _).congr (PreservesCokernel.iso (W.ops V 1) u)

theorem Family.Below.limit {f g : Family A C} (h : f.Below g) : f.limit.Below g.limit := fun V _ Y u =>
  le_of_tendsto_of_tendsto' ((f.tendsto_one V Y).sub (f.tendsto_coker u)) ((g.tendsto_one V Y).sub (g.tendsto_coker u)) fun _ => h _ _

theorem rule_onto (h : ∀ k, (f k).Below (f' k)) (L : Layout G A B) (m) (X : Words.Ops G V) : Onto .univ 0 ((rule f' w).type L [m] X) ((rule f w).type L [m] X) := fun p => by
  simp only [rule_type, wordType_one, add_zero]
  simp only [wordType, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k _ => lifted_le ((f k).limit.sylvester V) ((f' k).limit.sylvester V) ((h k).limit V) ..

end FormsAsCovers.Summit.Far.Lift.Worlds
