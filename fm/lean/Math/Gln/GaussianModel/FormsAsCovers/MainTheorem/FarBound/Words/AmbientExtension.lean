import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LengthZeroMaps
import Mathlib.Algebra.Colimit.Module

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Function
open scoped ENNReal

variable {K Φ N : Type} [OpField K] [OpField Φ] [Consts K Φ] {V U : Values} [AddCommGroup N] [Module V.R N] {Λ : Degrees K Φ} {A : Subring Φ} {T Z Z' : Submodule V.R N}

def Small (Z : Submodule V.R N) : Prop := length V Z ⊥ ≠ ∞

theorem Small.mono (h : Small Z) (l : Z' ≤ Z) : Small Z' := ne_top_of_le_ne_top h (Gauge.mono_left _ l)
theorem Small.sup (h : Small Z) (k : Small Z') : Small (Z ⊔ Z') := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (Gauge.sup_le_add ..)
theorem Small.bot : Small (⊥ : Submodule V.R N) := by simp [Small]
theorem Small.map (h : Small Z) (f : Module.End V.R N) : Small (Z.map f) := ne_top_of_le_ne_top h (by simpa using (length V).map_le f Z ⊥)

theorem Small.length_iSup {ι : Type*} (h : Small T) (Z : ι → Submodule V.R N) : length V T (⨆ i, Z i) = ⨅ s : Finset ι, length V T (s.sup Z) := by
  classical
  have m : Monotone fun s : Finset ι => s.sup Z := fun _ _ l => Finset.sup_mono l
  rw [← (length V).iSup_right m.directed_le (i := ∅) (by rwa [Finset.sup_empty]), iSup_eq_iSup_finset]
  simp only [Finset.sup_eq_iSup]

variable (V N) in
structure Ext : Type 1 where
  U : Values
  M : Type
  [group : AddCommGroup M]
  [module : Module U.R M]
  hom : Module.End V.R N →+* Module.End U.R M
  sub : Submodule V.R N → Submodule U.R M
  map {Z : Submodule V.R N} (f : Module.End V.R N) : Small Z → sub (Z.map f) = (sub Z).map (hom f)
  sup {Z Z' : Submodule V.R N} : Small Z → Small Z' → sub (Z ⊔ Z') = sub Z ⊔ sub Z'
  len {Z : Submodule V.R N} : Small Z → length U (sub Z) ⊥ = length V Z ⊥

attribute [instance] Ext.group Ext.module

namespace Ext

variable (E : Ext N V)

theorem mono (h : Small Z) (l : Z' ≤ Z) : E.sub Z' ≤ E.sub Z := sup_eq_right.1 (by rw [← E.sup (h.mono l) h, sup_eq_right.2 l])
theorem bot : E.sub ⊥ = ⊥ := by simpa using E.map 0 .bot

theorem mem {f} (h : Small Z) (k : Small Z') (l : ∀ v ∈ Z, f v ∈ Z') {v} (m : v ∈ E.sub Z) : E.hom f v ∈ E.sub Z' :=
  E.mono k (Submodule.map_le_iff_le_comap.2 l) ((E.map f h).ge ⟨v, m, rfl⟩)

theorem length_sub (h : Small T) (k : Small Z) : length E.U (E.sub T) (E.sub Z) = length V T Z := by
  have a := (length V).sup_left Z T ⊥
  have b := (length E.U).sup_left (E.sub Z) (E.sub T) ⊥
  rw [← E.sup k h, E.len (k.sup h), E.len k, a, sup_bot_eq, sup_bot_eq] at b
  exact (ENNReal.add_right_inj k).1 b.symm

theorem length_iSup {ι : Type*} {Z : ι → Submodule V.R N} (h : Small T) (k : ∀ i, Small (Z i)) : length E.U (E.sub T) (⨆ i, E.sub (Z i)) = length V T (⨆ i, Z i) := by
  rw [h.length_iSup, Small.length_iSup ((E.len h).trans_ne h)]
  refine iInf_congr fun s => ?_
  have : Small (s.sup Z) ∧ E.sub (s.sup Z) = s.sup fun i => E.sub (Z i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨.bot, E.bot⟩
    | cons i s _ p => simpa only [Finset.sup_cons, ← p.2] using And.intro ((k i).sup p.1) (E.sup (k i) p.1)
  rw [← this.2, E.length_sub h this.1]

variable {P : Lat Λ} (E : Ext P.N P.V) {Z T : Submodule P.V.R P.N}

def big (Z : Submodule P.V.R P.N) : Submodule E.U.R E.M := ⨆ n, E.sub (P.row n ⊓ Z)

theorem _root_.FormsAsCovers.Summit.Far.Words.Lat.small (P : Lat Λ) (n Z) : Small (P.row n ⊓ Z) := .mono (P.finite n) inf_le_left

abbrev lat : Lat Λ where
  V := E.U
  N := E.M
  φ := E.hom.comp P.φ
  row n := E.sub (P.row n)
  finite n := (E.len (P.finite n)).trans_ne (P.finite n)
  keeps m := E.mem (P.finite _) (P.finite _) fun _ => P.keeps m
  lo := E.big P.lo
  stable {c x} m := iSup_le (a := (E.big P.lo).comap (E.hom (P.φ x))) fun n _ i =>
    Submodule.mem_iSup_of_mem (n + c) (E.mem (P.small n _) (P.small _ _) (fun _ i => ⟨P.keeps m i.1, P.stable m _ i.2⟩) i)
  le := iSup_mono fun n => E.mono (P.finite n) inf_le_left
  onto n := by
    have := E.length_iSup (P.finite n) fun k => .sup (P.finite 0) (P.small k P.lo)
    simpa only [E.sup (P.finite 0) (P.small _ _), ← sup_iSup, P.between_lo.iSup_eq, P.onto, big] using this

theorem big_hi : E.big P.hi = E.lat.hi := iSup_congr fun n => congrArg _ (inf_eq_left.2 (P.row_le n))

theorem length_span (h : Small T) (z : P.Between Z) (A) : length E.U (E.sub T) (E.lat.span A (E.big Z)) = length P.V T (P.span A Z) := by
  have := E.length_iSup h fun x : A × ℕ => (P.small x.2 Z).map (P.φ x.1)
  simp only [iSup_prod, E.map _ (P.small _ _), ← Submodule.map_iSup, z.iSup_eq] at this
  simpa only [word, Gauge.closure_right, times, iSup_subtype', big] using! this

theorem length_big (h : Small T) (z : P.Between Z) : length E.U (E.sub T) (E.big Z) = length P.V T Z := (E.length_iSup h (P.small · Z)).trans (by rw [z.iSup_eq])

theorem _root_.FormsAsCovers.Summit.Far.Words.Lat.loss_eq (P : Lat Λ) (A) :
    length _ (P.hi ⊓ P.span A P.lo) P.lo = length _ (P.row 0) P.lo - length _ (P.row 0) (P.span A P.lo) := by
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (P.finite 0) (Gauge.anti_right _ bot_le)) ?_
  rw [← P.length_hi le_rfl, ← P.length_hi le_word, add_comm, ← Gauge.inf_right, inf_eq_right.2 le_word]

theorem _root_.FormsAsCovers.Summit.Far.Words.Lat.IsDeep.ext {I : Type*} {l : Filter I} {P : I → Lat Λ} {𝓐} (h : Lat.IsDeep l P 𝓐) (E : ∀ i, Ext (P i).N (P i).V) :
    Lat.IsDeep l (fun i => (E i).lat) 𝓐 :=
  ⟨h.bounded.imp fun _ k => k.mono fun i => ((E i).len ((P i).finite 0)).trans_le, fun c => (h.narrow c).congr fun i => ((E i).length_sub ((P i).finite _) ((P i).finite _)).symm,
    h.tame, fun A m => (h.pure A m).congr fun i => by
      rw [Lat.loss_eq, Lat.loss_eq, ← (E i).length_span ((P i).finite 0) (P i).between_lo, ← (E i).length_big ((P i).finite 0) (P i).between_lo]⟩

end Ext

namespace Pair

variable {P Q W : Pair N V} {f g : Module.End V.R N}

variable (f P Q) in
def Takes : Prop := (∀ v ∈ P.hi, f v ∈ Q.hi) ∧ ∀ v ∈ P.lo, f v ∈ Q.lo

def map (h : Takes P Q f) : P.space.M →ₗ[V.R] Q.space.M := Submodule.mapQ _ _ (f.restrict h.1) fun v => h.2 v

theorem Takes.comp (k : Takes Q W g) (h : Takes P Q f) : Takes P W (g * f) := ⟨fun v m => k.1 _ (h.1 v m), fun v m => k.2 _ (h.2 v m)⟩

abbrev of (T : {T : Submodule V.R N // Small T}) (Z : Submodule V.R N := ⊥) : Pair N V := ⟨T, Z, ne_top_of_le_ne_top T.2 ((length V).anti_right bot_le)⟩

theorem exact_incl (a : P ≤ Q) (b : Q ≤ W) (e : P.hi = Q.hi ⊓ W.lo) : Exact (incl a) (incl b) := Q.cls_surjective.forall.2 fun v =>
  ⟨fun z => ⟨P.cls ⟨v, e.ge ⟨v.2, W.cls_eq_zero.1 z⟩⟩, rfl⟩, fun m => by
    obtain ⟨u, k⟩ := P.cls_surjective.exists.1 m
    exact k ▸ W.cls_eq_zero.2 (e.le u.2).2⟩

theorem incl_surjective (a : P ≤ Q) (l : Q.hi ≤ P.hi ⊔ Q.lo) : Surjective (incl a) := Q.cls_surjective.forall.2 fun v => by
  obtain ⟨x, m, y, k, e⟩ := Submodule.mem_sup.1 (l v.2)
  exact ⟨P.cls ⟨x, m⟩, sub_eq_zero.1 (by simpa [← map_sub, ← e] using k)⟩

end Pair

namespace Embed

open Pair Classical

variable (F : Embed U (Pair.space (V := V) (N := N))) {P Q W : Pair N V}

theorem comp_apply {a : P.space.M →ₗ[V.R] Q.space.M} {b : Q.space.M →ₗ[V.R] W.space.M} (x) : F.map Q W b (F.map P Q a x) = F.map P W (b ∘ₗ a) x := by rw [F.map_comp]; rfl

theorem incl_incl (a : P ≤ Q) (b : Q ≤ W) (x) : F.map Q W (incl b) (F.map P Q (incl a) x) = F.map P W (incl (a.trans b)) x :=
  (F.comp_apply x).trans (congrArg (F.map P W · x) (Pair.ext fun _ => rfl))

theorem surjective {a : P.space.M →ₗ[V.R] Q.space.M} (h : Surjective a) : Surjective (F.map P Q a) := fun x =>
  (F.exact (k := Q) (g := 0) ((LinearMap.exact_zero_iff_surjective _ a).2 h) x).1 (by simp)

theorem incl_onto (l : P ≤ Q) (z : length V Q.hi (P.hi ⊔ Q.lo) = 0) : Surjective (F.map P Q (incl l)) :=
  F.onto (sub_nonpos.1 ((codim_incl l).trans (congrArg ENNReal.toReal z)).le)

local notation "𝔽" => {T : Submodule V.R N // Small T}

instance : IsDirectedOrder 𝔽 := ⟨fun a b => ⟨⟨_, a.2.sup b.2⟩, le_sup_left (a := a.1), le_sup_right (b := b.1)⟩⟩
instance : Nonempty 𝔽 := ⟨⊥, .bot⟩

def step (S T : 𝔽) (l : S ≤ T) := F.map (of S) (of T) (incl ⟨l, le_rfl⟩)

instance : DirectedSystem (fun T : 𝔽 => (F.obj (of T)).M) (F.step · · ·) :=
  ⟨fun T x => by rw [step, show incl _ = 1 from LinearMap.ext (incl_self _), F.map_id]; rfl, fun _ _ _ _ _ => F.incl_incl _ _⟩

abbrev Union := Module.DirectLimit _ F.step

def into (T : 𝔽) : (F.obj (of T)).M →ₗ[U.R] F.Union := Module.DirectLimit.of _ _ _ F.step T

theorem into_step {S T : 𝔽} (l : S ≤ T) (x) : F.into T (F.step S T l x) = F.into S x := Module.DirectLimit.of_f

theorem into_injective (T : 𝔽) : Injective (F.into T) := (injective_iff_map_eq_zero _).2 fun x z => by
  obtain ⟨S, l, z⟩ := Module.DirectLimit.of.zero_exact z
  have le : of T ≤ of S := ⟨l, le_rfl⟩
  have inj : Injective (incl le) := (injective_iff_map_eq_zero _).2 <| (of T).cls_surjective.forall.2 fun v e => (of T).cls_eq_zero.2 ((of S).cls_eq_zero.1 e)
  have := (F.exact (i := of T) (f := 0) ((LinearMap.exact_zero_iff_injective _ _).2 inj) x).1 z
  simpa [eq_comm] using this

def moved (f : Module.End V.R N) (T : 𝔽) := F.into ⟨_, T.2.map f⟩ ∘ₗ F.map (of T) _ (Pair.map (f := f) ⟨fun v m => ⟨v, m, rfl⟩, by simp⟩)

theorem moved_eq {f} {S T : 𝔽} (h : Takes (of S) (of T) f) (x) : F.moved f S x = F.into T (F.map _ _ (Pair.map h) x) :=
  (F.into_step (S := ⟨_, S.2.map f⟩) (T := T) (Submodule.map_le_iff_le_comap.2 h.1) _).symm.trans
    (congrArg _ ((F.comp_apply x).trans (congrArg (F.map (of S) (of T) · x) (Pair.ext fun _ => rfl))))

theorem exists_hom : ∃ φ : Module.End V.R N →+* Module.End U.R F.Union, ∀ f T x, φ f (F.into T x) = F.moved f T x := by
  have takes (f) (T : 𝔽) : Takes (of T) (of ⟨_, T.2.map f⟩) f := ⟨fun v m => ⟨v, m, rfl⟩, by simp⟩
  choose φ app using show ∀ f, ∃ φ : Module.End U.R F.Union, ∀ T x, φ (F.into T x) = F.moved f T x from fun f =>
    ⟨Module.DirectLimit.lift _ _ _ _ (F.moved f) fun S T l x => .trans (congrArg (F.into _) ((F.comp_apply x).trans (congrArg (F.map _ _ · x) (Pair.ext fun _ => by rfl))))
      (F.moved_eq (T := ⟨_, T.2.map f⟩) ⟨fun v m => ⟨v, l m, rfl⟩, by simp⟩ x).symm, fun _ _ => Module.DirectLimit.lift_of ..⟩
  have ext {a b : Module.End U.R F.Union} (h : ∀ T x, a (F.into T x) = b (F.into T x)) : a = b := LinearMap.ext fun z => z.induction_on h
  refine ⟨.mk' ⟨⟨φ, ext fun T x => ?_⟩, fun f g => ext fun T x => ?_⟩ fun f g => ext fun T x => ?_, app⟩
  · exact (app ..).trans ((F.moved_eq (T := T) ⟨fun _ => id, fun _ => id⟩ x).trans (F.into_step le_rfl x))
  · refine (app ..).trans <| (F.moved_eq ((takes f _).comp (takes g T)) x).trans <| .symm <| (congrArg (φ f) (app ..)).trans <| (app ..).trans ?_
    exact congrArg (F.into _) ((F.comp_apply x).trans (congrArg (F.map _ _ · x) (Pair.ext fun _ => rfl)))
  · let S : 𝔽 := ⟨_, (T.2.map f).sup (T.2.map g)⟩
    have a : Takes (of T) (of S) f := ⟨fun v m => Submodule.mem_sup_left ⟨v, m, rfl⟩, by simp⟩
    have b : Takes (of T) (of S) g := ⟨fun v m => Submodule.mem_sup_right ⟨v, m, rfl⟩, by simp⟩
    have c : Takes (of T) (of S) (f + g) := ⟨fun v m => add_mem (a.1 v m) (b.1 v m), by simp⟩
    change φ (f + g) _ = φ f _ + φ g _
    rw [app, app, app, F.moved_eq a, F.moved_eq b, F.moved_eq c, show Pair.map c = Pair.map a + Pair.map b from Pair.ext fun _ => rfl]
    simp

def sub (Z : Submodule V.R N) : Submodule U.R F.Union := ⨆ h : Small Z, (F.into ⟨Z, h⟩).range

theorem sub_eq (h : Small Z) : F.sub Z = (F.into ⟨Z, h⟩).range := iSup_pos h

abbrev ext : Ext N V where
  U := U
  M := F.Union
  hom := F.exists_hom.choose
  sub := F.sub
  map {Z} f h := by
    rw [F.sub_eq h, F.sub_eq (h.map f), ← LinearMap.range_comp, show _ ∘ₗ F.into _ = _ from LinearMap.ext (F.exists_hom.choose_spec f _), moved,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (F.surjective ((cls_surjective _).forall.2 _)))]
    rintro ⟨_, v, m, rfl⟩; exact ⟨cls _ ⟨v, m⟩, rfl⟩
  sup {Z Z'} h k := by
    let T : 𝔽 := ⟨_, h.sup k⟩
    have a : ⟨Z, h⟩ ≤ T := le_sup_left (a := Z)
    have b : ⟨Z', k⟩ ≤ T := le_sup_right (b := Z')
    have c : of T ≤ of T Z' := ⟨le_rfl, bot_le⟩
    rw [F.sub_eq h, F.sub_eq k, F.sub_eq T.2]
    refine le_antisymm ?_ (sup_le (by rintro _ ⟨x, rfl⟩; exact ⟨_, F.into_step a x⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨_, F.into_step b x⟩))
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, e⟩ := F.surjective (incl_surjective (P := of ⟨Z, h⟩) (Q := of T Z') ⟨a, bot_le⟩ le_rfl) (F.map _ _ (incl c) x)
    obtain ⟨z, e⟩ := (F.exact (exact_incl (P := of ⟨Z', k⟩) (Q := of T) ⟨b, le_rfl⟩ c (inf_eq_right.2 le_sup_right).symm) (x - F.step _ _ a y)).1
      (by rw [map_sub, step, F.incl_incl, e, sub_self])
    exact Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, by rw [← F.into_step a, ← F.into_step b, ← map_add, show F.step _ _ b z = _ from e, add_sub_cancel]⟩
  len {Z} h := by
    rw [F.sub_eq h, ← Submodule.map_top, Gauge.map_bot, LinearMap.ker_eq_bot.2 (F.into_injective _), length_bot]
    exact (ENNReal.toReal_eq_toReal_iff' ((F.obj _).dim_ne _) h).1 ((Mod.dim_top _).trans ((F.like (of ⟨Z, h⟩) Empty.elim).len.trans (one_mul _)))

variable (Q) (Q' : Pair F.Union U)

structure Passes (T : 𝔽) : Prop where
  le : of T ≤ Q
  hi (x) : F.into T x ∈ Q'.hi
  lo : F.sub (T ⊓ Q.lo) ≤ Q'.lo

variable {F Q Q'}

theorem Passes.exists_map {S : 𝔽} (h : F.Passes Q Q' S) (onto : length V Q.hi (S.1 ⊔ Q.lo) = 0) : ∃ e : (F.obj Q).M →ₗ[U.R] Q'.space.M,
    ∀ T ≥ S, ∀ (k : F.Passes Q Q' T) x, e (F.map _ _ (incl k.le) x) = Q'.cls ⟨_, k.hi x⟩ := by
  let p {T} (k : F.Passes Q Q' T) := Q'.cls ∘ₗ (F.into T).codRestrict _ k.hi
  have ker {T} (k : F.Passes Q Q' T) : (F.map _ _ (incl k.le)).ker ≤ (p k).ker := fun x z => by
    obtain ⟨y, rfl⟩ := (F.exact (exact_incl (P := of ⟨T.1 ⊓ Q.lo, T.2.mono inf_le_left⟩) (Q := of T) ⟨inf_le_left, le_rfl⟩ k.le rfl) x).1 z
    exact Q'.cls_eq_zero.2 (k.lo ((F.sub_eq (T.2.mono inf_le_left)).ge ⟨y, (F.into_step (T := T) (inf_le_left (a := T.1)) y).symm⟩))
  have s := F.incl_onto h.le onto
  obtain ⟨e, app⟩ : ∃ e : (F.obj Q).M →ₗ[U.R] Q'.space.M, ∀ x, e (F.map _ _ (incl h.le) x) = p h x :=
    ⟨Submodule.liftQ _ _ (ker h) ∘ₗ (LinearMap.quotKerEquivOfSurjective _ s).symm.toLinearMap, by simp⟩
  refine ⟨e, fun T l k x => ?_⟩
  obtain ⟨y, eq⟩ := s (F.map _ _ (incl k.le) x)
  have := LinearMap.sub_mem_ker_iff.1 (ker k (LinearMap.sub_mem_ker_iff.2 ((F.incl_incl (P := of S) (Q := of T) ⟨l, le_rfl⟩ k.le y).trans eq)))
  rw [← eq, app]
  refine .trans ?_ this
  exact congrArg Q'.cls (Subtype.ext (F.into_step l y).symm)

end Embed

end FormsAsCovers.Summit.Far.Words
