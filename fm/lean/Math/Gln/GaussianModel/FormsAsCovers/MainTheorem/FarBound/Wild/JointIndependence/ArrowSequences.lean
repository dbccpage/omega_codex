import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.StandardRuleContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.DeepLatticeSpans

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Words
variable {G G' G'' : Type} {t t' : System G → ℝ} {η : ℝ}

def renamed (φ : G' → G) (t : System G → ℝ) (p : System G') : ℝ := t (p.subst (FreeRing.map φ))

@[simp] theorem renamed_image (φ : G' → G) (y) : renamed φ t (.image y) = t (.image (FreeRing.map φ y)) := by rw [renamed, System.image_subst]

theorem renamed_renamed (φ : G' → G) (ψ : G'' → G') : renamed ψ (renamed φ t) = renamed (φ ∘ ψ) t :=
  funext fun p => congrArg (t <| p.subst ·) (FreeRing.hom_ext (f := (FreeRing.map φ).comp (FreeRing.map ψ)) (by simp))

theorem renamed_id : renamed id t = t := funext fun p => congrArg (t <| p.subst ·) (FreeRing.hom_ext (g := .id _) (by simp))

theorem Ops.comap_type {V} (X : Ops G V) (φ : G' → G) : (X.comap φ).type = renamed φ X.type := funext (X.type_comap φ)

theorem Onto.renamed (h : Onto .univ η t t') (φ : G' → G) : Onto .univ η (renamed φ t) (renamed φ t') := fun p => by simpa using! h (p.subst (FreeRing.map φ))

end FormsAsCovers.Summit.Far.Words

namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational
open FormsAsCovers.Bound.Flat (Values)
open Words (Layout System renamed typeOf)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A A' B K G G' : Type} [Fintype K] {C : NNReal} {V : Values} (e : A → A')

abbrev fewer (V : Values) : Ops A' (Spaces V.R) ⥤ Ops A (Spaces V.R) where
  obj X := ⟨X.obj, (X.e <| e ·)⟩
  map f := ⟨f.f, (f.comm <| e ·)⟩

instance : (fewer e V).Additive := ⟨rfl⟩

instance : PreservesFiniteColimits (fewer e V) :=
  have : PreservesFiniteColimits (fewer e V ⋙ Ops.forget A _) := inferInstanceAs (PreservesFiniteColimits (Ops.forget A' (Spaces V.R)))
  preservesFiniteColimits_of_reflects_of_preserves _ (Ops.forget A _)

def Family.comap (f : Family A C) : Family A' C := ⟨fun V X => f.c V ((fewer e V).obj X), fun V => (f.sylvester V).comap _, fun V X => f.le V ((fewer e V).obj X)⟩

variable (f : K → Family A C) (w : K → B → ℤ)

theorem len_comap (X : Words.Ops A' V) : (rule (f · |>.comap e) w).len X = (rule f w).len (X.comap e) := by rw [rule_len, rule_len]; rfl

set_option maxHeartbeats 800000 in
theorem type_comap {L : Layout G A B} {L' : Layout G' A' B} (φ : G' → G) (arr : L.arr = fun m a => φ (L'.arr m (e a))) (tag : ∀ m g, L'.tag m g = L.tag m (φ g))
    (m) {X : Words.Ops G V} (v : L.Valid X) (v' : L'.Valid (X.comap φ)) : (rule (f · |>.comap e) w).type L' [m] (X.comap φ) = renamed φ ((rule f w).type L [m] X) := by
  obtain ⟨a, t, _⟩ := L; obtain rfl : a = _ := arr
  ext p
  simp only [renamed, rule_type, wordType, Finset.sum_apply, tag]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨_, H, l⟩ := ((f k).limit.sylvester V).exists_lift
  rw [← typeOf_lifts l, ← typeOf_lifts (show Lifts _ (((f k).comap e).limit.c V) from ((f k).limit.sylvester V).lifts_comp l (fewer e V))]
  have name {Y} (ω : G → (H.obj Y ⟶ H.obj Y)) : typeOf (ω <| φ ·) p = typeOf ω (p.subst (FreeRing.map φ)) := by
    rw [typeOf_eq, typeOf_eq, typeBy, typeBy, show poly (ω <| φ ·) = (poly ω).comp (FreeRing.map φ) from FreeRing.hom_ext (by simp)]
    refine congrArg₂ (fun a b => rank a - b) (congrArg biproduct.matrix ?_) rfl
    ext _ (_ | _) : 2 <;> rfl
  rw [← name]
  refine congrArg (fun ω => typeOf (X := H.obj (X.comap fun a => φ (L'.arr m (e a))).spaces) ω p) (funext fun g => H.congr_map ?_)
  by_cases z : t m (φ g) = 0
  · simp [z]; rfl
  rw [hom_eq (v.isHom_comap (X := X.comap _) rfl z), hom_eq (v'.isHom_comap (X := (X.comap φ).comap _) rfl ((tag m g).trans_ne z))]; rfl

theorem word_comap {L : Layout G A B} {L' : Layout G' A' B} (φ : G' → G) (arr : L.arr = fun m a => φ (L'.arr m (e a))) (tag : ∀ m g, L'.tag m g = L.tag m (φ g))
    (more : ∀ m a, φ (L'.arr m a) ∈ Set.range (L.arr m)) (l) {X : Words.Ops G V} (v : L.Valid X) :
    (rule (f · |>.comap e) w).step L' l (renamed φ X.type) = renamed φ ((rule f w).type L l X) := by
  have valid {V} {X : Words.Ops G V} (v : L.Valid X) : L'.Valid (X.comap φ) := fun m g n a => let ⟨b, k⟩ := more m a; show Commute _ (X.op _) from k ▸ v m _ (tag m g ▸ n) b
  rw [← X.comap_type, Words.Rule.step_type _ (valid v)]
  induction l generalizing V with
  | nil => exact X.comap_type φ
  | cons m l i =>
    obtain ⟨_, Y, y, k⟩ := (rule f w).exists_word v [m]
    exact (Words.Rule.type_append _ (valid v) (valid y) (by rw [type_comap e f w φ arr tag m v (valid v), Y.comap_type, k]) l).symm.trans
      ((i y).trans (congrArg _ (Words.Rule.type_append _ v y k l)))

theorem word_ignores (e : A → A) (same : ∀ k, (f k).comap e = f k) {L : Layout G A B} (φ : G → G) (arr : ∀ m a, L.arr m (e a) = φ (L.arr m a)) (tag : ∀ m g, L.tag m g = L.tag m (φ g))
    (l) {X : Words.Ops G V} (v : L.Valid X) : (rule f w).type L l (X.comap φ) = renamed φ ((rule f w).type L l X) := by
  have valid {V} {X : Words.Ops G V} (v : L.Valid X) : L.Valid (X.comap φ) := fun m g n a => show Commute _ (X.op _) from arr m a ▸ v m _ (tag m g ▸ n) _
  induction l generalizing V with
  | nil => exact X.comap_type φ
  | cons m l i =>
    obtain ⟨_, Y, y, k⟩ := (rule f w).exists_word v [m]
    let M : Layout G A B := ⟨fun m a => L.arr m (e a), L.tag, fun _ _ _ => L.tag_arrow ..⟩
    have v' : M.Valid X := fun m g n _ => v m g n _
    have a := (type_comap e f w (L := M) (L' := L) id rfl (fun _ _ => rfl) m v' v).trans Words.renamed_id
    have b : (rule f w).type L [m] (X.comap φ) = _ := type_comap id f w (L := M) (L' := L) φ (funext₂ arr) tag m v' (valid v)
    rw [funext same] at a
    exact (Words.Rule.type_append _ (valid v) (valid y) (by rw [b, ← a, Y.comap_type, k]; rfl) l).symm.trans ((i y).trans (congrArg _ (Words.Rule.type_append _ v y k l)))

variable {Γ Ω S α : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {𝔅 : FormsAsCovers.Language.Rich 𝔸}

open Classical in
def used (𝒰 : Set (Chart 𝔅)) : Sym 𝔅 → Sym 𝔅
  | .frac q => if q.1 ∈ 𝒰 then .frac q else .row
  | a => a

theorem Part.comap_used (P : Part 𝔅) {𝒰} (sub : P.D.charts ⊆ 𝒰) : P.family.comap (used 𝒰) = P.family := by
  unfold Family.comap Part.family; congr 1; ext V X
  refine congrArg ((P.D.rule _).size _ <| parallelFamily ·) (funext ?_)
  exact fun i => List.foldr_ext _ _ _ (fun q m _ => by simp [used, sub (i.2 q m)]) =≫ _

set_option maxHeartbeats 600000 in
theorem rule_continues {𝒰 : Ultrafilter α} {J : Type} {P : J → Part 𝔅} (π : α → J) (zero : ∀ j, (P j).t = 0) : Words.Continues (fun i => rule (fun _ => (P (π i)).family.comap (Function.const J)) w) 𝒰
    ((fun t i => renamed (Function.eval (π i)) (t i)) '' goodTypes (fun i => (P (π i)).D) 𝒰.toFilter) := fun G L' m t t' a b reg reg' alike y => by
  let L : Layout G (Sym 𝔅) B := ⟨fun m a => L'.arr m fun _ => a, L'.tag, fun _ _ _ => L'.tag_arrow ..⟩
  have valid {V} {X : Words.Ops G V} (v : L'.Valid X) : L.Valid X := fun m g n _ => v m g n _
  have step {t} (h : L'.IsType t) i : (rule (fun _ => (P (π i)).family.comap (Function.const J)) w).step L' [m] t = (ruleOf (fun _ => P (π i)) w).step L [m] t := by
    obtain ⟨X, v, rfl⟩ := h
    rw [Words.Rule.step_type _ v, Words.Rule.step_type _ (valid v)]
    exact (type_comap (Function.const J) _ w (L := L) id rfl (fun _ _ => rfl) m (valid v) v).trans Words.renamed_id
  have onto {η t} {s : System (Sym 𝔅) → ℝ} {i} (h : Words.Onto .univ η (renamed (Function.eval (π i)) s) (renamed (L'.arr m) t)) : Words.Onto .univ η s (renamed (L.arr m) t) := by
    rw [← Words.renamed_id (t := s)]; simpa only [Words.renamed_renamed] using! h.renamed (Function.const J)
  have key {t} (a : ∀ i, L'.IsType (t i)) (h : Words.Regular L' 𝒰 m t ((fun t i => renamed (Function.eval (π i)) (t i)) '' goodTypes (fun i => (P (π i)).D) 𝒰.toFilter)) :
      Words.Regular L 𝒰 m t (goodTypes (fun i => (P (π i)).D) 𝒰.toFilter) ∧ ∀ᶠ i in 𝒰, ∀ z (p : System _),
        t i (p.subst (FreeRing.lift (Option.elim' z (.of <| L'.arr m ·)))) = t i (p.subst (FreeRing.lift (Option.elim' z fun s : J → _ => .of (L.arr m (s (π i)))))) := by
    obtain ⟨_, ⟨p, x, rfl⟩, _, ⟨q, y, rfl⟩, s, s0, N, N0, soon, long, cover⟩ := h
    refine ⟨⟨p, x, q, y, s, s0, N, N0, fun η k => (soon η k).mono fun i => onto (s := s • p i), by simpa using long, cover.mono fun i => onto (s := N • q i)⟩, cover.mono fun i h z p => ?_⟩
    obtain ⟨⟨⟨V, X⟩, -, e⟩, _, Z, -, rfl, -⟩ := And.intro (a i) y
    beta_reduce at h
    rw [← show X.type = t i from e] at h ⊢
    rw [← X.subst_type, ← X.subst_type, ← typeOf_spaces, ← typeOf_spaces]
    refine congrArg (typeOf · p) (funext (Option.rec rfl fun s => ?_))
    obtain ⟨_, W, k⟩ := ((Z i).comap (Function.eval (π i) : (J → _) → _)).exists_scale N0.le
    replace h : Words.Onto .univ 0 W.type (X.comap (L'.arr m)).type := by rw [k.1, (Z i).comap_type (Function.eval (π i) : (J → Sym 𝔅) → _), X.comap_type (L'.arr m)]; exact h
    replace h := h.rank_le (y := .of s - .of fun _ => s (π i)) (sub_mem (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp)))
    rw [k.1, Pi.smul_apply, Words.Ops.type_image, Words.Ops.type_image, ← rank_spaceMap] at h
    have z : spaceMap (P := X.space) (Q := X.space) (X.op (L'.arr m s) - X.op (L'.arr m fun _ => s (π i))) = 0 := rank_eq_zero_iff.1 (le_antisymm (by simpa using h) (RamanujanBound.rank_nonneg _))
    have := spaceMap_add (P := X.space) (Q := X.space) (X.op (L'.arr m s) - X.op (L'.arr m fun _ => s (π i))) (X.op (L'.arr m fun _ => s (π i)))
    rw [sub_add_cancel, z, zero_add, ← X.act_of, ← X.act_of] at this; exact this
  simp only [step (a _), step (b _)]
  exact rule_alike (μ := 0) (P := P) (π := π) w (fun i V => funext (by simp [zero])) (by simp) (a · |>.imp fun _ => .imp_left valid) (b · |>.imp fun _ => .imp_left valid) (key a reg).1 (key b reg').1
    (fun z p => Tendsto.congr' (((key a reg).2.and (key b reg').2).mono fun _ h => congrArg₂ (· - ·) (h.1 z p) (h.2 z p)) (alike _)) y

end FormsAsCovers.Summit.Far.Lift.Worlds

namespace FormsAsCovers.Summit.Far.Words
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety
open Lift.Worlds (Family rule)

variable {K Φ Arr Arr' B J I E κ : Type} [Fintype κ] [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} {c C D : NNReal} {Λ : Degrees K Φ}
  {e : Arr → Arr'} (g : Arr' → Arr) (F : Letters Arr I E Λ Q) {f : κ → Family Arr D} {w : κ → B → ℤ}

abbrev Letters.comap : Letters Arr' I E Λ Q := { F with arrow := (F.arrow <| g ·), central := (F.central <| g ·), comm := (F.comm · <| g ·) }

def Sym.arrows : Words.Sym (Name K Φ Arr' J I E) Φ → Words.Sym (Name K Φ Arr J I E) Φ
  | .op (.arr m a) => .op (.arr m (g a)) | .op (.own x) => .op (.own x) | .op (.shared m b x) => .op (.shared m b x) | .op (.ring s x) => .op (.ring s x)
  | .base k x => .base k x | .low k => .low k | .up k => .up k

theorem Rule.Bounded.comap (h : (rule f w).Bounded C) : (rule (f · |>.comap e) w).Bounded C := ⟨h.1, fun _ _ z => (Lift.Worlds.len_comap ..).trans (h.2 _ fun _ => z _)⟩

variable {g F} in
theorem Setup.Simple.comap {b part η n P} (h : (F.setup J b part).Simple (rule f w) η c C n P) (inv : ∀ a, g (e a) = a) :
    ((F.comap g).setup J b part).Simple (rule (f · |>.comap e) w) η c C n P := by
  have eq {A} (t : Λ.IsTame (A : Subring Φ)) (x : Arr → Φ) : (P.ops t (x <| g ·)).comap e = P.ops t x := congrArg (P.ops t) (funext fun a => congrArg x (inv a))
  have len := (Lift.Worlds.len_comap e f w _).trans (congrArg _ (eq F.isRing.tame F.arrow))
  refine ⟨h.1, h.2, len.trans_le h.3, h.4.trans len.ge, fun s l m i _ _ X Y δ N p onto near => ?_⟩
  rw [Lift.Worlds.len_comap, Lift.Worlds.len_comap]
  refine h.5 s l m i p ?_ ⟨by simpa only [Ops.comap_type] using near.1.renamed e, by simpa only [Ops.type_one] using near.2⟩
  rw [← eq, Ops.comap_type, Y.comap_type]; exact onto.renamed e

theorem Case.word_comap (count : Q.Countable) (b) (π : Fin 3 ↪ B) (R R' P s) :
    ((Case.ofLat J (F.comap g) R' P).cube count b (some ∘ π)).word s = (((Case.ofLat J F R P).cube count b (some ∘ π)).word s).comap (Sym.arrows g) := by
  refine congrArg (Pair.ops _) (funext ?_)
  rintro ((_ | (_ | _ | _) | _ | _) | _ | _ | _) <;> rfl

end FormsAsCovers.Summit.Far.Words
