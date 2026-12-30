import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Rep
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Filter
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {D : Setting p} {S T : F.Lev} {O G B B' : Type} [CommRing O] [CommRing B] [CommRing B']
  [Group G] [TopologicalSpace G] {t : Fin n → B} {x : G → El n B}

instance finite_WP : Finite (WildPrime F) := (wildLev F).finite_primes.to_subtype

section coords
variable {H : Type} [FunLike H B B'] [RingHomClass H B B'] (f : H)
theorem val_map (g : El n B) (a : ElementCoordinate n) : a.val (g.map f) = f (a.val g) := by cases a <;> simp [ElementCoordinate.val, Matrix.one_apply]
theorem val_of (c : ElementCoordinate n → B) (a : ElementCoordinate n) : a.val (ElementCoordinate.of c) = c a := by cases a <;> simp [ElementCoordinate.val, ElementCoordinate.of]
theorem of_val (g : El n B) : ElementCoordinate.of (fun a => a.val g) = g := by ext <;> simp [ElementCoordinate.val, ElementCoordinate.of]
theorem val_one (a : ElementCoordinate n) : a.val (1 : El n B) = 0 := by cases a <;> simp [ElementCoordinate.val]
theorem of_zero : ElementCoordinate.of (fun _ => 0) = (1 : El n B) := by simpa only [val_one] using of_val (1 : El n B)
theorem eq_one {g : El n B} : g = 1 ↔ ∀ a : ElementCoordinate n, a.val g = 0 := ⟨fun e => e ▸ val_one, fun e => by rw [← of_val g, funext e, of_zero]⟩
instance finite_ECo : Finite (ElementCoordinate n) := .of_surjective (Sum.elim (uncurry ElementCoordinate.y) ElementCoordinate.e) fun | .y i k => ⟨.inl (i, k), rfl⟩ | .e j => ⟨.inr j, rfl⟩

theorem par_co_map (P : Par F n B) (a) : (P.map f).co a = f (P.co a) := by cases a <;> simp [Par.co, Matrix.one_apply]
theorem par_co_of (c : PCo F n → B) (a) : (Par.of c).co a = c a := by cases a <;> simp [Par.co, Par.of]
theorem par_of_co (P : Par F n B) : Par.of P.co = P := by ext <;> simp [Par.co, Par.of]
theorem par_map_of (c : PCo F n → B) : (Par.of c).map f = .of fun a => f (c a) :=
  (par_of_co _).symm.trans (congrArg _ (funext fun a => by rw [par_co_map, par_co_of]))

theorem loc_co_map (P : Loc F n B) (a) : (P.map f).co a = f (P.co a) := by cases a <;> simp [Loc.co, par_co_map, val_map]
theorem loc_co_of (c : LCo F n → B) (a) : (Loc.of c).co a = c a := by cases a <;> simp [Loc.co, Loc.of, par_co_of, val_of]
theorem loc_of_co (P : Loc F n B) : Loc.of P.co = P := by simp [Loc.co, Loc.of, par_of_co, of_val]
theorem loc_map_of (c : LCo F n → B) : (Loc.of c).map f = .of fun a => f (c a) :=
  (loc_of_co _).symm.trans (congrArg _ (funext fun a => by rw [loc_co_map, loc_co_of]))

theorem sol_co_map (P : Sol F n B) (a) : (P.map f).co a = f (P.co a) := by cases a <;> simp [Sol.co, loc_co_map, val_map]
theorem sol_co_of (c : SCo F n → B) (a) : (Sol.of c).co a = c a := by cases a <;> simp [Sol.co, Sol.of, loc_co_of, val_of]
theorem sol_of_co (P : Sol F n B) : Sol.of P.co = P := by simp [Sol.co, Sol.of, loc_of_co, of_val]
theorem sol_map_of (c : SCo F n → B) : (Sol.of c).map f = .of fun a => f (c a) :=
  (sol_of_co _).symm.trans (congrArg _ (funext fun a => by rw [sol_co_map, sol_co_of]))

theorem dat_co_map (P : Dat F n B) (a) : (P.map f).co a = f (P.co a) := by cases a <;> simp [Dat.co, par_co_map]
theorem dat_co_of (c : TCo F n → B) (a) : (Dat.of c).co a = c a := by cases a <;> simp [Dat.co, Dat.of, par_co_of]
theorem dat_of_co (P : Dat F n B) : Dat.of P.co = P := by simp [Dat.co, Dat.of, par_of_co]
theorem dat_map_of (c : TCo F n → B) : (Dat.of c).map f = .of fun a => f (c a) :=
  (dat_of_co _).symm.trans (congrArg _ (funext fun a => by rw [dat_co_map, dat_co_of]))

theorem blk_co_map (P : Blk D B) (a) : (P.map f).co a = f (P.co a) := by cases a <;> simp [Blk.co, Matrix.one_apply]
theorem blk_co_of (c : BlockCoordinate D → B) (a) : (Blk.of c).co a = c a := by cases a <;> simp [Blk.co, Blk.of]
theorem blk_of_co (P : Blk D B) : Blk.of P.co = P := by ext <;> simp [Blk.co, Blk.of]
theorem blk_map_of (c : BlockCoordinate D → B) : (Blk.of c).map f = .of fun a => f (c a) :=
  (blk_of_co _).symm.trans (congrArg _ (funext fun a => by rw [blk_co_map, blk_co_of]))
end coords

theorem map_a (f : B →+* B') (g : El n B) (j) : f (g.a t j) = (g.map f).a (f ∘ t) j := by simp [El.a, map_minor]

section map
variable [IsLocalRing B] [IsLocalRing B'] (f : B →+* B') [IsLocalHom f]
theorem hom_map (h : IsHom t x) : IsHom (f ∘ t) fun g => (x g).map f :=
  ⟨by simp [h.one], fun _ _ => by rw [h.mul, map_groupMul], fun a => by simpa only [val_map] using (h.cont a).localHom f⟩
theorem char_map {v : F.Prime} {δ : Dec v → B} (h : IsChar δ) : IsChar fun g => f (δ g) :=
  ⟨fun _ _ => by rw [h.mul, map_mul], h.cont.localHom f, fun g m => by rw [h.tors g m, map_one]⟩
theorem loc_map {P : Loc F n B} (h : IsLoc P) : IsLoc (P.map f) :=
  ⟨fun v i => char_map f (h.chr v i), fun v => hom_map f (h.comp v), fun v g m => ⟨by simpa [f.map_det, map_toMat] using! congrArg f (h.tors v g m).1,
    fun j => by simpa [map_a] using! congrArg f ((h.tors v g m).2 j)⟩⟩
theorem sol_map {P : Sol F n B} (h : IsSol S P) : IsSol S (P.map f) :=
  ⟨loc_map f h.1, hom_map f h.rep, fun g m => by simp [h.unr g m], fun v => by simp [Sol.map, Loc.map, h.chart, Matrix.map_add, map_orderPolyShift],
    fun v m => funext fun i => by simp [h.η_zero v m], fun v g => by simpa only [map_groupMul] using! congrArg (El.map f) (h.frame v g)⟩
end map

theorem blk_map [IsScal p O] [IsLocalRing B] [IsLocalRing B'] [Algebra O B] [Algebra O B'] (f : B →ₐ[O] B') (l : IsLocalHom f.toRingHom) {P : Blk D B}
    (h : IsBlk O P) : IsBlk O (P.map f) :=
  ⟨fun v i => char_map f.toRingHom (h.chr v i), fun v g i k a b => (congrArg f (h.wt v g i k a b)).trans (f.commutes _),
    fun v g k => (congrArg f.mapMatrix (h.mul v g k)).trans (map_mul ..), fun v i k => (h.cont v i k).localHom f.toRingHom⟩

namespace Sep
variable {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] {f : ∀ i, B →+* C i} (s : Sep f)
include s
theorem mat {x y : Mat n B} (e : ∀ i, x.map (f i) = y.map (f i)) : x = y := Matrix.ext fun a k => s.eq fun i => congrFun₂ (e i) a k
theorem el {x y : El n B} (e : ∀ i, x.map (f i) = y.map (f i)) : x = y :=
  El.ext (s.mat fun i => congrArg El.y (e i)) (funext fun j => s.eq fun i => congrFun (congrArg El.e (e i)) j)
theorem hom (h : ∀ i, IsHom (f i ∘ t) fun g => (x g).map (f i)) : IsHom t x :=
  ⟨s.el fun i => by simpa using (h i).one, fun g k => s.el fun i => ((h i).mul g k).trans (map_groupMul ..).symm,
    fun a => s.cont fun i => by simpa only [val_map] using (h i).cont a⟩
theorem char {v : F.Prime} {δ : Dec v → B} (h : ∀ i, IsChar fun g => f i (δ g)) : IsChar δ :=
  ⟨fun g k => s.eq fun i => by simpa using (h i).mul g k, s.cont fun i => (h i).cont, fun g m => s.eq fun i => by simpa using (h i).tors g m⟩
theorem loc {P : Loc F n B} (h : ∀ i, IsLoc (P.map (f i))) : IsLoc P :=
  ⟨fun v k => s.char fun i => (h i).chr v k, fun v => s.hom fun i => (h i).comp v, fun v g m =>
    ⟨s.eq fun i => by simpa [(f i).map_det, map_toMat] using! ((h i).tors v g m).1, fun j => s.eq fun i => by simpa [map_a] using! ((h i).tors v g m).2 j⟩⟩
theorem sol {P : Sol F n B} (h : ∀ i, IsSol S (P.map (f i))) : IsSol S P :=
  ⟨s.loc fun i => (h i).1, s.hom fun i => (h i).rep, fun g m => s.el fun i => by simpa using (h i).unr g m,
    fun v => s.mat fun i => by simpa [Sol.map, Loc.map, Matrix.map_add, map_orderPolyShift] using (h i).chart v,
    fun v m => funext fun a => s.eq fun i => by simpa using congrFun ((h i).η_zero v m) a, fun v g => s.el fun i => by simpa only [map_groupMul] using! (h i).frame v g⟩
end Sep

theorem hom_one : IsHom t fun _ : G => 1 := ⟨rfl, by simp, fun _ => .const _⟩
theorem char_one {v : F.Prime} : IsChar fun _ : Dec v => (1 + 0 : B) := ⟨by simp, .const _, by simp⟩
theorem loc_zero : IsLoc (.of fun _ : LCo F n => (0 : B)) := ⟨fun _ _ => char_one, by simp [Loc.of, of_zero, hom_one], by simp [Loc.of, of_zero]⟩
theorem sol_zero : IsSol S (.of fun _ : SCo F n => (0 : B)) := by
  refine ⟨loc_zero, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩ <;> simp [Sol.of, Loc.of, of_zero, hom_one, orderPolyShift]

variable (p) in
def Gens (s : Set G) : Prop := ∀ u : G → ZMod p, (∀ g h, u (g * h) = u g + u h) → Continuous u → (∀ g ∈ s, u g = 0) → ∀ g, u g = 0

omit [TopologicalSpace G] in
theorem exists_test {ι : Type} [Finite ι] (u : ι → G → ZMod p) : ∃ s : Set G, Finite s ∧ ∀ i, (∀ g ∈ s, u i g = 0) → ∀ g, u i g = 0 :=
  ⟨.range fun i => Classical.epsilon (u i · ≠ 0), inferInstance, fun i h g => by_contra fun n => Classical.epsilon_spec (p := (u i · ≠ 0)) ⟨g, n⟩ (h _ ⟨i, rfl⟩)⟩

theorem gens_dec (v : F.Prime) : ∃ s : Set (Dec v), Finite s ∧ Gens p s := by
  have := LocalFinite.finite_chars F.K v.place
  refine (exists_test fun (c : ↥(v.place.D ⊓ F.K.toSubgroup) →ₜ* Multiplicative (ZMod p)) (g : Dec v) => (c ⟨g.1.1, g.2, g.1.2⟩).toAdd).imp fun s h =>
    ⟨h.1, fun u m c => ?_⟩
  let e (g : ↥(v.place.D ⊓ F.K.toSubgroup)) : Dec v := ⟨⟨g, g.2.2⟩, g.2.1⟩
  exact h.2 ⟨.mk' (fun g => .ofAdd (u (e g))) fun a b => m (e a) (e b), c.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩

theorem gens_lev (S : F.Lev) : ∃ s : Set F.G, Finite s ∧ Gens p (s ∪ inertiaOff F.G S.set) := by
  have := S.finite_homs_of (A := ZMod p) Fld.zpFinite_zmod
  have : Finite (S.homs (ZMod p)) := Module.finite_of_finite (ZMod p)
  exact (exists_test fun c : S.homs (ZMod p) => c.1).imp fun s h => ⟨h.1, fun u m c z =>
    h.2 ⟨u, S.mem_homs_zmod.2 ⟨m, c, fun w a g b => z g (.inr ⟨w, a, b⟩)⟩⟩ fun g a => z g (.inl a)⟩

section rigid
variable [IsLocalRing B] {s : Set G} (ch : (p : B) = 0) (nil : maximalIdeal B ^ 2 = ⊥)
include nil
theorem mul_eq {a b : B} (x : a ∈ maximalIdeal B) (y : b ∈ maximalIdeal B) : a * b = 0 := ((sq _).symm.trans nil).le (Ideal.mul_mem_mul x y)
include ch

theorem Gens.add (h : Gens p s) {u : G → B} (c : IsCont B u) (z : ∀ g ∈ s, u g = 0) (m : ∀ g h, u (g * h) = u g + u h) (g) : u g = 0 := by
  have _ : Module (ZMod p) B := AddCommGroup.zmodModule (by simp [ch])
  have k {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : V) := Module.forall_dual_apply_eq_zero_iff (ZMod p) v
  exact (k (u g)).1 fun l => h (l ∘ u) (by simp [m]) ((smooth nil c).comp l).continuous (fun g a => by simp [z g a]) g

theorem Gens.char {v : F.Prime} {s : Set (Dec v)} (h : Gens p s) {δ : Dec v → B} (c : IsChar δ) (m : ∀ g, δ g - 1 ∈ maximalIdeal B) (z : ∀ g : s, δ g - 1 = 0) :
    ∀ g, δ g - 1 = 0 :=
  h.add ch nil (c.cont.sub (.const 1)) (fun g a => z ⟨g, a⟩) fun g k => by linear_combination c.mul g k + mul_eq nil (m g) (m k)

theorem Gens.mat (h : Gens p s) {y : G → Mat n B} (c : ∀ i k, IsCont B (y · i k)) (mul : ∀ g k, y (g * k) = triangularAlgebraMul t (y g) (y k))
    (m : ∀ g i k, (y g - 1) i k ∈ maximalIdeal B) (i k) (z : ∀ g ∈ s, (y g - 1) i k = 0) : ∀ g, (y g - 1) i k = 0 :=
  h.add (u := fun g => (y g - 1) i k) ch nil ((c i k).sub (.const _)) z fun a b => by
    have e (x y : Mat n B) : triangularAlgebraMul t (x + 1) (y + 1) - 1 = x + y + triangularAlgebraMul t x y := by simp only [orderMul_add, add_orderMul, one_orderMul, orderMul_one]; abel
    simpa only [sub_add_cancel, ← mul, Matrix.add_apply, orderMul_apply t (y a - 1), mul_assoc, mul_eq nil (m _ _ _) (m _ _ _), mul_zero, Finset.sum_const_zero, add_zero]
      using congrFun₂ (e (y a - 1) (y b - 1)) i k

theorem Gens.hom (h : Gens p s) (c : IsHom t x) (m : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal B) (z : ∀ (g : s) (a : ElementCoordinate n), a.val (x g) = 0) (g) (a : ElementCoordinate n) :
    a.val (x g) = 0 := by
  have y i k := h.mat (y := fun g => (x g).y) ch nil (fun i k => by simpa [ElementCoordinate.val] using (c.cont (.y i k)).add (.const ((1 : Mat n B) i k)))
    (fun g k => congrArg El.y (c.mul g k)) (fun g i k => m g (.y i k)) i k fun g a => z ⟨g, a⟩ (.y i k)
  obtain ⟨i, k⟩ | j := a
  · exact y i k g
  have y g : (x g).y = 1 := Matrix.ext fun i k => sub_eq_zero.1 (y i k g)
  refine h.add ch nil (c.cont _) (fun g a => z ⟨g, a⟩ _) (fun a b => ?_) g
  have : (x a).e j * (x b).e j = 0 := mul_eq nil (m a (.e j)) (m b (.e j))
  simp [ElementCoordinate.val, c.mul, groupLaw₂, y, defect_one, mul_assoc, this, add_comm]
end rigid

variable (p) in
def Rigid {σ : Type} {X : Type → Type} (co : ∀ B [CommRing B], X B → σ → B) (Φ : ∀ B [CommRing B], X B → Prop) : Prop :=
  ∃ s : Finset σ, ∀ B [CommRing B] [IsLocalRing B] (P : X B), (p : B) = 0 → maximalIdeal B ^ 2 = ⊥ → (∀ i, co B P i ∈ maximalIdeal B) → Φ B P →
    (∀ i ∈ s, co B P i = 0) → ∀ i, co B P i = 0

local macro "finitely" : term => `(Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, Univ.ev_mem, implies_true, and_self]))

variable (F n D S)

theorem rigid_par : Rigid p (fun B _ (P : Par F n B) => P.co) fun _ _ P => ∀ v i, IsChar fun g => P.δ v g i := by
  choose s _ h using fun v : WildPrime F => gens_dec v.1
  obtain ⟨C, w, δ⟩ : ∃ C : Finset (PCo F n), .w ∈ C ∧ ∀ v (g : s v) i, .δ v g i ∈ C := finitely
  exact ⟨C, fun B _ _ P ch nil m k z => fun | .w => z _ w | .δ v g i => (h v).char ch nil (k v i) (fun g => m (.δ v g i)) (fun g => z _ (δ v g i)) g⟩

theorem rigid_loc : Rigid p (fun B _ (P : Loc F n B) => P.co) fun _ _ => IsLoc := by
  choose s _ h using fun v : WildPrime F => gens_dec v.1
  obtain ⟨A, r⟩ := rigid_par n F
  obtain ⟨C, w, t, c⟩ : ∃ C : Finset (LCo F n), (∀ a : A, .par a ∈ C) ∧ (∀ j, .t j ∈ C) ∧ ∀ v (g : s v) a, .c v g a ∈ C := finitely
  exact ⟨C, fun B _ _ P ch nil m k z => fun
    | .par a => r B P.1 ch nil (fun a => m (.par a)) k.chr (fun a b => z _ (w ⟨a, b⟩)) a
    | .t j => z _ (t j)
    | .c v g a => (h v).hom ch nil (k.comp v) (fun g a => m (.c v g a)) (fun g a => z _ (c v g a)) g a⟩

theorem rigid_sol : Rigid p (fun B _ (P : Sol F n B) => P.co) fun _ _ => IsSol S := by
  obtain ⟨s, _, h⟩ := gens_lev S
  obtain ⟨A, r⟩ := rigid_loc n F
  obtain ⟨C, w, x, η, j⟩ : ∃ C : Finset (SCo F n), (∀ a : A, .loc a ∈ C) ∧ (∀ (g : s) a, .x g a ∈ C) ∧
    (∀ (v : S.primes.subtype (¬ Wild ·)) i, .η v i ∈ C) ∧ ∀ v a, .j v a ∈ C := finitely
  exact ⟨C, fun B _ _ P ch nil m k z => fun
    | .loc a => r B P.1 ch nil (fun a => m (.loc a)) k.1 (fun a b => z _ (w ⟨a, b⟩)) a
    | .x g a => h.hom ch nil k.rep (fun g a => m (.x g a)) (fun g a => g.2.elim (fun b => z _ (x ⟨g, b⟩ a)) fun b => eq_one.1 (k.unr g b) a) g a
    | .η v i => if a : v.1 ∈ S.primes then z _ (η ⟨v, Finset.mem_subtype.2 a⟩ i) else congrFun (k.η_zero v a) i
    | .j v a => z _ (j v a)⟩

variable (O) [IsScal p O]

theorem problem_par : IsProblem p fun _ _ _ (f : Ser O (PCo F n) →ₐ[O] _) => ∀ v i, IsChar fun g => f (1 + Ser.X O (.δ v g i)) where
  map g _ h v i := char_map g.toRingHom (h v i)
  sep _ s h v k := s.char fun i => h i v k
  triv f _ z v i := by simpa only [map_add, map_one, z] using char_one
  rigid := (rigid_par n F).imp fun s r B _ _ _ f => by simpa only [par_co_map, par_co_of] using! r B ((Par.of (Ser.X O)).map f)

theorem problem_loc : IsProblem p fun _ _ _ (f : 𝕃 O F n →ₐ[O] _) => IsLoc ((uL O F n).map f) where
  map g _ h := (loc_map g.toRingHom h :)
  sep _ s h := s.loc h
  triv f _ z := by simpa only [uL, loc_map_of, z] using loc_zero
  rigid := (rigid_loc n F).imp fun s r B _ _ _ f => by simpa only [uL, loc_co_map, loc_co_of] using r B ((uL O F n).map f)

variable {F} in
theorem problem_sol : IsProblem p fun _ _ _ (f : 𝒰 O F n →ₐ[O] _) => IsSol S ((uS O F n).map f) where
  map g _ h := (sol_map g.toRingHom h :)
  sep _ s h := s.sol h
  triv f _ z := by simpa only [uS, sol_map_of, z] using sol_zero
  rigid := (rigid_sol n F S).imp fun s r B _ _ _ f => by simpa only [uS, sol_co_map, sol_co_of] using r B ((uS O F n).map f)

theorem epow_eq_one [Algebra O B] (ch : (p : B) = 0) (g : F.G) (h) : epow O g h = (1 : B) := by
  have := map_dvd ((algebraMap O B).comp (padicIntHom p O)) (F.mu _ (g ^ h).2)
  rw [map_natCast, ch, zero_dvd_iff, map_sub, map_one, sub_eq_zero] at this
  rwa [epow, ← map_zpow]

theorem problem_blk : IsProblem p fun _ _ _ (f : 𝔹 O D →ₐ[O] _) => IsBlk O ((uB O D).map f) where
  map g l h := (blk_map g l h :)
  sep f s h := ⟨fun v k => s.char fun i => (h i).chr v k, fun v g k e a b => s.eq fun i => ((h i).wt v g k e a b).trans ((f i).commutes _).symm,
    fun v a b => s.mat fun i => by rw [Matrix.map_mul]; exact (h i).mul v a b, fun v a b => s.cont fun i => (h i).cont v a b⟩
  triv {B} _ _ f ch z := by
    simp only [uB, blk_map_of, z]
    exact ⟨fun _ _ => char_one, fun _ _ _ _ _ _ => (add_zero _).trans (epow_eq_one _ O ch ..).symm,
      fun _ _ _ => show (1 + 0 : Mat _ B) = (1 + 0) * (1 + 0) by simp, fun _ i k => .const ((1 + 0 : Mat _ B) i k)⟩
  rigid := by
    suffices r : Rigid p (fun B _ (P : Blk D B) => P.co) fun B _ P => ∃ _ : Algebra O B, IsBlk O P from r.imp fun s r B _ _ _ f ch nil m k => by
      have := fun m => r B _ ch nil m ⟨_, k⟩
      simp only [uB, blk_co_map, blk_co_of] at this
      exact this m
    choose s _ h using fun v : DistinguishedWildPrimes D => gens_dec v.1.1
    obtain ⟨C, w, δ, c⟩ : ∃ C : Finset (BlockCoordinate D), .w ∈ C ∧ (∀ v (g : s v) i, .δ v g i ∈ C) ∧ ∀ v (g : s v) i k, .c v g i k ∈ C := finitely
    exact ⟨C, fun B _ _ P ch nil m ⟨_, k⟩ z => fun
      | .w => z _ w
      | .δ v g i => (h v).char ch nil (k.chr v i) (fun g => m (.δ v g i)) (fun g => z _ (δ v g i)) g
      | .c v g i j => (h v).mat (t := 1) (y := P.c v) ch nil (k.cont v) (fun _ _ => by ext; simp [k.mul, orderMul_apply, cst, Matrix.mul_apply])
          (fun g i k => m (.c v g i k)) i j (fun g a => z _ (c v ⟨g, a⟩ i j)) g⟩

theorem locs_eq_ideal_isLoc : locs O F n = ideal fun _ _ _ f => IsLoc ((uL O F n).map f) := by simp only [uL, loc_map_of]; rfl
variable {F}
theorem sols_def : sols O n S = ideal fun _ _ _ f => IsSol S ((uS O F n).map f) := by simp only [uS, sol_map_of]; rfl

variable {n S}

def toHom (h : IsHom t x) : G →* TriangularMonoid t := ⟨⟨fun g => TriangularMonoid.of _ (x g), h.one⟩, h.mul⟩

theorem coe_ker (h : IsHom t x) : ((toHom h).ker : Set G) = ⋂ a : ElementCoordinate n, {g | a.val (x g) = 0} := Set.ext fun g => (eq_one (g := x g)).trans (by simp)

theorem sol_mono {P : Sol F n B} (h : IsSol S P) (l : S ≤ T) : IsSol T P :=
  { h with unr := fun g ⟨w, a, b⟩ => h.unr g ⟨w, mt (l ·) a, b⟩, η_zero := fun v a => h.η_zero v fun m => a (T.mem_primes.2 (l (S.mem_primes.1 m))) }

open Univ in
theorem sol_lower [IsNoetherianRing B] {P : Sol F n B} (h : IsSol T P) (l : S.DeepLE T)
    (H : ∀ v : TamePrime F, v.1 ∈ T.primes → v.1 ∉ S.primes → P.η v = 0 ∧ (P.x (tau v.1)).e = 0) : IsSol S P := by
  refine { h with unr := ?_, η_zero := fun v a => if t : v.1 ∈ T.primes then (H v t a).1 else h.η_zero v t }
  rintro g ⟨w, s, i⟩
  by_cases t : w ∈ T; swap
  · exact h.unr g ⟨w, t, i⟩
  have s' := mt prime_mem.1 s
  have d : Deep (F.prime w) := l.deep _ (T.mem_primes.1 (prime_mem.2 t)) (mt S.mem_primes.2 s')
  obtain ⟨a, c⟩ := H ⟨_, not_wild s'⟩ (prime_mem.2 t) s'
  let m : F.G := ⟨_, F.mover_mem w⟩
  have cl : IsClosed ((toHom h.rep).ker.map F.G.subtype : Set (𝔾 p)) :=
    F.K.isClosed.isClosedMap_subtype_val _ ((congrArg IsClosed (Rep.coe_ker h.rep)).mpr (isClosed_iInter fun a => (h.rep.cont a).isClosed_zero))
  have one : P.x (tau (F.prime w)) = 1 := El.ext (by simp [h.chart ⟨_, not_wild s'⟩, a, orderPolyShift]) c
  have := d.marked.isTau.I_le (K := F.K) d.1 cl ⟨tau (F.prime w), one, rfl⟩
    (x := F.G.subtype (m * g * m⁻¹)) (Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i, (m * g * m⁻¹).2⟩)
  rwa [Subgroup.mem_map_iff_mem F.G.subtype_injective, (toHom h.rep).normal_ker.mem_comm_iff, inv_mul_cancel_left] at this

theorem eq_one_of_pow [IsLocalRing B] {r : ℕ} (nil : maximalIdeal B ^ r = ⊥) (h : IsHom t x) {g : G} (res : ∀ a : ElementCoordinate n, a.val (x g) ∈ maximalIdeal B) {m : ℕ}
    (u : IsUnit (m : B)) (e : x (g ^ m) = 1) : x g = 1 := by
  have y1 : (x g).y = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, (x g).y = 1 + d := ⟨_, (add_sub_cancel _ _).symm⟩
    let I : Ideal B := .span (Set.range fun a : _ × _ => d a.1 a.2)
    have dI (i k) : d i k ∈ I := Ideal.subset_span ⟨(i, k), rfl⟩
    have K (m : ℕ) : ∃ c : Mat n B, (x (g ^ m)).y = 1 + c ∧ ∀ i k, c i k - m * d i k ∈ I * I := by
      induction m with
      | zero => exact ⟨0, by simp [h.one], by simp⟩
      | succ m ih =>
        obtain ⟨c, e, H⟩ := ih
        refine ⟨c + d + triangularAlgebraMul t c d, by simp only [pow_succ, h.mul, groupMul_y_eq_algebraMul, e, hd, orderMul_add, add_orderMul, one_orderMul, orderMul_one]; abel, fun i k => ?_⟩
        have : triangularAlgebraMul t c d i k ∈ I * I := Ideal.sum_mem (t := .univ) _ fun a _ => Ideal.mul_mem_mul (I.mul_mem_left (cst t i a k)
          ((Submodule.sub_mem_iff_left I (I.mul_mem_left m (dI i a))).1 (Ideal.mul_le_left (H i a)))) (dI a k)
        convert add_mem (H i k) this using 1
        simp; ring
    obtain ⟨c, e', H⟩ := K m
    obtain rfl : c = 0 := by simpa [e] using e'
    have le : I ≤ maximalIdeal B := Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by simpa [ElementCoordinate.val, hd] using res (.y a.1 a.2))
    have := Univ.eq_bot_of_le_sq ((Ideal.pow_right_mono le r).trans nil.le) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by
      simpa [Ideal.unit_mul_mem_iff_mem _ u] using H a.1 a.2))
    rw [hd, add_eq_left]
    exact Matrix.ext fun i k => this.le (dI i k)
  refine El.ext y1 (funext fun j => ?_)
  have K (m : ℕ) : (x (g ^ m)).y = 1 ∧ ∃ c, (x (g ^ m)).e j = (m + (x g).e j * c) * (x g).e j := by
    induction m with
    | zero => exact ⟨by simp [h.one], 0, by simp [h.one]⟩
    | succ m ih =>
      obtain ⟨e, c, H⟩ := ih
      refine ⟨by simp [pow_succ, h.mul, e, y1], c - t j * (m + (x g).e j * c), ?_⟩
      simp [pow_succ, h.mul, e, y1, groupLaw₂, defect_one, H]; ring
  obtain ⟨-, c, H⟩ := K m
  have t : IsNilpotent ((x g).e j) := ⟨r, nil.le (Ideal.pow_mem_pow (res (.e j)) r)⟩
  rw [e] at H
  exact (((Commute.all _ c).isNilpotent_mul_right t).isUnit_add_left_of_commute u (.all _ _)).mul_right_eq_zero.1 H.symm

theorem galPExt [IsLocalRing B] {r : ℕ} (nil : maximalIdeal B ^ r = ⊥) {x : F.G → El n B} (h : IsHom t x) (hp : (p : B) ∈ maximalIdeal B)
    (res : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal B) : IsGalPExt p F.G ((toHom h).ker.map F.G.subtype) := by
  have o : IsOpen ((toHom h).ker : Set F.G) := coe_ker h ▸ isOpen_iInter_of_finite fun a => (smooth nil (h.cont a)).isOpen_fiber _
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.index_ne_zero_of_finite (H := (toHom h).ker)) p (Fact.out : p.Prime).ne_one
  have u := ((((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm).cast (R := B)).pow_left (m := r)
  rw [show (p : B) ^ r = 0 from nil.le (Ideal.pow_mem_pow hp r), isCoprime_zero_left] at u
  refine ⟨F.K.isOpen.isOpenMap_subtype_val _ o, Subgroup.map_subtype_le _, ?_, a, fun g hg => ⟨⟨g, hg⟩ ^ p ^ a, eq_one_of_pow nil h (res _) u ?_, rfl⟩⟩
  · rintro g hg _ ⟨u, hu, rfl⟩
    exact ⟨_, (toHom h).normal_ker.conj_mem u hu ⟨g, hg⟩, rfl⟩
  · rw [← pow_mul, ← e]; exact (toHom h).ker.pow_index_mem _

theorem dat_map (P : Sol F n B) (f : B →+* B') : (P.map f).dat = P.dat.map f := by
  refine congrArg (Dat.mk _ _) (funext₂ fun v i => .trans ?_ (Polynomial.coeff_map (p := (P.mat (frob v.1) - 1).charpoly) f _))
  rw [← Matrix.charpoly_map]
  simp [Sol.mat, Matrix.map_sub, map_toMat, Loc.map]

theorem dat_mem {I : Ideal B} {P : Sol F n B} (h : ∀ a, P.co a ∈ I) : ∀ a, P.dat.co a ∈ I
  | .par a => h (.loc (.par a))
  | .η v i => h (.η v i)
  | .a v i => by
    have : (P.map (Ideal.Quotient.mk I)).x (frob v.1) = 1 := eq_one.2 fun a => (val_map ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 (h (.x _ a)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← dat_co_map, ← dat_map]
    simp only [Dat.co, Sol.dat, Sol.mat, this]
    simp [i.2.ne]

theorem block_mem {I : Ideal B} {P : Loc D.K n B} (h : ∀ a, P.co a ∈ I) {b} (le : b + 2 * D.b ≤ n) : ∀ a, (P.block D b).co a ∈ I
  | .w => h (.par .w)
  | .δ v g i => h (.par (.δ v g _))
  | .c v g i k => by
    have e (i : Fin (2 * D.b + 1)) : (sh (n := n) b i).1 = b + i := Nat.mod_eq_of_lt (by omega)
    have e : sh (n := n) b i = sh b k ↔ i = k := by simp [Fin.ext_iff, e]
    have m := h (.c v g (.y (sh b i) (sh b k)))
    simp only [Loc.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply, e, Blk.co, Loc.block] at m ⊢
    obtain rfl | ne := eq_or_ne i k
    · cases up v.1.1 <;> simpa [toMat_apply] using m
    · rw [if_neg ne, sub_zero] at m ⊢; split_ifs <;> exact I.mul_mem_left _ m

end ArtinAllFields.EF.RankInduction₂.Rep
