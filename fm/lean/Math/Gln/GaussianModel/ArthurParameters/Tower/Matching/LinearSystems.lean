import Gln.GaussianModel.Ramanujan.Averaging.CubeFaces
import Gln.GaussianModel.Ramanujan.Lifting.NineLemma
import Gln.GaussianModel.Ramanujan.Sheaf.Abelian

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Average Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

variable {A B : Type*} [Category A] [Category B] {ι κ α : Type} [Fintype α]

section

variable [Preadditive A] [Preadditive B] {X P T : A} {Y : ι → A} {Z : κ → A}

def IsSum [Fintype ι] (p : ∀ i, P ⟶ Y i) : Prop := ∃ s : ∀ i, Y i ⟶ P, ∑ i, p i ≫ s i = 𝟙 _ ∧ (∀ i, s i ≫ p i = 𝟙 _) ∧ ∀ i j, i ≠ j → s i ≫ p j = 0

namespace IsSum

variable [Fintype ι] {p : ∀ i, P ⟶ Y i} (h : IsSum p)
include h

theorem map (F : A ⥤ B) [F.Additive] : IsSum fun i => F.map (p i) :=
  let ⟨s, a, b, c⟩ := h
  ⟨fun i => F.map (s i), by simpa using F.congr_map a, fun i => by simpa using F.congr_map (b i), fun i j n => by simpa using F.congr_map (c i j n)⟩

theorem ext {f g : T ⟶ P} (e : ∀ i, f ≫ p i = g ≫ p i) : f = g := by
  obtain ⟨s, a, -⟩ := h
  rw [← cancel_mono (𝟙 _), ← a]; simp only [comp_sum, reassoc_of% e]

theorem lift (f : ∀ i, T ⟶ Y i) : ∃ g, ∀ i, g ≫ p i = f i :=
  let ⟨s, _, b, c⟩ := h
  ⟨∑ i, f i ≫ s i, fun i => by rw [sum_comp, Fintype.sum_eq_single i fun j n => by simp [c j i n]]; simp [b]⟩

end IsSum

theorem isSum_biproduct [Fintype ι] (Y : ι → A) [HasBiproduct Y] : IsSum (biproduct.π Y) := ⟨_, biproduct.total, by simp, fun _ _ => biproduct.ι_π_ne _⟩

structure Solves (σ : α → κ → ι) (u : ∀ i, X ⟶ Y i) (v : ∀ a k, Y (σ a k) ⟶ Z k) : Prop where
  zero (k) : ∑ a, u (σ a k) ≫ v a k = 0
  ext {T : A} (x : T ⟶ X) : (∀ i, x ≫ u i = 0) → x = 0
  lift {T : A} (y : ∀ i, T ⟶ Y i) : (∀ k, ∑ a, y (σ a k) ≫ v a k = 0) → ∃ x, ∀ i, x ≫ u i = y i

structure Glued {Y Z : A} (u : ι → (X ⟶ Y)) (v : ι → (Y ⟶ Z)) : Prop where
  comm (i j) : u j ≫ v i = u i ≫ v j
  ext {T : A} {x y : T ⟶ X} : (∀ i, x ≫ u i = y ≫ u i) → x = y
  lift {T : A} (y : ι → (T ⟶ Y)) : (∀ i j, y j ≫ v i = y i ≫ v j) → ∃ x, ∀ i, x ≫ u i = y i

theorem glued_iff {Y Z : A} {u : ι → (X ⟶ Y)} {v : ι → (Y ⟶ Z)} (F : A ⥤ B) [F.Additive] : Glued (fun i => F.map (u i)) (fun i => F.map (v i)) ↔
    Solves (fun a (k : ι × ι) => cond a k.2 k.1) (fun i => F.map (u i)) fun a k => F.map (cond a (v k.1) (-v k.2)) :=
  ⟨fun h => ⟨fun k => by simpa [add_neg_eq_zero] using h.comm k.1 k.2, fun x z => h.ext (by simpa), fun y z => h.lift y (by simpa [add_neg_eq_zero] using z)⟩,
    fun h => ⟨by simpa [add_neg_eq_zero] using h.zero, fun e => sub_eq_zero.1 (h.ext _ (by simp [e])), fun y z => h.lift y (by simpa [add_neg_eq_zero])⟩⟩

theorem solves_iff [Fintype ι] [Fintype κ] {C : Type*} [Category C] [Abelian C] {σ : α → κ → ι} {u : ∀ i, X ⟶ Y i} {v : ∀ a k, Y (σ a k) ⟶ Z k} {Q : A}
    {p : ∀ i, P ⟶ Y i} {q : ∀ k, Q ⟶ Z k} (hp : IsSum p) (hq : IsSum q) {f g} (hf : ∀ i, f ≫ p i = u i) (hg : ∀ k, g ≫ q k = ∑ a, p _ ≫ v a k)
    (F : A ⥤ C) [F.Additive] : Solves σ (fun i => F.map (u i)) (fun a k => F.map (v a k)) ↔ Mono (F.map f) ∧ Lift.Exact (F.map f) (F.map g) := by
  obtain rfl := funext hf
  have key {T} (y : T ⟶ _) : y ≫ F.map g = 0 ↔ ∀ k, ∑ a, y ≫ F.map (p _) ≫ F.map (v a k) = 0 := by
    simp only [← comp_sum, ← F.map_comp, ← F.map_sum, ← hg]
    exact ⟨fun h => by simp [reassoc_of% h], fun h => (hq.map F).ext (by simpa using h)⟩
  refine ⟨fun h => ⟨mono_of_cancel_zero _ fun x z => h.ext x (by simp [reassoc_of% z]), (key _).2 (by simpa using h.zero), ?_⟩,
    fun ⟨_, w, e⟩ => ⟨by simpa using (key _).1 w, fun x z => zero_of_comp_mono (F.map f) ((hp.map F).ext (by simpa using z)), fun y z => ?_⟩⟩
  · refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T y z => ?_
    obtain ⟨x, e⟩ := h.lift (fun i => y ≫ F.map (p i)) (by simpa using (key y).1 z)
    exact ⟨T, 𝟙 _, inferInstance, x, (hp.map F).ext fun i => by simpa using (e i).symm⟩
  · obtain ⟨t, q⟩ := (hp.map F).lift y
    obtain ⟨x, (h : x ≫ F.map f = t)⟩ := e.lift' t ((key t).2 (by simpa only [reassoc_of% q]))
    exact ⟨x, by simpa [reassoc_of% h]⟩

end

variable [Abelian A] [Abelian B] {X Y Z : A}

theorem leftExact_map {f : X ⟶ Y} {g : Y ⟶ Z} (h : Mono f ∧ Lift.Exact f g) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] :
    Mono (F.map f) ∧ Lift.Exact (F.map f) (F.map g) :=
  let ⟨m, _, e⟩ := h
  ⟨inferInstance, _, e.map_of_mono_of_preservesKernel F m inferInstance⟩

theorem Glued.map [Fintype ι] {u : ι → (X ⟶ Y)} {v : ι → (Y ⟶ Z)} (h : Glued u v) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] :
    Glued (fun i => F.map (u i)) fun i => F.map (v i) :=
  have p := isSum_biproduct fun _ : ι => Y
  have q := isSum_biproduct fun _ : ι × ι => Z
  (glued_iff F).2 <| (solves_iff p q (biproduct.lift_π _) (biproduct.lift_π _) F).2 <|
    leftExact_map ((solves_iff p q (biproduct.lift_π _) (biproduct.lift_π _) (𝟭 A)).1 ((glued_iff (𝟭 A)).1 h)) F

variable {G R σ : Type} [AddCommGroup G] [Ring R] [SetLike σ R] {𝒜 : G → σ}

abbrev GluedAt {A : Type*} [Category A] [Preadditive A] (x : ι → R) (a b c : G) (E : GrMod 𝒜 A) : Prop :=
  Glued (fun i => E.act a b (x i)) fun i => E.act b c (x i)

theorem gluedAt_face {s : ℕ} {v : Descent.Cube s} {F : Frame s (GrMod 𝒜 A)} {N} {f : F.Fork v N} (h : f.Universal) {x : ι → R} {a b c : G}
    (M : ∀ d, GluedAt x a b c (F.M d)) (J : ∀ d, GluedAt x a b c (F.J d)) (W : ∀ e, GluedAt x a b c (F.W e)) : GluedAt x a b c N := by
  have key {d T} {y z : T ⟶ N.obj d} (p : ∀ {E}, GluedAt x a b c E → ∀ u : N ⟶ E, y ≫ u.app d = z ≫ u.app d) : y = z :=
    (h.map (GrMod.eval 𝒜 A d)).ext (fun d => p (M d) _) fun e => p (W e) _
  refine ⟨fun i j => key fun g u => ?_, fun e => key fun g u => g.ext fun i => ?_, fun {T} y e => ?_⟩
  · simp only [Category.assoc, u.comm, u.comm_assoc, g.comm i j]
  · simp only [Category.assoc, ← u.comm, reassoc_of% e]
  choose l eq using fun {E} (g : GluedAt x a b c E) (u : N ⟶ E) => g.lift (y · ≫ u.app b) fun i j => by
    simp only [Category.assoc, ← u.comm, reassoc_of% e i j]
  have comm {E E' H} (g : GluedAt x a b c E) (g' : GluedAt x a b c E') (j : GluedAt x a b c H) {u : N ⟶ E} {u' : N ⟶ E'} {w : E ⟶ H} {w'}
      (q : u ≫ w = u' ≫ w') : l g u ≫ w.app a = l g' u' ≫ w'.app a := j.ext fun i => by
    simp only [Category.assoc, ← w.comm, ← w'.comm, reassoc_of% eq]; exact _ ≫= GrMod.congr_app q b
  obtain ⟨z, m, w⟩ := (h.map (GrMod.eval 𝒜 A a)).lift ⟨fun d => l (M d) (f.m d), fun e => l (W e) (f.w e), fun e => comm _ _ (J _) (f.src e),
    fun e => comm _ _ (J _) (f.tgt e)⟩
  have last {E} (g : GluedAt x a b c E) (u : N ⟶ E) (z : T ⟶ N.obj a) (q : z ≫ u.app a = l g u) (i) : (z ≫ N.act a b (x i)) ≫ u.app b = y i ≫ u.app b := by
    rw [Category.assoc, u.comm, reassoc_of% q, eq]
  exact ⟨z, fun i => (h.map (GrMod.eval 𝒜 A b)).ext (fun d => last _ _ z (m d) i) fun e => last _ _ z (w e) i⟩

end

end ArthurParameters.Tower.Match
