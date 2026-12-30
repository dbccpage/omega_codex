import Gln.GaussianModel.Cohomology.Classes.Product.Defs

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory
variable {k K L : Type} [Field k] [Field K] [Field L] {X W : Variety k} {Y : Variety K} {Z : Variety L} {Λ Λ' Λ'' S N : Type} [Ring Λ] [Algebra k Λ]
  [Ring Λ'] [Algebra K Λ'] [Ring Λ''] [Algebra L Λ''] [Ring S] [Algebra k S] [Ring N] [Algebra k N] {ι κ : Type}

@[ext] structure Arrow (X : Variety k) (Λ : Type) [Ring Λ] [Algebra k Λ] (Y : Variety K) (Λ' : Type) [Ring Λ'] [Algebra K Λ'] where
  f : Map Y X
  φ : Λ →+* Λ'
  scalar (c : k) : ∃ c' : K, f.ring (algebraMap k _ c) = algebraMap K _ c' ∧ φ (algebraMap k _ c) = algebraMap K _ c'

namespace Arrow

@[simps] def of (f : Map W X) [h : f.Linear] (φ : Λ →ₐ[k] N) : Arrow X Λ W N := ⟨f, φ, fun c => ⟨c, h.commutes c, φ.commutes c⟩⟩

variable (θ : Arrow X Λ Y Λ') (η : Arrow Y Λ' Z Λ'')

@[simps] def comp : Arrow X Λ Z Λ'' := ⟨θ.f.comp η.f, η.φ.comp θ.φ, fun c => let ⟨d, a, b⟩ := θ.scalar c; by simpa [a, b] using η.scalar d⟩

theorem exists_ring : ∃ ρ : X.A ⊗[k] Λ →+* Y.A ⊗[K] Λ', ∀ a l, ρ (a ⊗ₜ l) = θ.f.ring a ⊗ₜ θ.φ l := by
  obtain ⟨ρ, e⟩ : ∃ ρ : X.A ⊗[k] Λ →+ Y.A ⊗[K] Λ', ∀ a l, ρ (a ⊗ₜ l) = θ.f.ring a ⊗ₜ θ.φ l :=
    ⟨liftAddHom (.mk' (fun a => .mk' (θ.f.ring a ⊗ₜ θ.φ ·) (by simp [tmul_add])) fun _ _ => by ext; simp [add_tmul]) fun c a l => by
      obtain ⟨d, p, q⟩ := θ.scalar c
      simp only [AddMonoidHom.mk'_apply, Algebra.smul_def, map_mul, p, q]
      simp only [← Algebra.smul_def, smul_tmul], fun _ _ => rfl⟩
  exact ⟨.mk' ⟨⟨ρ, by simp [Algebra.TensorProduct.one_def, e]⟩, fun x y => x.inductionOn (fun _ _ => y.inductionOn (by simp [e]) (by simp +contextual [mul_add]))
    (by simp +contextual [add_mul])⟩ ρ.map_add, e⟩

def ring : X.A ⊗[k] Λ →+* Y.A ⊗[K] Λ' := θ.exists_ring.choose

@[simp] theorem ring_tmul (a l) : θ.ring (a ⊗ₜ l) = θ.f.ring a ⊗ₜ θ.φ l := θ.exists_ring.choose_spec a l

theorem ring_ring (r) : η.ring (θ.ring r) = (θ.comp η).ring r := r.inductionOn (by simp) (by simp +contextual)

theorem ring_mem {g r} (h : r ∈ X.O.timesDeg Λ g) : θ.ring r ∈ Y.O.timesDeg Λ' (θ.f.deg g) :=
  Mod.times_induction (M := X.O) h (fun a m l => θ.ring_tmul a l ▸ Mod.tmul_mem_times (M := Y.O) (θ.f.map_mem m) _) fun x y a b => θ.ring.map_add x y ▸ add_mem a b

end Arrow

def scal (E : X.Rep Λ) : X.A ⊗[k] Λ →ₐ[X.A] Module.End X.A E := Algebra.TensorProduct.lift (Algebra.ofId ..) E.act fun a _ => Algebra.commutes a _

@[simp] theorem scal_tmul (E : X.Rep Λ) (a l m) : scal E (a ⊗ₜ l) m = a • E.act l m := rfl

theorem scal_mem {E : X.Rep Λ} {g h r m} (hr : r ∈ X.O.timesDeg Λ g) (hm : m ∈ E.deg h) : scal E r m ∈ E.deg (g + h) :=
  Mod.times_induction (M := X.O) hr (fun _ a l => E.smul_mem a (E.act_mem l hm)) fun x y a b => map_add (scal E) x y ▸ add_mem a b

variable (X Λ ι) in
@[ext] structure Pres where
  deg : X.G
  rels : Set (ι → X.A ⊗[k] Λ)
  homog : ∀ r ∈ rels, ∃ g, ∀ i, r i ∈ X.O.timesDeg Λ g

namespace Pres
variable (p : Pres X Λ ι) (q : Pres X Λ κ) (θ : Arrow X Λ Y Λ') (η : Arrow Y Λ' Z Λ'')

@[simps] def map : Pres Y Λ' ι := ⟨θ.f.deg p.deg, (fun r i => θ.ring (r i)) '' p.rels, Set.forall_mem_image.2 fun r m =>
  let ⟨_, h⟩ := p.homog r m; ⟨_, fun i => θ.ring_mem (h i)⟩⟩

open Classical in
@[simps deg] def box : Pres X Λ (ι × κ) where
  deg := p.deg + q.deg
  rels := .image2 (fun r j z => if z.2 = j then r z.1 else 0) p.rels .univ ∪ .image2 (fun r i z => if z.1 = i then r z.2 else 0) q.rels .univ
  homog := by
    rintro _ (⟨r, m, j, -, rfl⟩ | ⟨r, m, j, -, rfl⟩)
    exacts [(p.homog r m).imp fun _ h _ => ite_mem.2 ⟨fun _ => h _, by simp⟩, (q.homog r m).imp fun _ h _ => ite_mem.2 ⟨fun _ => h _, by simp⟩]

@[simp] theorem map_map : (p.map θ).map η = p.map (θ.comp η) := Pres.ext rfl (by simp [Set.image_image, Arrow.ring_ring])

@[simp] theorem map_box : (p.box q).map θ = (p.map θ).box (q.map θ) :=
  Pres.ext (map_add ..) (by simp [box, Set.image_union, Set.image_image2, Set.image2_image_left, apply_ite θ.ring])

end Pres

variable [Fintype ι] [Fintype κ] {E F : X.Rep Λ} {E' : Y.Rep Λ'} {x : ι → E} {p : Pres X Λ ι}

variable (E x) in
def ev : (ι → X.A ⊗[k] Λ) →ₗ[X.A] E := ⟨⟨fun r => ∑ i, scal E (r i) (x i), by simp [Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum]⟩

theorem ev_apply (r) : ev E x r = ∑ i, scal E (r i) (x i) := rfl
theorem ev_smul (c : X.A ⊗[k] Λ) (r) : ev E x (c • r) = scal E c (ev E x r) := by simp [ev_apply]
@[simp] theorem ev_single [DecidableEq ι] (i c) : ev E x (Pi.single i c) = scal E c (x i) := by
  rw [ev_apply, Fintype.sum_eq_single i] <;> simp +contextual

theorem map_ev (θ : Arrow X Λ Y Λ') (u : E →ₛₗ[θ.f.ring] E') (h : ∀ l m, u (E.act l m) = E'.act (θ.φ l) (u m)) (r) :
    u (ev E x r) = ev E' (u <| x ·) fun i => θ.ring (r i) :=
  (map_sum ..).trans (Finset.sum_congr rfl fun i _ => by dsimp only; exact (r i).inductionOn (by simp [h]) (by simp +contextual))

theorem free_ext [DecidableEq ι] {T : Type} [AddCommGroup T] [Module X.A T] {u v : (ι → X.A ⊗[k] Λ) →ₗ[X.A] T}
    (h : ∀ i l, u (Pi.single i (1 ⊗ₜ l)) = v (Pi.single i (1 ⊗ₜ l))) : u = v :=
  LinearMap.pi_ext fun i c => c.inductionOn (fun a l => by rw [tmul_eq_smul_one_tmul a l, Pi.single_smul, map_smul, map_smul, h]) (by simp +contextual [Pi.single_add])

variable (E x p) in
def Pres.Holds : Prop := ∀ r ∈ p.rels, ev E x r = 0

theorem Pres.Holds.span (h : p.Holds E x) {r} (m : r ∈ Submodule.span (X.A ⊗[k] Λ) p.rels) : ev E x r = 0 :=
  Submodule.span_induction h (map_zero _) (by simp +contextual) (by simp +contextual [ev_smul]) m

theorem Pres.Holds.map (h : p.Holds E x) (θ : Arrow X Λ Y Λ') (u : E →ₛₗ[θ.f.ring] E') (e : ∀ l m, u (E.act l m) = E'.act (θ.φ l) (u m)) :
    (p.map θ).Holds E' (u <| x ·) := Set.forall_mem_image.2 fun r m => by rw [← map_ev θ u e, h r m, map_zero]

theorem Pres.holds_box {q : Pres X Λ κ} {z : ι × κ → E} : (p.box q).Holds E z ↔ (∀ j, p.Holds E (z ⟨·, j⟩)) ∧ ∀ i, q.Holds E (z ⟨i, ·⟩) := by
  classical
  simp only [Holds, box, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2]
  simp [ev_apply, Fintype.sum_prod_type, apply_ite (scal E), DFunLike.ite_apply]
  exact and_congr ⟨fun h j r m => h r m j, fun h r m j => h j r m⟩ ⟨fun h j r m => h r m j, fun h r m j => h j r m⟩

variable (E x p) in
structure Presents : Prop where
  mem (i) : x i ∈ E.deg (-p.deg)
  holds : p.Holds E x
  onto : Surjective (ev E x)
  ker (r) : ev E x r = 0 → r ∈ Submodule.span (X.A ⊗[k] Λ) p.rels

variable (X Λ ι) in
abbrev frees (a : X.G) : X.Rep Λ := .pi fun _ : ι => X.freeOn Λ Λ a

theorem mem_frees {a g : X.G} {r : ι → X.A ⊗[k] Λ} : r ∈ (frees X Λ ι a).deg g ↔ ∀ i, r i ∈ X.O.timesDeg Λ (g + a) := ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem act_frees (a : X.G) (l : Λ) (r : ι → X.A ⊗[k] Λ) : (frees X Λ ι a).act l r = ((1 : X.A) ⊗ₜ[k] l) • r := funext fun i =>
  show X.O.actTimes Λ Λ l (r i) = 1 ⊗ₜ l * r i from (r i).inductionOn (fun a v => by simpa using Mod.actTimes_tmul X.O Λ Λ l a v) fun _ _ a b => by rw [map_add, a, b, mul_add]

def evHom {a : X.G} (h : ∀ i, x i ∈ E.deg (-a)) : frees X Λ ι a ⟶ E :=
  ⟨⟨ev E x, fun {g _} m => sum_mem fun i _ => add_neg_cancel_right g a ▸ scal_mem (mem_frees.1 m i) (h i)⟩, fun l r => by
    rw [act_frees]; exact (ev_smul _ r).trans (one_smul ..)⟩

theorem onto_of_span (h : ∀ A : Submodule X.A E, (∀ l, ∀ m ∈ A, E.act l m ∈ A) → (∀ r, ev E x r ∈ A) → ∀ m, m ∈ A) : Surjective (ev E x) :=
  h (ev E x).range (fun l _ ⟨r, e⟩ => ⟨((1 : X.A) ⊗ₜ[k] l) • r, by rw [ev_smul, e]; simp⟩) fun r => ⟨r, rfl⟩

namespace Pres
variable (p)

abbrev span : Submodule X.A (ι → X.A ⊗[k] Λ) := (Submodule.span (X.A ⊗[k] Λ) p.rels).restrictScalars X.A

theorem exists_rep : ∃ E x, Presents E x p := by
  classical
  let F := frees X Λ ι p.deg
  have e : p.span = .span X.A (.image2 (fun l r => F.act l r) .univ p.rels) := by
    refine le_antisymm (fun r m => Submodule.closure_induction (zero_mem _) (fun _ _ _ _ => add_mem) (fun c r m => ?_) (show r ∈ Submodule.span _ p.rels from m))
      (Submodule.span_le.2 (Set.forall_mem_image2.2 fun l _ r m => act_frees p.deg l r ▸ Submodule.smul_mem (.span _ p.rels) _ (Submodule.subset_span m)))
    refine c.inductionOn (fun a l => ?_) fun _ _ a b => by rw [add_smul]; exact add_mem a b
    rw [tmul_eq_smul_one_tmul a l, smul_assoc]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨l, trivial, r, m, act_frees ..⟩)
  have : F.Homog p.span := e ▸ F.homog_span (Set.forall_mem_image2.2 fun l _ r m =>
    let ⟨g, h⟩ := p.homog r m; ⟨g - p.deg, F.act_mem l (mem_frees.2 (by simpa using h))⟩)
  have s (l) (r : F) (m : r ∈ p.span) : F.act l r ∈ p.span := act_frees p.deg l r ▸ Submodule.smul_mem (.span _ p.rels) _ m
  have q : ev (F.quot _ s) (fun i => p.span.mkQ (Pi.single i 1)) = p.span.mkQ := free_ext fun i l => by
    rw [ev_single, scal_tmul, one_smul]
    exact congrArg p.span.mkQ ((act_frees ..).trans (by simp [← Pi.single_smul]))
  refine ⟨F.quot _ s, fun i => p.span.mkQ (Pi.single i 1), fun i => ⟨_, mem_frees.2 fun j => ?_, rfl⟩, fun r m => ?_, ?_, fun r => ?_⟩ <;> try rw [q]
  · rw [neg_add_cancel, Pi.single_apply]; split; exacts [Mod.tmul_mem_times (M := X.O) X.one_mem 1, zero_mem _]
  exacts [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span m), p.span.mkQ_surjective, (Submodule.Quotient.mk_eq_zero p.span).1]

@[irreducible] def rep : X.Rep Λ := p.exists_rep.choose

theorem exists_gen : ∃ x, Presents p.rep x p := by unfold rep; exact p.exists_rep.choose_spec

def gen : ι → p.rep := p.exists_gen.choose

theorem presents : Presents p.rep p.gen p := p.exists_gen.choose_spec

end Pres

namespace Presents

variable (h : Presents E x p)
include h

theorem desc {A T : Type} [Ring A] [AddCommGroup T] [Module A T] {σ : X.A →+* A} (w : (ι → X.A ⊗[k] Λ) →ₛₗ[σ] T)
    (z : ∀ c : X.A ⊗[k] Λ, ∀ r ∈ p.rels, w (c • r) = 0) : ∃ u : E →ₛₗ[σ] T, ∀ r, u (ev E x r) = w r :=
  ⟨((ev E x).ker.liftQ w fun r m => Submodule.closure_induction (zero_mem _) (fun _ _ _ _ => add_mem) z (h.ker r m)).comp
    ((ev E x).quotKerEquivOfSurjective h.onto).symm.toLinearMap, by simp⟩

theorem exists_lift (θ : Arrow X Λ Y Λ') {y : ι → E'} (m : ∀ i, y i ∈ E'.deg (-θ.f.deg p.deg)) (o : (p.map θ).Holds E' y) :
    ∃ u : E →ₛₗ[θ.f.ring] E', (∀ i, u (x i) = y i) ∧ (∀ l m, u (E.act l m) = E'.act (θ.φ l) (u m)) ∧ ∀ g, ∀ m ∈ E.deg g, u m ∈ E'.deg (θ.f.deg g) := by
  classical
  have s (c : X.A ⊗[k] Λ) (r : ι → X.A ⊗[k] Λ) : ev E' y (fun i => θ.ring ((c • r) i)) = scal E' (θ.ring c) (ev E' y fun i => θ.ring (r i)) := by simp [ev_apply]
  obtain ⟨u, e⟩ : ∃ u : E →ₛₗ[θ.f.ring] E', ∀ r, u (ev E x r) = ev E' y fun i => θ.ring (r i) :=
    h.desc (σ := θ.f.ring) ⟨⟨fun r => ev E' y fun i => θ.ring (r i), by simp [ev_apply, Finset.sum_add_distrib]⟩,
    fun a r => by simpa [Algebra.smul_def] using s (a ⊗ₜ 1) r⟩ fun c r m => (s c r).trans (by rw [o _ ⟨r, m, rfl⟩, map_zero])
  refine ⟨u, fun i => ?_, fun l => h.onto.forall.2 fun r => ?_, fun g n d => ?_⟩
  · simpa [Pi.apply_single (fun _ => θ.ring)] using e (Pi.single i 1)
  · simpa [← e, ev_smul] using (e _).trans (s (1 ⊗ₜ l) r)
  obtain ⟨r, hr, rfl⟩ := Mod.exists_preimage (evHom h.mem).mod d (h.onto n)
  exact e r ▸ (evHom m).mod.map_mem (mem_frees.2 fun i => map_add θ.f.deg .. ▸ θ.ring_mem (mem_frees.1 hr i))

theorem exists_hom {y : ι → F} (m : ∀ i, y i ∈ F.deg (-p.deg)) (o : p.Holds F y) : ∃ u : E ⟶ F, ∀ r, u (ev E x r) = ev F y r := by
  obtain ⟨u, a, b, c⟩ := h.exists_lift (.of (.id X) (.id k Λ)) m (o.map (.of (.id X) (.id k Λ)) .id fun _ _ => rfl)
  exact ⟨⟨⟨u, c _ _⟩, b⟩, fun r => (map_sum ..).trans (Finset.sum_congr rfl fun i _ => (r i).inductionOn
    (fun s l => (u.map_smulₛₗ s _).trans (congrArg _ ((b ..).trans (congrArg _ (a i))))) fun _ _ p q => by rw [map_add, map_add]; exact (u.map_add ..).trans (congrArg₂ _ p q))⟩

theorem like {y} (h' : Presents F y p) : E.Like F :=
  let ⟨u, e⟩ := h.exists_hom h'.mem h'.holds
  Rep.like_of_bijective u ⟨(injective_iff_map_eq_zero _).2 (h.onto.forall.2 fun r z => h.holds.span (h'.ker r (e r ▸ z))), h'.onto.forall.2 fun r => ⟨_, e r⟩⟩

theorem like_rep : E.Like p.rep := h.like p.presents

end Presents
end GaussianCohomology.Lift
