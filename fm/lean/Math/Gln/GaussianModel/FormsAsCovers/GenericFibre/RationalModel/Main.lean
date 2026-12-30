import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalModel.ApproximateIsomorphisms
import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.HomologicalFunctor
import Gln.GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import Gln.GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.Labels
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

variable {C : Type} [SmallCategory C] [Abelian C] {A B T Y : C}

def span (f : A ⟶ Y) : (lin Y).Sub Unit := ⟨(ev fun _ => f).range, A, _, fun _ => .rfl⟩

theorem mem_span {f : A ⟶ Y} {x} : x ∈ span f ↔ ∃ z, ap f z = x () := exists_congr fun _ => funext_iff.trans Unique.forall_iff

theorem exists_span (X : (lin Y).Sub Unit) : ∃ (A : C) (f : A ⟶ Y), span f = X :=
  have ⟨A, f, h⟩ := exists_spans X; ⟨A, f (), SetLike.ext fun x => (h x).symm⟩

theorem img_span (f : A ⟶ Y) (u : Y ⟶ Y) : img (op u) (span f) = span (f ≫ u) := SetLike.ext fun _ => by
  simp only [mem_img, mem_span, exists_exists_eq_and, ← ap_ap]; rfl

variable (Y) in
def chart : Chart Y (lin Y) where
  op := hom
  sub := span
  sub_id := top_unique fun x _ => mem_span.2 ⟨x (), ap_id _⟩
  sub_comp f u := (img_span f u).symm
  sub_comp_le g f x m := have ⟨z, e⟩ := mem_span.1 m; mem_span.2 ⟨ap g z, by simpa⟩
  sub_add_le f g x m := by
    obtain ⟨z, e⟩ := mem_span.1 m
    rw [show x = (fun _ => ap f z) + fun _ => ap g z from funext fun _ => by simpa using e.symm]
    exact add_mem (le_sup_left (a := span f) (mem_span.2 ⟨z, rfl⟩)) (le_sup_right (b := span g) (mem_span.2 ⟨z, rfl⟩))

variable [Length C]

instance instRankedLinOfFactLtRealOfNatLen [p : Fact (0 < len Y)] : Ranked (lin Y) := ranked p.out

variable [Fact (0 < len Y)]

theorem rk_span (f : A ⟶ Y) : rk (span f) = RamanujanBound.rank f / len Y := 
  .trans (dite_eq_left (c := Finite Unit) inferInstance) (congrArg (· / len Y) (size_unit f fun _ => mem_span))

theorem excess_span₂ (f : A ⟶ Y) (g : B ⟶ Y) : exc (span f) (span g) = (RamanujanBound.rank (biprod.desc f g) - RamanujanBound.rank g) / len Y := by
  rw [sub_div, ← rk_span, ← rk_span]; exact congrArg (rk · - _) ((chart Y).sub_desc f g).symm

theorem exists_quasi [p : Fact (0 < len T)] (f : Y ⟶ T) {θ : ℝ} (h : isoError f ≤ θ * len T) :
    ∃ ℓ, Quasi ℓ (2 * θ) ∧ ∀ {A} (u : A ⟶ Y), ℓ (span u) = span (u ≫ f) := by
  obtain ⟨ℓ, eq⟩ : ∃ ℓ : (lin Y).Sub Unit → (lin T).Sub Unit, ∀ {A} (u : A ⟶ Y), ℓ (span u) = span (u ≫ f) := by
    choose A u e using exists_span (Y := Y)
    have k {A} (u : A ⟶ Y) (x) : x ∈ span (u ≫ f) ↔ ∃ y, (fun _ => y) ∈ span u ∧ ap f y = x () := by simp [mem_span]
    exact ⟨fun X => span (u X ≫ f), fun v => SetLike.ext fun x => by rw [k, k, e]⟩
  have pT := p.out; have pY : 0 < len Y := Fact.out
  rw [isoError_eq] at h
  have := rank_le_src f; have := rank_le_tgt f
  have key (X Z) : |exc (ℓ X) (ℓ Z) - exc X Z| ≤ 2 * θ := by
    have le : exc X Z ≤ 1 := (excess_le_rk₂ X Z).trans ((rk_mono le_top).trans (by simp))
    have ge := exc_nonneg X Z
    obtain ⟨⟨A, u, rfl⟩, B, v, rfl⟩ := And.intro (exists_span X) (exists_span Z)
    have a := (eq_div_iff pY.ne').1 (excess_span₂ u v); have b := (eq_div_iff pT.ne').1 (excess_span₂ (u ≫ f) (v ≫ f))
    rw [show biprod.desc (u ≫ f) (v ≫ f) = biprod.desc u v ≫ f by apply biprod.hom_ext' <;> simp] at b
    rw [eq, eq, abs_le]
    constructor <;> refine le_of_mul_le_mul_right ?_ pT <;>
      nlinarith [rank_sylvester v f, rank_sylvester (biprod.desc u v) f, rank_comp_le_left v f, rank_comp_le_left (biprod.desc u v) f]
  refine ⟨ℓ, ⟨fun X Z => by linarith [le_of_abs_le (key X Z)], fun X Z => by linarith [neg_le_of_abs_le (key X Z)], fun Z => ?_⟩, eq⟩
  obtain ⟨A, u, rfl⟩ := exists_span Z
  refine ⟨span (pullback.fst f u), ?_⟩
  rw [eq, pullback.condition, dist_of_le (a := span _) (b := span u) ((chart T).sub_comp_le ..), rk_span, rk_span, ← sub_div, div_le_iff₀ pT]
  linarith [Shear.Good.rank_le_pullback f u u]

theorem excess_span_eq_rank_div_len (f : A ⟶ Y) (g : B ⟶ Y) : exc (span f) (span g) = RamanujanBound.rank (f ≫ cokernel.π g) / len Y := by
  have a := rank_frobenius biprod.inr (biprod.desc f g) (cokernel.π g)
  have b := rank_sylvester (biprod.desc f g) (cokernel.π g)
  rw [show biprod.desc f g ≫ cokernel.π g = biprod.fst ≫ f ≫ cokernel.π g by apply biprod.hom_ext' <;> simp] at a b
  rw [rank_epi_comp, rank_of_epi (cokernel.π g), len_cokernel] at b
  simp at a
  rw [excess_span₂]; congr 1; linarith

def IsPull {P Q Y : C} (p : Q ⟶ P) (a : P ⟶ Y) (u : A ⟶ Y) : Prop := ∀ z, (∃ y, ap u y = ap a z) ↔ ∃ t, ap p t = z

omit [Length C] in
theorem IsPull.le {P Q Y : C} {p : Q ⟶ P} {a : P ⟶ Y} {u : A ⟶ Y} (h : IsPull p a u) (f : Y ⟶ T) : span (p ≫ a ≫ f) ≤ span (u ≫ f) := fun x m => by
  obtain ⟨t, e⟩ := mem_span.1 m
  obtain ⟨y, k⟩ := (h _).2 ⟨t, rfl⟩
  exact mem_span.2 ⟨y, by rw [← e, ← ap_ap, k]; simp⟩

theorem excess_span_comp_le_add {O O' P P' Q Q' X : C} {f : O ⟶ Y} {g : O' ⟶ Y} {a b : P ⟶ O} {a' b' : P' ⟶ O'} {t : X ⟶ P} {s : X ⟶ P'} {u : A ⟶ O} {v : B ⟶ O'}
    {p : Q ⟶ P} {q : Q' ⟶ P'} {θ : ℝ} (ea : t ≫ a ≫ f = s ≫ a' ≫ g) (eb : t ≫ b ≫ f = s ≫ b' ≫ g) (hp : IsPull p a u) (hq : IsPull q a' v)
    (onto : len P ≤ RamanujanBound.rank t + θ * len Y) (hg : isoError g ≤ θ * len Y) :
    exc (span (p ≫ b ≫ f)) (span (q ≫ b' ≫ g)) ≤ exc (span (u ≫ f)) (span (v ≫ g)) + 2 * θ := by
  have refine {A B T : C} (u : A ⟶ T) (v : B ⟶ T) : ∃ (P : C) (p : P ⟶ A) (s : P ⟶ B), p ≫ u = s ≫ v ∧
      ∀ {Z} (w : A ⟶ Z), RamanujanBound.rank w ≤ RamanujanBound.rank (p ≫ w) + RamanujanBound.rank (u ≫ cokernel.π v) := ⟨_, _, _, (pullback.condition (f := v) (g := u)).symm, fun w => by
    have e : RamanujanBound.rank (pullback.snd v u) = len (kernel (u ≫ cokernel.π v)) :=
      @rank_eq_len _ _ _ _ _ _ _ _ _ _ (Shear.Good.shortExact_pullback v u).epi_g _ (kernel.lift_ι ..)
    linarith [rank_sylvester (pullback.snd v u) w, len_kernel (u ≫ cokernel.π v)]⟩
  obtain ⟨_, i, x, e₁, r₁⟩ := refine p t
  obtain ⟨_, j, y, e₂, r₂⟩ := refine (i ≫ p ≫ a ≫ f) (v ≫ g)
  obtain ⟨d, hd⟩ : ∃ d, d = j ≫ x ≫ s ≫ a' - y ≫ v := ⟨_, rfl⟩
  have z : (kernel.ι d ≫ j ≫ x ≫ s ≫ b' ≫ g) ≫ cokernel.π (q ≫ b' ≫ g) = 0 := (range_le_iff ..).1 fun w => by
    have k : kernel.ι d ≫ j ≫ x ≫ s ≫ a' = kernel.ι d ≫ y ≫ v := by rw [← sub_eq_zero, ← Preadditive.comp_sub, ← hd, kernel.condition]
    obtain ⟨o, e⟩ := (hq (ap (kernel.ι d ≫ j ≫ x ≫ s) w)).1 ⟨ap (kernel.ι d ≫ y) w, by simp [k]⟩
    exact ⟨o, by rw [← ap_ap, e]; simp⟩
  have r₃ := rank_add_rank_le (f := kernel.ι d) (g := j ≫ i ≫ (p ≫ b ≫ f) ≫ cokernel.π (q ≫ b' ≫ g)) (by simpa [reassoc_of% e₁, reassoc_of% eb] using z)
  have r₄ := rank_add_rank_le (f := d) (g := g) (by simp [hd, ← e₂, reassoc_of% e₁, ea])
  rw [rank_of_mono, len_kernel] at r₃
  rw [isoError, len_kernel] at hg
  have pos : 0 < len Y := Fact.out
  grw [← hp.le f]
  rw [excess_span_eq_rank_div_len, excess_span_eq_rank_div_len, div_add' _ _ _ pos.ne']; gcongr
  have r₅ := rank_comp_le_right i ((p ≫ a ≫ f) ≫ cokernel.π (v ≫ g))
  rw [← Category.assoc] at r₅
  linarith [r₁ ((p ≫ b ≫ f) ≫ cokernel.π (q ≫ b' ≫ g)), r₂ (i ≫ (p ≫ b ≫ f) ≫ cokernel.π (q ≫ b' ≫ g)), rank_le_tgt (p ≫ cokernel.π t), len_cokernel t,
    len_nonneg (cokernel g)]

variable {D : Type*} [Category D] [Preadditive D] (H : D ⥤ C) [H.Additive] {N : D}

structure Denominator {O : C} (f : O ⟶ T) (g : H.obj N ⟶ T) (e : ℝ) where
  B : D
  a : B ⟶ N
  X : C
  t : X ⟶ O
  s : X ⟶ H.obj B
  eq : t ≫ f = s ≫ H.map a ≫ g
  left : len O ≤ RamanujanBound.rank t + e
  right : len (H.obj B) ≤ RamanujanBound.rank s + e

variable {H} in
def Denominator.Has {O : C} {f : O ⟶ T} {g : H.obj N ⟶ T} {e} (d : Denominator H f g e) (x : O ⟶ O) : Prop := ∃ b, d.t ≫ x ≫ f = d.s ≫ H.map b ≫ g

theorem exists_fraction {R : Type*} [Ring R] {O : C} (ρ : R →+* End O) {f : O ⟶ T} {g : H.obj N ⟶ T} {e : ℝ} {P Q : Subring R}
    (comm : ∀ p ∈ P, ∀ q ∈ Q, Commute p q) (acts : ∀ p ∈ P, ∃ c u, ρ p ≫ f = f ≫ c ∧ H.map u ≫ g = g ≫ c)
    (common : ∀ s : Finset Q, ∃ d : Denominator H f g e, ∀ q ∈ s, d.Has (ρ q)) {x} (m : x ∈ Subring.closure (P ∪ Q : Set R)) :
    ∃ d : Denominator H f g e, d.Has (ρ x) := by
  classical
  suffices ∃ s : Finset Q, ∀ d : Denominator H f g e, (∀ q ∈ s, d.Has (ρ q)) → d.Has (ρ x) from this.elim fun s h => (common s).imp h
  replace m := Subring.mem_closure_iff.1 m
  induction m using AddSubgroup.closure_induction with
  | mem x m =>
    obtain ⟨p, hp, q, hq, rfl⟩ : ∃ p ∈ P, ∃ q ∈ Q, p * q = x := by
      induction m using Submonoid.closure_induction with
      | mem x m => exact m.elim (fun m => ⟨x, m, 1, one_mem _, mul_one x⟩) fun m => ⟨1, one_mem _, x, m, one_mul x⟩
      | one => exact ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩
      | mul _ _ _ _ h k =>
        obtain ⟨⟨p, a, q, b, rfl⟩, p', a', q', b', rfl⟩ := And.intro h k
        exact ⟨_, mul_mem a a', _, mul_mem b b', (comm p' a' q b).mul_mul_mul_comm ..⟩
    obtain ⟨c, u, k, l⟩ := acts p hp
    refine ⟨{⟨q, hq⟩}, fun d h => ?_⟩
    obtain ⟨b, h⟩ := h _ (Finset.mem_singleton_self _)
    exact ⟨b ≫ u, by simp [k, l, reassoc_of% h]⟩
  | zero => exact ⟨∅, fun d _ => ⟨0, by rw [map_zero]; show _ ≫ (0 : O ⟶ O) ≫ _ = _; simp⟩⟩
  | add x y _ _ h k =>
    obtain ⟨⟨s, h⟩, s', k⟩ := And.intro h k
    refine ⟨s ∪ s', fun d l => ?_⟩
    obtain ⟨⟨b, h⟩, b', k⟩ := And.intro (h d fun q m => l q (by simp [m])) (k d fun q m => l q (by simp [m]))
    exact ⟨b + b', by rw [map_add]; show _ ≫ ((ρ x).asHom + (ρ y).asHom) ≫ _ = _; simp [h, k]⟩
  | neg x _ h => exact h.imp fun s h d l => have ⟨b, h⟩ := h d l; ⟨-b, by rw [map_neg]; show _ ≫ (-(ρ x).asHom) ≫ _ = _; simp [h]⟩

omit [Preadditive D] [H.Additive] in
theorem exists_near [Fact (0 < len (H.obj N))] (pulls : ∀ {A B} (u : A ⟶ N) (a : B ⟶ N), ∃ (P : D) (p : P ⟶ B), IsPull (H.map p) (H.map a) (H.map u))
    {k : Lin} [Tensor k] [GaussianFoundations.Complete k] [Products k] {O : C} (ρ : Op k →+* End O) (f : O ⟶ T) (g : H.obj N ⟶ T) {θ : ℝ} (l : θ < 1)
    (pos : 0 < len T) (hf : isoError f ≤ θ * len T) (hg : isoError g ≤ θ * len T) : ∃ ℓ : k.Sub Unit → (lin (H.obj N)).Sub Unit,
      NearMap ℓ (64 * θ) ∧ ∀ x, (∀ c u, ρ x ≫ f = f ≫ c → H.map u ≫ g = g ≫ c → Tracks ℓ (64 * θ) x (op (H.map u))) ∧
        ∀ d : Denominator H f g (θ * len T), d.Has (ρ x) → Reaches ℓ (64 * θ) {Z | ∃ (B : D) (u : B ⟶ N), span (H.map u) = Z} x := by
  have _ := Fact.mk pos
  have big {A} {f : A ⟶ T} (h : isoError f ≤ θ * len T) : 0 < len A := by nlinarith [neg_le_of_abs_le (abs_len_sub_le f)]
  have _ := Fact.mk (big hf)
  obtain ⟨⟨m, qm, em⟩, n, qn, en⟩ := And.intro (exists_quasi f hf) (exists_quasi g hg)
  obtain ⟨ℓ, q, d⟩ := qm.cancel qn
  obtain ⟨j, hj⟩ := Hall.Leibniz.exists_emb (N := lin O) (hom.comp ρ)
  have near := q.nearMap (θ' := 64 * θ) (by linarith)
  have pθ := qm.nonneg
  refine ⟨(ℓ <| j ·),
    ⟨fun X => by simpa using near.rank (j X), fun X Y => by simpa using near.excessMapLeAdd (j X) (j Y), fun X Y => by simpa using near.sup (j X) (j Y),
      fun X Y => by simpa using near.inf (j X) (j Y)⟩, fun x => ?_⟩
  have ex : x.map j.toHom = op (ρ x) := Laurent.Op.ext fun v => (Laurent.Op.rel_graph (v := fun _ => v) (w := fun _ => op (ρ x) v)).1 <| by
    rw [(Laurent.Op.graph_map ..).trans (hj x)]; exact Laurent.Op.rel_graph.2 rfl
  have ji (X) : j (img x X) = img (op (ρ x)) (j X) := ex ▸ (img_map j.toHom).symm
  have jp (X) : j (pre x X) = pre (op (ρ x)) (j X) := ex ▸ (pre_map j.toHom).symm
  refine ⟨fun c u comm e X => ?_, fun w ⟨b, e⟩ X r => ?_⟩
  · have mi (X) : m (img (op (ρ x)) X) = img (op c) (m X) := by obtain ⟨_, u, rfl⟩ := exists_span X; simp [img_span, em, comm]
    have lip (X Z) : dist (img (op c) X) (img (op c) Z) ≤ dist X Z := add_le_add (exc_img_img_le ..) (exc_img_img_le ..)
    simp only [ji, jp]
    refine q.tracks (b := op (H.map u)) (by linarith) (fun X => ?_) (j X)
    have ni (X) : n (img (op (H.map u)) X) = img (op c) (n X) := by obtain ⟨_, u, rfl⟩ := exists_span X; simp [img_span, en, e]
    have s := qn.le_dist (ℓ (img (op (ρ x)) X)) (img (op (H.map u)) (ℓ X)); have t := d (img (op (ρ x)) X)
    rw [ni] at s; rw [mi] at t
    linarith [dist_triangle_right (n (ℓ (img (op (ρ x)) X))) (img (op c) (n (ℓ X))) (img (op c) (m X)), lip (n (ℓ X)) (m X), d X]
  rintro ⟨_, ⟨A, u, rfl⟩, close⟩
  simp only [ji, jp] at close ⊢
  generalize j X = X at close
  have start : dist (m X) (n (span (H.map u))) ≤ r + 6 * θ := by
    linarith [dist_triangle_left (m X) (n (span (H.map u))) (n (ℓ X)), d X, qn.dist_le (ℓ X) (span (H.map u))]
  have back {X Z} (h : dist (m X) (n Z) ≤ r + 58 * θ) : dist (ℓ X) Z ≤ 64 * θ + r := by
    linarith [qn.le_dist (ℓ X) Z, dist_triangle (n (ℓ X)) (m X) (n Z), d X]
  obtain ⟨_, v, rfl⟩ := exists_span X
  have key {y z : O ⟶ O} {a b : w.B ⟶ N} {P} {p : P ⟶ O} (ea : w.t ≫ y ≫ f = w.s ≫ H.map a ≫ g) (eb : w.t ≫ z ≫ f = w.s ≫ H.map b ≫ g) (h : IsPull p y v) :
      ∃ Z, (∃ (B : D) (u : B ⟶ N), span (H.map u) = Z) ∧ dist (ℓ (span (p ≫ z))) Z ≤ 64 * θ + r := by
    obtain ⟨_, q, k⟩ := pulls u a
    refine ⟨_, ⟨_, q ≫ b, rfl⟩, back ?_⟩
    simp only [em, en, H.map_comp, Category.assoc, dist_eq_excess_add_excess] at start ⊢
    linarith [excess_span_comp_le_add ea eb h k w.left hg, excess_span_comp_le_add ea.symm eb.symm k h w.right hf]
  have one : w.t ≫ 𝟙 O ≫ f = w.s ≫ H.map w.a ≫ g := by simp [w.eq]
  obtain ⟨_, p, h⟩ := exists_span (pre (op (ρ x)) (span v))
  rw [img_span, ← h, ← Category.comp_id p]
  exact ⟨key one e fun _ => by simp, key e one fun z => ((mem_span (x := fun _ => z)).symm.trans (by rw [h, mem_pre, mem_span]; rfl)).symm⟩

end FormsAsCovers.GenericFibreTheory
