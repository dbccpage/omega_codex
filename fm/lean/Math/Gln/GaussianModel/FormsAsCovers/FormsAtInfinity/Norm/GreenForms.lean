import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.FormsComputeNorms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportGreenForm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.SeriesExactTest
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportLimits

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Setup
open MvPolynomial (X)
open scoped ContDiff

variable {P : Type} {Y : Space P} {n m : ℕ} {x : Point n} {v w : Point n → ExteriorFockSpace (Idx n)}

structure Term (F : Setup Y) (m : ℕ) where
  f : F.coords
  u : Fin m → F.Tame

variable {F : Setup Y} {Z : P → ℝ} {U : Ultrafilter P}

def poly (g : F.coords) (G : List (Term F m)) : Poly P := (G.map fun a => X (F.z * (g * a.f).1) * ∏ i, X (a.u i).1).sum

theorem poly_mem (g : F.coords) (G : List (Term F m)) : poly g G ∈ F.polys :=
  list_sum_mem (List.forall_mem_map.2 fun a _ => mul_mem (X_mem (g * a.f).2.one) (prod_mem fun i _ => X_mem (a.u i).2))

theorem cls_poly (l) (g : F.coords) (G : List (Term F m)) :
    F.cls l (poly g G) = (G.map fun a => F.co l (g * a.f) * F.cls l (∏ i, X (a.u i).1)).sum := by
  simp only [poly, map_list_sum, List.map_map, Function.comp_def, map_mul (F.cls l), co_apply]

namespace Atlas

variable (A : Atlas n F.toFibre)

def Reads (x : Point n) (u : P → ℝ) (h : Fn n) : Prop :=
  ∀ ε > 0, (F.Over A.At x ε fun p y => u p - F.z p * h.1 y) ∧ F.Over A.At x ε fun p y => -(u p - F.z p * h.1 y)

inductive Presents (x : Point n) : List (Term F m) → (Point n → ExteriorFockSpace (Idx n)) → Prop
  | zero {G} : (∀ a ∈ G, ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → a.f.1 p = 0) → Presents x G 0
  | term {a : Term F m} (c : ℂ) (h k) : (∀ᶠ y in 𝓝 x, ∀ p, A.At p y → a.f.1 p = c.re * h.1 y) → (∀ i, A.Reads x (a.u i) (k i)) →
    Presents x [a] (c • monomial h k)
  | add {G G' v w} : Presents x G v → Presents x G' w → Presents x (G ++ G') (v + w)
  | congr {G v w} : Presents x G v → v =ᶠ[𝓝 x] w → Presents x G w

def Converges (l : Filter P) (x : Point n) : Prop := ∀ N ∈ 𝓝 x, ∀ᶠ p in l, ∃ y ∈ N, A.At p y

def Escapes (Z : P → ℝ) (U : Ultrafilter P) : Prop := (∀ᶠ p in U, 0 < Z p) ∧ ∀ x ∈ A.Ω, ¬A.Converges U x

def TendsToConstantAtEscape (Z : P → ℝ) (f : F.coords) : Prop := ∀ U, A.Escapes Z U →
  ∃ t, Tendsto f.1 U (𝓝 t) ∧ F.Flat (F.near Z U) (F.z * (f - t • 1).1) ∧ F.Flat (F.near Z U) (F.z * (f - t • 1).1 ^ 2)

def Vanishes (f : F.coords) : Prop := ∀ U, A.Escapes F.z U → f.1 =ᶠ[F.near F.z U] 0

variable {A}

theorem Escapes.mono {W} (h : A.Escapes W U) (le : W ≤ Z) : A.Escapes Z U := ⟨h.1.mono fun p m => m.trans_le (le p), h.2⟩

theorem Vanishes.fades {f} (h : A.Vanishes f) (le : Z ≤ F.z) : A.TendsToConstantAtEscape Z f := fun U u => by
  have e := (h U (u.mono le)).filter_mono (near_mono le U)
  obtain ⟨E, -, l, k⟩ := h U (u.mono le)
  exact ⟨0, tendsto_const_nhds.congr' ((l.and (u.mono le).1).mono fun p m => (k p m.2 m.2 (m.2.trans_le m.1)).symm),
    flat_zero (e.mono fun p e => by simp [e]), flat_zero (e.mono fun p e => by simp [e])⟩

theorem Converges.mem_points (h : A.Converges U x) (m : x ∈ A.Ω) (u : ∀ᶠ p in U, 0 < Z p) : x ∈ A.points Z :=
  ⟨m, mem_closure_iff_nhds.2 fun N k => let ⟨p, z, y, a, b⟩ := (u.and (h N k)).exists; ⟨y, a, p, z, b⟩⟩

theorem Good.exists_coord {h} (g : A.Good h) : ∃ f, A.Vanishes f ∧ ∀ p x, A.At p x → f.1 p = h.1 x := by
  obtain ⟨f, c, e, s⟩ := A.coord h g.1 g.2
  obtain ⟨β, b, one⟩ := g.exists_one
  obtain ⟨f', c', e', s'⟩ := A.coord β b.1 b.2
  obtain ⟨K, sub, cpt, k⟩ := b.2
  refine ⟨⟨f, c⟩, fun U u => ?_, e⟩
  have z : ∀ᶠ p in U, 0 = f' p := by
    by_contra no
    obtain ⟨pt, m⟩ := ((u.1.and (U.eventually_not.2 no)).mono (q := fun p => ∃ y ∈ K, A.At p y) fun p m =>
      let ⟨x, a⟩ := s' p m.1 (Ne.symm m.2); (k x (e' p x a ▸ Ne.symm m.2)).imp fun _ => .imp_right (A.same a)).choice
    obtain ⟨x, i, lim⟩ := cpt.ultrafilter_le_nhds' (U.map pt) (m.mono fun _ => And.left)
    exact u.2 x (sub i) fun N h => (m.and (lim h)).mono fun p m => ⟨pt p, m.2, m.1.2⟩
  filter_upwards [F.near_pos, (tendsto_near (Z := F.z) (tame_div c'.one) (tendsto_const_nhds.congr' z)).eventually_ne zero_ne_one] with p z ne
  by_contra no
  obtain ⟨x, a⟩ := s p z.1 no
  exact ne ((e' p x a).trans (one x (e p x a ▸ no)))

theorem over_zero {ε} {u : P → Point n → ℝ} (e : 0 ≤ ε) (h : ∀ p y, A.At p y → u p y = 0) : F.Over A.At x ε u :=
  ⟨_, univ_mem, {F.z}, by simp, fun _ m => Finset.mem_singleton.1 m ▸ ⟨F.dom.div, _, Y.Convex.smul_mem e F.convex, fun p y _ a _ => by simp [h p y a]⟩⟩

theorem Piece.exists_green (h : A.Piece m w) : ∃ G : List (Term F m), (∀ a ∈ G, A.Vanishes a.f) ∧ ∀ x, A.Presents x G w := by
  replace h := h.mem_greens
  induction h using Submodule.closure_induction with
  | zero => exact ⟨[], nofun, fun _ => .zero nofun⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨G, a, b⟩, G', c, d⟩ := And.intro p q
    exact ⟨_, List.forall_mem_append.2 ⟨a, c⟩, fun x => (b x).add (d x)⟩
  | smul_mem c _ s =>
    obtain ⟨h, k, p, q, rfl⟩ := s
    obtain ⟨f, z, e⟩ := p.exists_coord
    choose u _ r using fun i => (q i).exists_coord
    refine ⟨[⟨c.re • f, fun i => ⟨_, (u i).2.one⟩⟩], List.forall_mem_singleton.2 fun U u => (z U u).mono fun p e => by simp [e],
      fun x => .term c h k (.of_forall fun y p a => by simp [e p y a]) fun i ε pos => ?_⟩
    constructor <;> exact over_zero pos.le fun p y a => by simp [r i p y a]

theorem Converges.exists_chart (h : A.Converges U x) (m : x ∈ A.Ω) (Z) :
    ∃ pt : P → Point n, ∀ h : Fn n, ∀ N ∈ 𝓝 x, ∀ᶠ p in F.near Z U, ∃ y ∈ N, A.At p y ∧ h.1 (pt p) = h.1 y := by
  have near : A.Converges (F.near Z U) x := fun N k => by
    obtain ⟨O, o, r⟩ := A.extend m k
    obtain ⟨β, g, one, supp⟩ := r 1
    obtain ⟨f, c, e, s⟩ := A.coord β g.1 g.2
    filter_upwards [F.near_pos, (tendsto_near (Z := Z) (tame_div c.one) (tendsto_const_nhds.congr'
      ((h O o).mono fun p ⟨y, m, a⟩ => ((e p y a).trans (one m)).symm))).eventually_ne one_ne_zero] with p z ne
    obtain ⟨y, a⟩ := s p z.1 ne
    exact (supp y (e p y a ▸ ne)).imp fun _ => .imp_right (A.same a)
  obtain ⟨O, o, r⟩ := A.extend m univ_mem
  obtain ⟨pt, k⟩ := Filter.skolem.1 (near O o)
  refine ⟨pt, fun h N n => ?_⟩
  obtain ⟨β, g, eq, -⟩ := r h
  obtain ⟨f, -, e, -⟩ := A.coord β g.1 g.2
  filter_upwards [k, near _ (inter_mem n o)] with p k ⟨y, m, a⟩
  exact ⟨y, m.1, a, by rw [← eq k.1, ← eq m.2, ← e p _ a, ← e p _ k.2]⟩

variable (A m) in
theorem exists_local (L : Line F) : ∃ K ≥ 0, ∀ (Z) (U : Ultrafilter P), ∀ x ∈ A.Ω, A.Converges U x → ∃ Λ : Jet n →ₗ[ℝ] F.Local (F.near Z U),
    (∀ (G : List (Term F (m + 1))) w, A.Presents x G w → F.cls (F.near Z U) (poly L.g G) = Λ (jet w x)) ∧
    (∀ w c, A.JetLE x (m + 1) w c → ‖Λ w‖ ≤ c * K) ∧ (F.co (F.near Z U) L.g = 0 → ∀ w, w.2 = 0 → Λ w = 0) := by
  obtain ⟨-, ⟨R, r, d⟩, S, s, d'⟩ := L.g.2
  have pos := F.K_pos
  let K := 2 * ((27 + (S + 2 * R + 1)) * F.K + 1)
  refine ⟨(R + 1) * F.K * K ^ (m + 1) + 3 * K ^ (m + 2), by positivity, fun Z U x mem conv => ?_⟩
  obtain ⟨pt, chart⟩ := conv.exists_chart mem Z
  have above {c} (h : Fn n) (φ : P → ℝ → ℝ) (o : F.Over A.At x c fun p y => φ p (h.1 y)) : F.Above (F.near Z U) c fun p => φ p (h.1 (pt p)) := by
    obtain ⟨N, n, s, cov, k⟩ := o
    obtain ⟨E, m, le⟩ := (U.eventually_exists_mem_iff s.finite_toSet).1 ((conv N n).mono fun p ⟨y, a, b⟩ => cov p y a b)
    obtain ⟨d, v, c, e⟩ := k E m
    exact ⟨_, (chart h N n).and (q := (0 < E ·)) ⟨E, d, le, fun _ _ _ => id⟩, v, c, fun p ⟨⟨y, m, a, f⟩, z⟩ => by simp [e p y m a z, f]⟩
  have equal {f : P → ℝ} (h : Fn n) (e : ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → f p = h.1 y) : f =ᶠ[F.near Z U] h.1 ∘ pt :=
    (chart h _ e).mono fun p ⟨y, m, a, e⟩ => (m p a).trans e.symm
  have leaf : F.LeafAt (F.near Z U) pt x := by
    refine ⟨(A.ne mem).1, (A.ne mem).2.1, fun h N n => (chart h _ (h.2.1.continuous.tendsto x n)).mono fun p ⟨y, m, _, e⟩ => ?_, fun h => ?_,
      fun h z => ⟨fun ε e => above h (F.z · * ·) (A.flat h mem z ε e), fun ε e => ?_⟩⟩
    · exact Set.mem_of_eq_of_mem (s := N) e m
    · obtain ⟨O, o, r⟩ := A.extend mem univ_mem
      obtain ⟨β, g, eq, -⟩ := r h
      obtain ⟨f, -, e⟩ := g.exists_coord
      exact ⟨f, equal h (mem_of_superset o fun y m p a => (e p y a).trans (eq m))⟩
    · refine (above (-h) (F.z · * ·) (A.flat _ mem ?_ ε e)).congr (.of_forall (by simp)) le_rfl
      rw [hessian_eq (smooth _)] at z ⊢
      rw [show hessianMatrix (cx (-h)) x = -hessianMatrix (cx h) x from (hessianLinearMap x).map_neg h]
      simpa only [by₂, Pi.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using z
  obtain ⟨t, ht, lim⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map L.g.1)
    (U.1.univ_mem' fun p => ⟨by linarith [L.nonneg p], L.le_one p⟩)
  have ht := abs_le.2 ht
  obtain ⟨M⟩ := leaf.nonempty_maps (G := S + 2 * R + 1) (tendsto_near (tame_div L.g.2.one) lim) ht (by positivity)
    ⟨_, univ_mem, on_congr (on_of_mem (((d'.add (d.smul (-2 * t))).add (F.dom_z.smul (t ^ 2))).mono (b := S + 2 * R + 1)
      (by rw [abs_mul, abs_pow]; grw [ht]; simp)).2) fun p _ => by simp; ring⟩
  have sub : A.short x ⊆ F.short (F.near Z U) pt x := fun _ ⟨s, f, o, e⟩ => ⟨s, f, above f (fun p t => -(F.z p * (t - f.1 x) ^ 2)) o, e⟩
  refine ⟨(LinearMap.mulLeft ℝ (F.co (F.near Z U) L.g) ∘ₗ M.Φ).coprod M.Ψ, fun G w h => ?_, fun w c h => ?_, fun z w e => by simp [z, e]⟩
  · suffices ∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 x] w ∧ F.cls (F.near Z U) (poly L.g G) = F.co (F.near Z U) L.g * M.Φ (jet v x).1 + M.Ψ (jet v x).2 from
      let ⟨v, _, e, k⟩ := this; jet_congr e ▸ k
    rw [cls_poly]
    induction h with
    | zero h =>
      refine ⟨0, contDiff_const, .rfl, (List.sum_eq_zero (List.forall_mem_map.2 fun a m => ?_)).trans (by simp)⟩
      rw [co_congr (g := 0) ((equal 0 (h a m)).mono fun p e => by simp [e]), map_zero, zero_mul]
    | @term a c h k e r =>
      have s : ContDiff ℝ ∞ (monomial h k) := (smooth h).smul (closed_hessProd k).1
      obtain ⟨f, eq⟩ := leaf.coord h
      refine ⟨c • monomial h k, s.const_smul c, .rfl, ?_⟩
      rw [jet_smul s, M.odd c (fun i => ⟨(a.u i).2, fun ε e => above (k i) (fun p t => (a.u i).1 p - F.z p * t) (r i ε e).1,
        fun ε e => above (k i) (fun p t => -((a.u i).1 p - F.z p * t)) (r i ε e).2⟩) eq, List.map_singleton, List.sum_singleton, ← smul_mul_assoc,
        ← map_smul, co_congr (g := c.re • (L.g * f))]
      filter_upwards [equal (c.re • h) e, eq] with p a b
      simp [a, b, mul_left_comm]
    | add _ _ p q =>
      obtain ⟨⟨v, s, e, p⟩, w, t, f, q⟩ := And.intro p q
      refine ⟨v + w, s.add t, e.add f, ?_⟩
      rw [List.map_append, List.sum_append, p, q, jet_add s t, Prod.fst_add, Prod.snd_add, map_add, map_add]; ring
    | congr _ e p => exact p.imp fun _ => .imp_right (.imp_left (·.trans e))
  · have d := d.mono (b := R + 1) (by simp)
    exact (norm_add_le_of_le (norm_mul_le_of_le (norm_X_le L.g.2.one (by positivity) ⟨_, univ_mem, on_of_mem d.1⟩ ⟨_, univ_mem, on_of_mem d.2⟩)
      (M.even_le (h.val.mono sub))) (M.odd_le (m := m) (w := w.2) (h.one.mono sub) (h.two.mono sub) (h.both.mono sub))).trans_eq (by simp only [K]; ring)

theorem TendsToConstantAtEscape.co_mul {f W} (h : A.TendsToConstantAtEscape Z f) (le : W ≤ Z) (u : A.Escapes W U) (g : F.coords) :
    ∃ t, Tendsto f.1 U (𝓝 t) ∧ F.co (F.near W U) (g * f) = t • F.co (F.near W U) g := by
  obtain ⟨t, lim, p, q⟩ := h U (u.mono le)
  obtain ⟨s, lim'⟩ := exists_tendsto (Z := W) g.2 U
  have k := near_mono (F := F) le U
  have z {f : F.coords} {t} (h : Tendsto f.1 (F.near W U) (𝓝 t)) : Tendsto (f - t • 1).1 (F.near W U) (𝓝 0) :=
    (tendsto_sub_nhds_zero_iff.2 h).congr (by simp)
  have a := Setup.co_mul (z (tendsto_near (tame_div f.2.one) lim)) (z lim') (q.2.mono k)
  have b : F.co (F.near W U) (f - t • 1) = 0 := Flat.cls ⟨p.1.mono k, p.2.mono k⟩ (f - t • 1).2.one
  refine ⟨t, lim, ?_⟩
  rw [show g * f = (g - s • 1) * (f - t • 1) + s • (f - t • 1) + t • g by ext; simp; ring]
  simp only [map_add, map_smul, a, b, smul_zero, zero_add]

end Atlas

end FormsAsCovers.Infinity.Norm
