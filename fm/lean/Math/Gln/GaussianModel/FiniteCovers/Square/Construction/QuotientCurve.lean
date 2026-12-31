import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers

noncomputable section
namespace FiniteCoverTheory.Square.Build
open GaussianFoundations GaussianFoundations.Motives Lin.Sub Filter Set Sheaf Places MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι : Type} [Finite ι]

structure Seed (c : GaussianFoundations.Curve L Z) (f : Onto Z Z') where
  A : Z' → L.Sub Unit
  alg (z) : c.Alg (A z)
  finite : Integers.FiniteHeight A
  continuous : Continuous A
  injective : Function.Injective A
  off (z) : On c.σ.sitesᶜ (A z)
  tr (u z) : c.tr u (A z) = A (z * f u)

namespace Seed
variable {c : GaussianFoundations.Curve L Z} {f : Onto Z Z'} (b : Seed c f) {X : L.Sub ι} {J : L.Place → ℝ}

theorem alg_copy (g z) : c.Alg (perm g (b.A z)) := c.alg_perm.2 (b.alg z)

theorem eventually_copy (g) : ∀ᶠ y in c.generic, ∀ z, y.Dom (perm g (b.A z)) :=
  (c.eventually_dom (b.alg_copy g 1)).mono fun y h => f.surjective.forall.2 fun u => by simpa [b.tr] using y.dom_tr u h

theorem eventually_dom {D : Class L} {G : Set (Equiv.Perm Site)} (l : D ≤ c.C.toClass) (n : D.IsCountable) (n' : G.Countable) :
    ∀ᶠ y in c.generic, (∀ z, y.Dom (b.A z)) ∧ D ≤ y.Dom ∧ ∀ g ∈ G, ∀ z, y.Dom (perm g (b.A z)) :=
  .and (by simpa using b.eventually_copy 1) <| .and (c.eventually_iff.2 ⟨D, fun _ _ _ h => c.alg_of_const (l h), n, fun _ => id⟩) <|
    (eventually_countable_ball n').2 fun g _ => b.eventually_copy g

theorem pure {y : c.Point} {v s z} (p : y.Pure v s) (d : y.Dom (b.A z)) : val v (b.A z) = val v (y (b.A (z * f s))) := b.tr .. ▸ p.val_eq d

def curve : GaussianFoundations.Curve L Z' where
  C := c.C
  A := b.A
  bdl z := (b.finite.choose_spec z).1
  continuous := b.continuous
  ht_le := b.finite.imp fun _ h z => (h z).2
  injective := b.injective
  rk_translate u n g z K k := by
    obtain ⟨u, rfl⟩ := f.surjective u
    have a i := b.alg_copy (g i) (z i)
    refine .trans ?_ (c.rk_tr u _)
    rw [(c.tr u).map_inf (c.Alg.pi a) (c.alg_of_const k), (c.tr u).map_pi a]; simp [k, b.tr]
  σ := c.σ.restrict fun z => c.reg_of_alg (b.alg z)
  off := b.off
  exists_generic D G l n n' := by
    obtain ⟨y, pure, d, const, copy⟩ := (c.frequently_pure.and_eventually (b.eventually_dom l n n')).exists
    refine ⟨fun z => y (b.A z), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩,
      fun h => pure (measure_mono_null (by rintro v ⟨s, -, p⟩; exact ⟨f s, fun z => b.pure p (d z)⟩) h)⟩
    have a i := copy _ (m i) (z i)
    refine .trans ?_ (y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)))
    rw [y.emb.map_inf (y.Dom.pi a) (const k), y.emb.map_pi a]; simp [l k]

theorem alg_le : b.curve.Alg ≤ c.Alg := Constants.algebraic_mono b.alg

theorem tr_eq (u) (h : b.curve.Alg X) : b.curve.tr (f u) X = c.tr u X :=
  b.curve.alg_ext (b.curve.tr (f u)) ((c.tr u).restrict b.alg_le) (fun _ h => (b.curve.tr_const h).trans (c.tr_const h).symm)
    (fun g z => by rw [b.curve.tr_perm, b.curve.tr_code]; exact ((c.tr_perm ..).trans (congrArg _ (b.tr ..))).symm) h

theorem regular (h : b.curve.Regular J) : c.Regular J :=
  h.imp fun _ h => ⟨fun n => Constants.sheaves_mono (fun z => c.reg_of_alg (b.alg z)) (h.1 n), h.2⟩

theorem van_eq (h : b.curve.Regular J) (k) : b.curve.σ.van k J = c.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom b.curve.σ h countable_empty
  have := tendsto_nhds_unique (b.curve.σ.vanLaws.tendsto d t k)
    (c.σ.vanLaws.tendsto (fun n => ⟨Constants.sheaves_mono (fun z => c.reg_of_alg (b.alg z)) (d n).1, (d n).2⟩) t k)
  ext x; simpa using SetLike.ext_iff.1 this fun p => x p.1

structure Over (y : c.Point) (y' : b.curve.Point) : Prop where
  fine : y.Fine
  fine' : y'.Fine
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L.Sub ι) : y' X = y X
  pure {v s} : y.Pure v s → y'.Pure v (f s)

theorem exists_over : ∃ y y', b.Over y y' := by
  obtain ⟨P, a, n, h'⟩ := b.curve.eventually_iff.1 Curve.fine
  obtain ⟨D, G, l, n, n', one, le⟩ := b.curve.exists_over a n
  obtain ⟨y, fine, d, const, copy⟩ := (Curve.fine.and (b.eventually_dom l n n')).exists
  have closed : (b.curve.Over D G).Closed := Class.closed_span _ _
  have dom : b.curve.Over D G ≤ y.Dom := y.closed.span_le.2 ⟨const, fun p => copy _ p.1.2 _⟩
  have alg : b.curve.Over D G ≤ b.curve.Alg := b.curve.closed_alg.span_le.2 ⟨fun _ _ _ h => b.curve.alg_of_const (l h), by simp⟩
  have self {g} (m : g ∈ G) z : b.curve.Over D G (perm g (b.curve.A z)) :=
    Class.span_self D (fun p : G × Z' => perm p.1.1 (b.curve.A p.2)) (⟨g, m⟩, z)
  let y' : b.curve.Point :=
    { Dom := b.curve.Over D G
      emb := y.emb.restrict dom
      closed := closed
      dom_code z := by simpa using self one z
      dom_tr u X h := (((b.curve.tr u).closed_preimage b.curve.closed_alg closed).span_le.2
        ⟨fun _ _ _ h => ⟨b.curve.alg_of_const (l h), by simpa [l h] using Class.le_span _ _ h⟩,
          fun p => ⟨alg (self p.1.2 _), by simpa using self p.1.2 _⟩⟩ h).2
      dom_le k const code := k.span_le.2 ⟨fun _ _ _ h => const ⟨Class.le_span _ _ h, l h⟩, fun p => code _ _ (self p.1.2 _)⟩
      const := y.const
      map_const := y.map_const
      map_perm := y.map_perm }
  exact ⟨y, y', fine, h' y' le, dom, fun _ => rfl, fun p z => b.pure p (d z)⟩

theorem K_eq (h : ∀ φ, IsProfile φ → ∀ k, b.curve.K k (φ ∘ Z'.toLine) = c.K k (φ ∘ Z.toLine)) {φ : Z' → ℝ} (p : IsProfile φ)
    (p' : IsProfile (φ ∘ f)) (k) : b.curve.K k φ = c.K k (φ ∘ f) := by
  obtain ⟨y, y', o⟩ := b.exists_over
  have val {φ} (p : IsProfile φ) k : y (b.curve.K k φ) = c.σ.van k (y'.graph φ) := by
    rw [← o.apply, o.fine'.apply_K p, b.van_eq (o.fine'.regular p)]
  let ψ (n : ℕ) := Crossings.intervalSlab .line 1 (-n) n
  have same n : y'.graph (ψ n ∘ Z'.toLine) =ᵐ[volume] y.graph (ψ n ∘ Z.toLine) := by
    have q : IsProfile (ψ n) := Crossings.isProfile_band zero_le_one
    have a := Integers.Box.isProfile_comp Z.toLine q
    have a' := Integers.Box.isProfile_comp Z'.toLine q
    exact c.σ.ae_eq_of_van (b.regular (o.fine'.regular a')) (o.fine.regular a) fun k => by rw [← val a', h _ q, o.fine.apply_K a]
  rw [← y.emb.eq_iff (o.dom (o.fine'.dom_K p k)) (o.fine.dom_K p' k), val p, o.fine.apply_K p']
  refine Vanishing.van_congr _ ((ae_all_iff.2 same).mono fun v e => ?_) k
  obtain ⟨n, l⟩ := exists_nat_gt (max |Z.pos (y.offset v)| |Z'.pos (y'.offset v)|)
  simp only [max_lt_iff, abs_lt] at l
  replace e : y'.unit v = y.unit v := by simpa [Curve.Point.graph, ψ, Crossings.intervalSlab_apply, l] using e n
  obtain z | u := (y.unit_nonneg v).eq_or_lt'
  · simp [Curve.Point.graph, e, z]
  · simp [Curve.Point.graph, e, (o.pure (Curve.Point.pure_of_unit u)).offset_eq]

end Seed

open Integers GaloisCurveConstruction Galois

theorem exists_seed {L₀ : Lin} [World L₀] [HasCopies L₀] {Θ : Integers.Theta L₀} {N : Cover Θ Z} {M : Cover Θ Z'} {f} (r : Restricts N M f)
    (R : Realisation N L) : ∃ (b : Seed R.curve f) (R' : Realisation M L), R'.ext = R.ext ∧ R'.curve = b.curve ∧
      ∀ φ, IsProfile φ → IsProfile (φ ∘ f) → ∀ k, b.curve.K k φ = R.curve.K k (φ ∘ f) := by
  obtain ⟨A, a, fin, inj, gen⟩ := M.exists_generator
  obtain ⟨S, count, o⟩ := exists_on_of_continuous (M.act.continuous a)
  obtain ⟨π, d⟩ := Site.exists_disjoint count R.curve.σ.countable
  have mem z : N.field (M.act z A) := (r.mem.1 (M.act.mem z a)).1
  let b : Seed R.curve f :=
    { A z := perm π (R.ext (M.act z A))
      alg z := R.curve.alg_perm.2 (R.alg (mem z))
      finite := fin.imp fun C h z => have e := R.ext.bdl_iff.2 (h z).1
        ⟨Invariant.bdl_perm π e, ((Invariant.ht_perm π e).trans (R.ext.ht_eq (h z).1)).trans_le (h z).2⟩
      continuous := (perm π).continuous.comp (R.ext.continuous.comp (M.act.continuous a))
      injective _ _ e := inj (by simpa using e)
      off z := On.compl (On.image (R.ext.on_iff.2 (o z)) π) d
      tr u z := by rw [R.curve.tr_perm, R.tr_ext (mem z), ← r.act (M.act.mem z a), M.act.mul_apply _ _ a] }
  let R' : Realisation M L := { R with
    curve := b.curve
    alg m := (fieldOf_le (F := .preimage R.ext.toFieldEmbedding ⟨b.curve.Alg, b.curve.closed_alg, fun _ _ => b.curve.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => b.curve.alg_of_const (R.const n), fun z => b.curve.alg_perm.1 (b.curve.alg_code z)⟩ (gen.ge m)
    code := ⟨perm π A, M.field.perm_mem π a, fun z => by rw [(M.act z).map_perm π a, R.ext.map_perm]; rfl⟩ }
  exact ⟨b, R', rfl, rfl, fun _ => b.K_eq fun φ p k => (Box.K_eq R' p k).trans (Box.K_eq R p k).symm⟩

end FiniteCoverTheory.Square.Build
