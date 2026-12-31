import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductWithLine

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Summit.Diagonal.True Model
open Grand.Variety hiding Term
open Grand.Limit (IsConvex)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

variable {P P' ι : Type} [Limit.Divisors P] [Limit.Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {D R : P → ℝ} {ε : ℝ}

abbrev up (X : Model P d) : X.F →ₒ X.line.F := X.toLine.change.hom

theorem eventually_under {Q T} (q : X.Near D Q) (t : X.Near R T) (big : 0 < X.vol R) (p : 0 < ε) :
    ∀ᶠ N in X.systems D, ∀ᶠ i in iteratedPairUltrafilter, Under X.k ε N (X.tailChartSectionSet (Q + T) i) := ((systems_frac q t big p).and (systems_finite D)).mono fun _ ⟨h, f⟩ =>
  h.mono fun _ ⟨u, y, γ, inv, small, h⟩ => (under_copy f.countable γ fun _ => mem_image_of_mem _).left ⟨u, y, inv, small, forall_mem_image.2 fun a m => mem_sup_ideal.1 (h a m)⟩

theorem map_fraction {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] (φ : F →ₒ F')
    (const : ∀ a, φ (emb K F a) ∈ range (emb K' F')) {s σ y : F} {g : Laurent.Sym} {A} (m : ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' A) ⊔ ideal K y) :
    ev (φ s) * od (φ σ) ∈ span K'ᵐᵒᵖ ((g • ·) '' (φ '' A)) ⊔ ideal K' (φ y) := by
  obtain ⟨⟨j, e⟩, v, k, dvd⟩ := And.intro (Variety.exists_lift (emb K' F') (φ.comp (emb K F)) const) (mem_sup_ideal.1 m)
  exact mem_sup_ideal.2 ⟨φ v, by simpa [image_image, map_smul] using! map_mem_span j.toRingHom φ.toRingHom.toAddMonoidHom (by simp [e]) k, by simpa using map_dvd φ dvd⟩

theorem sections_systems {K Ω V : Type} [OpField K] [OpField Ω] [Consts K Ω] [HasPoints K Ω] [AddCommGroup V] [Module ℚ V] {e m Q f} {A : Chart K Ω V e} {φ : Ω →ₒ X.F}
    (const : ∀ a, φ (emb K Ω a) ∈ range (emb X.k X.F)) (h : A.Maps (X.chart m) φ f) (q : IsPolytope Q) :
    Tendsto (φ '' ·) (A.variety.sections Q) (X.systems fun p => Q ((X.val m p).comp f)) := tendsto_systems.2 fun ε p => by
  obtain ⟨δ, z, rfl⟩ : ∃ δ > 0, ε = 3 * (δ + δ) := ⟨ε / 6, by positivity, by ring⟩
  obtain ⟨M, pos, le⟩ := X.exists_le_weak (X.isConvex (A.polytope.comp f))
  have pad {Q} (q : IsPolytope Q) : ∃ r > (0 : ℝ), ∀ t ≥ (0 : ℚ), t ≤ r →
      ∀ᶠ i in late, X.IsSystem δ (fun p => Q ((X.val m p).comp f)) (φ '' A.variety.pad (Q + (t : ℝ) • A.H) i) := by
    obtain ⟨η, p, clear⟩ := X.self.terms_cleared (X.isConvex (q.comp f)) (X.isBig_first.smul z).1 (X.isBig_first.smul z).3 z
    refine ⟨_, div_pos p pos, fun t z l => (Powers.tendsto_monomials (X := (X.chart m).variety.toPads) (D := fun G => (Q + (t : ℝ) • A.H) (G.comp f)) h.base
      (fun i => (A.finite_grid i (Q + (t : ℝ) • A.H)).image f) (fun _ => forall_mem_image.2 fun _ m G => m.2 (G.comp _)) |>.congr fun i => ?_).eventually
        (p := X.IsSystem δ _) (self_sections (X := X) m _ ▸ ((X.self.variety m).eventually_finite _).and (clear m _ ((q.add (A.polytope.ratCast_smul z)).comp f) fun x => ?_))⟩
    · rw [Pads.pad, image_mul, image_image, image_image]; exact congrArg (· * _) (image_congr fun _ _ => (h.x _).symm)
    exact add_le_add le_rfl (((mul_le_mul_of_nonneg_left (le_of_abs_le (le x)) (Rat.cast_nonneg.2 z)).trans
      (mul_le_mul_of_nonneg_right l (mul_pos pos (X.weak_pos x)).le)).trans_eq (by field_simp))
  obtain ⟨⟨r, r0, a⟩, s, s0, b⟩ := And.intro (pad q) (pad .zero)
  obtain ⟨t, t0, l⟩ := exists_pos_rat_lt (lt_min r0 s0)
  filter_upwards [A.axioms.eventually_denominator Q (Rat.cast_pos.2 t0) z, A.variety.eventually_finite Q] with N frac fin
  obtain ⟨i, ⟨σ, m, u, γ, y, l, frac⟩, a, b⟩ := (frac.and ((a t t0.le (lt_min_iff.1 l).1.le).and (b t t0.le (lt_min_iff.1 l).2.le))).exists
  obtain ⟨j, e⟩ := Variety.exists_lift (emb X.k X.F) (φ.comp (emb K Ω)) const
  exact IsSystem.div (fin.image _) (u.map φ) (by positivity) ((a.copy γ).congr (finite_tens (fin.image _) (finite_singleton _)) ((φ.rank_map y).trans_le l)
    (tens_subset.2 (forall_mem_image.2 fun s k _ (e : _ = _) => e ▸ map_fraction φ const (frac s k)))) ((b.union ((X.chart 0).variety.one_mem_sections
      (sections_le_systems (X := X) (n := 0) .zero (eventually_isSystem _ z)))).of_span (finite_singleton _) (by
        simpa [image_union, singleton_one] using! map_mem_span j.toRingHom φ.toRingHom.toAddMonoidHom (by simp [e]) m))

section
variable (c : Change X.k X.F X'.k X'.F) (cv : IsConvex D)
include cv

theorem systems_moved : Tendsto (c.hom '' ·) (X.systems D) ((moved X X' c).systems D) := by
  simpa using Scales.systems (X := X) (X' := moved X X' c) (φ := c.hom) (π := id) ⟨one_pos, fun a => ⟨_, (c.const a).symm⟩, ⟨1, one_pos, by simp⟩,
    fun n => let ⟨f, h, v⟩ := (moved X X' c).mono (le_refl n); ⟨n, f, ⟨h.x, h.base.congr fun _ => image_id _⟩, fun p ψ => (DFunLike.congr_fun (v p) ψ).trans (one_mul _).symm⟩⟩ cv cv (by simp)

theorem eventually_moved {U} (m : U ∈ X.systems D) (p : 0 < ε) : ∀ᶠ N in (moved X X' c).systems D, ∃ M ∈ U, Under X'.k ε N (c.hom '' M) := by
  obtain ⟨δ, z, sub⟩ := (hasBasis_systems D).mem_iff.1 m
  have big := X.isBig_first.smul (half_pos z)
  obtain ⟨⟨Q, q⟩, T, t⟩ := And.intro (X.exists_near cv) (X.exists_near big.1)
  refine (eventually_under (X := moved X X' c) ⟨q.1, q.2, q.3⟩ ⟨t.1, t.2, t.3⟩ big.3 p).mono fun N h => ?_
  obtain ⟨i, h, sys⟩ := (h.and (tendsto_systems.1 (q.add t).tendsto_pad _ (half_pos z))).exists
  exact ⟨_, sub ((sys.absorb (half_pos z).le).mono (add_halves δ).le), (X.chart i.1).pad_map (K := X.k) (K' := X'.k) c.hom _ _ ▸ h⟩

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] (B : Fibred 𝓖 X ι)

variable (X') in
structure Wider where
  change : Change X.k X.F X'.k X'.F
  onto : Function.Surjective change.j
  Λ : Type
  [field : OpField Λ]
  [consts : Consts Λ X'.F]
  le (a) : change.hom (emb B.L X.F a) ∈ range (emb Λ X'.F)
  top : Diagonal.True.field (range (emb Λ X'.F) ∪ range (change.hom <| B.T.z ·) ∪ ⋃ i, range (change.hom.comp (B.T.f i))) = ⊤
  apart (i) : IsApart (Legs 𝓖) (change.hom.comp (B.T.f i))
    (Diagonal.True.field (range (emb Λ X'.F) ∪ range (change.hom <| B.T.z ·) ∪ ⋃ j ≠ i, range (change.hom.comp (B.T.f j))))
  Δ : X'.F →ₒ UltraPower X'.F late
  fixed (a) : Δ (emb Λ _ a) = .diag late (emb Λ _ a)
  point (a) : Δ (change.hom a) = .map late change.hom (B.T.Δ a)

attribute [instance] Wider.field Wider.consts

namespace Wider

variable {B} (w : Wider X' B)

abbrev product : Product (Legs 𝓖) (Op (Sht (matrices L) n)) w.Λ X'.F ι where
  f i := w.change.hom.comp (B.T.f i)
  E := B.T.E
  z φ := w.change.hom (B.T.z φ)
  scalar g φ := by rw [← map_smul, B.T.scalar]
  legs i a := let ⟨b, e⟩ := B.T.legs i a; mem_of_eq_of_mem (congrArg w.change.hom e.symm) (w.le b)
  swaps i := (swaps_range X'.k _).mono (range_subset_iff.2 (w.onto.forall.2 fun a => (B.below i ⟨a, rfl⟩).imp fun _ e => (congrArg w.change.hom e).trans (w.change.const a)))
  top := w.top
  apart := w.apart
  rat := w.change.hom.toRingHom.comp B.T.rat
  Δ := w.Δ
  Δ_base := w.fixed
  Δ_factor i s := (w.point (B.T.f i s)).trans (by rw [B.T.Δ_factor, UltraPower.map_diag]; rfl)
  Δ_scalar φ := (w.point _).trans (by rw [B.T.Δ_scalar, UltraPower.map_mk]; rfl)

def Small (_ : Wider X' B) : Type := B.Ω

instance : OpField w.Small := B.ground
instance : Consts w.Small X'.F := ⟨w.change.hom.comp (emb B.Ω X.F)⟩
instance : Consts X'.k w.Small := ⟨(emb X.k B.Ω).comp (Prime.exists_inverse _ w.onto).choose⟩

theorem const (a) : emb X'.k w.Small (w.change.j a) = emb X.k B.Ω a := congrArg (emb X.k B.Ω) ((Prime.exists_inverse _ w.onto).choose_spec.2 a)

instance : HasPoints X'.k w.Small := let _ : Consts X'.k B.Ω := ⟨emb X'.k w.Small⟩; Prime.hasPoints_of_onto (F := B.Ω) _ w.onto w.const

instance : Consts (moved X X' w.change).k w.Small := (inferInstance : Consts X'.k w.Small)
instance : HasPoints (moved X X' w.change).k w.Small := inferInstanceAs (HasPoints X'.k w.Small)

def lower : Change X.k B.Ω X'.k w.Small := .ofOnto w.change.j (.id _) (w.const · |>.symm) w.onto

theorem tower : ∀ a, emb w.Small X'.F (emb X'.k _ a) = emb X'.k X'.F a := w.onto.forall.2 fun a => by rw [const, ← w.change.const, ← B.tower]; rfl

theorem small_le : range (emb w.Small X'.F) ⊆ range (emb w.Λ X'.F) := range_subset_iff.2 fun a =>
  let ⟨b, e⟩ := B.le ⟨a, rfl⟩; mem_of_eq_of_mem (congrArg w.change.hom e.symm) (w.le b)

theorem near (c : IsConvex D) (p : 0 < ε) : ∀ᶠ N in (moved X X' w.change).systems D,
    Under X'.k ε N (Diagonal.True.field (range (emb w.Small X'.F) ∪ (range w.product.z ∪ ⋃ i, range (w.product.f i)))) := by
  filter_upwards [eventually_moved (X := X) (X' := X') w.change c (B.near c (half_pos p)) (half_pos p)] with _ ⟨M, h, k⟩
  have const (a) : w.change.hom (emb X.k X.F a) ∈ range (emb X'.k X'.F) := ⟨_, (w.change.const a).symm⟩
  exact ((k.trans (Diagonal.True.Under.map w.change.hom.toRingHom const h)).mono (add_halves ε).le).right (under_of_span (forall_mem_image.2 fun _ m =>
      subset_span (map_mem_field w.change.hom (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩) <;> apply subset_field
        exacts [.inl ⟨a, rfl⟩, .inr (.inl ⟨a, rfl⟩), .inr (.inr (mem_iUnion.2 ⟨i, a, rfl⟩))]) m)))

set_option maxHeartbeats 800000 in
abbrev fibred : Fibred 𝓖 (moved X X' w.change) ι :=
  have values (i) := (B.values i).map (t := range (emb w.Small X'.F)) w.change.hom (forall_mem_range.2 fun a => ⟨a, rfl⟩)
  have rat (q) : w.product.rat q ∈ range (emb X'.k X'.F) := let ⟨a, e⟩ := B.rat q; ⟨_, (w.change.const a).symm.trans (congrArg _ e)⟩
  have zero := (Near.zero (X := X)).1
  { Ω := w.Small
    L := w.Λ
    ground := (inferInstance : OpField w.Small)
    field := w.field
    consts := (inferInstance : Consts X'.k w.Small)
    points := (inferInstance : HasPoints X'.k w.Small)
    lower := (inferInstance : Consts w.Small X'.F)
    upper := w.consts
    tower := w.tower
    le := w.small_le
    V := B.V
    e := B.e
    dim := B.dim
    chart := B.chart.map w.lower
    stage := B.stage
    exp := B.exp
    maps := ⟨fun φ => congrArg w.change.hom (B.maps.x φ), ((((X.chart B.stage).change w.change).tendsto_sections 0).comp B.maps.base).congr fun _ =>
      image_comm (f := w.change.hom) (g := emb B.Ω X.F) (f' := w.lower.hom) (g' := emb w.Small X'.F) fun _ => rfl⟩
    box := B.box
    vol_box := B.vol_box.trans_eq (B.chart.vol_map w.lower _).symm
    big := B.big
    ratio {N} f ε p := (B.ratio (N := N) f ε p).imp fun D => .imp_right fun h => h.mono fun i ⟨σ, m, u, g, y, l, h⟩ => by
      have pad (D) := B.chart.pad_map (K := X.k) (K' := X'.k) w.lower.hom D i
      refine ⟨w.lower.hom σ, ?_, u, g, w.lower.hom y, l, fun s m => pad _ ▸ map_fraction w.lower.hom (fun a => ⟨_, w.const a⟩) (h s m)⟩
      rw [pad]; simpa [image_union, singleton_one] using! map_mem_span w.lower.j.toRingHom w.lower.hom.toRingHom.toAddMonoidHom (by simp [w.lower.const]) m
    descends c q := ((w.near c (half_pos q)).and (systems_finite _)).mono fun _ k _ m _ p =>
      (w.product.descends (isAmenable 𝓖 B.two) (range_subset_iff.2 fun a => ⟨_, w.tower a⟩) w.small_le rat values k.1 k.2 p m).trans_eq (by ring)
    two := B.two
    T := w.product
    below i := range_subset_iff.2 (w.onto.forall.2 fun a => (B.below i ⟨a, rfl⟩).imp fun _ e => (congrArg w.change.hom e).trans (w.change.const a))
    rat := rat
    values := values
    near := w.near
    𝓣 := B.𝓣
    rays i η q _ v := (B.rays i η q _ (systems_moved w.change zero v)).imp fun _ => .imp_right fun h => h.mono fun _ ⟨A, μ, m, r⟩ =>
      ⟨A, μ, mem_of_eq_of_mem (image_comp w.change.hom (B.T.f i) A) m, r⟩
    boxes ε q V v S s := (eventually_moved w.change zero (B.boxes _ (half_pos q) _ (systems_moved w.change zero v) S s) (half_pos q)).mono
      fun N ⟨_, ⟨R, m, ν, ⟨pos, U, v, card, box⟩, R', M, few, tiny, k⟩, h⟩ => by
      classical
      refine ⟨_, m, ν, ⟨pos, U, (w.change.hom <| v ·), card, fun φ i => ⟨(box φ i).1.map _, (w.point _).trans (by rw [(box φ i).2.1, UltraPower.map_diag]), _, (box φ i).2.2,
        map_mul ..⟩⟩, R'.image w.change.hom, M, Finset.card_image_le.trans few, tiny, ?_⟩
      replace k := k.map w.change.hom.toRingHom w.le
      simp only [OpHom.coe_toRingHom, image_tens, image_tensAll, image_image] at k
      rw [Finset.coe_image]
      exact (((h.enlarge (range_subset_iff.2 fun a => w.small_le ⟨_, w.tower a⟩)).tens (under_of_span subset_span)).trans k).mono (by linarith) }

theorem excess_eq {N : Set X.F} (f : N.Finite) (p : 0 < ε) : excess w.Λ ε (w.change.hom '' N) ∅ = excess B.L ε N ∅ := by
  let _ : Consts B.L X'.F := ⟨w.change.hom.comp (emb B.L X.F)⟩
  have le {a} (m : a ∈ range (emb B.Ω X.F)) : w.change.hom a ∈ range (emb B.L X'.F) := (B.le m).imp fun _ => congrArg w.change.hom
  obtain ⟨_, _, U, Ψ, fix, mem⟩ := w.product.exists_point (Ω := B.L) (isAmenable 𝓖 B.two) (range_subset_iff.2 w.le) (le <| B.const <| B.rat ·) fun i => (B.values i).map _ @le
  obtain ⟨j, e⟩ := Variety.exists_lift (emb w.Λ X'.F) (emb B.L X'.F) w.le
  refine Change.excess ⟨j, w.change.hom, (e · |>.symm), fun t S _ q => ?_⟩ N f ε p
  obtain ⟨b, same, h⟩ := shadow_of_point (Ψ := Ψ) (fun a => e a ▸ fix _) mem (S.finite_toSet.image w.change.hom) (image_subset_iff.2 fun a _ => map_mem_field w.change.hom (by
    rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨_, ⟨i, rfl⟩, a, rfl⟩) <;> apply subset_field
    exacts [.inl ⟨a, rfl⟩, .inr (.inl ⟨a, rfl⟩), .inr (.inr (mem_iUnion.2 ⟨i, a, rfl⟩))]) (B.T.top.ge (Subring.mem_top a))) (emb w.Λ X'.F t)
  exact ⟨b, by simp [same, q.le], fun a m => le_add_of_le_of_nonneg (by rw [← w.change.hom.rank_map, map_mul]; simpa only [← fix, ← map_mul Ψ, Ψ.rank_map] using! h _ ⟨a, m, rfl⟩) q.le⟩

def line : Wider X'.line B where
  change := w.change.trans X'.toLine.change
  onto := w.onto
  Λ := w.fibred.Large
  consts := w.fibred.instConstsLargeFProdRealLine
  le a := w.fibred.mem_range_emb_large (w.le a)
  top := @Product.top _ _ _ _ _ _ _ _ (_) _ (_) w.fibred.lineProduct
  apart := @Product.apart _ _ _ _ _ _ _ _ (_) _ (_) w.fibred.lineProduct
  Δ := @Product.Δ _ _ _ _ _ _ _ _ (_) _ (_) w.fibred.lineProduct
  fixed := @Product.Δ_base _ _ _ _ _ _ _ _ (_) _ (_) w.fibred.lineProduct
  point a := ((exists_line_point (Line.rational X'.k X'.F ℚ) w.Δ).choose_spec.1 (w.change.hom a)).trans <| by
    obtain ⟨z, e⟩ := UltraPower.mk_surjective late (B.T.Δ a)
    show UltraPower.map late (up X') (w.Δ (w.change.hom a)) = UltraPower.map late (w.change.trans X'.toLine.change).hom (B.T.Δ a)
    rw [w.point, ← e, UltraPower.map_mk, UltraPower.map_mk, UltraPower.map_mk]; rfl

end Wider

end FormsAsCovers.Summit.Far.Halves
