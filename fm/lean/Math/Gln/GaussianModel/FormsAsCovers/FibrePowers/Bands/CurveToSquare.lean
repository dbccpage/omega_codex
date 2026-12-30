import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Equation
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.SmallHeight
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Heights
import Gln.GaussianModel.AllRanks.Heights.Embeddings
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Lin.Sub Filter Topology Grand
open Maass (tiltHt)
variable {L L' Ω : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t η : ℝ}

variable (N) in
def back (p : Copy L' L) (X : L'.Sub ι) : (CoverField.of N).lin.Sub ι := Classical.epsilon fun Y => (CoverField.of N).incl Y = p X

local notation "𝔽" => CoverField.of N

section
variable {X Y : L'.Sub ι} (x : R.curve.Alg X)
include x
theorem incl_back : ∀ᶠ p : Copy L' L in R.ext.copies, p.dom X ∧ (𝔽).incl (back N p X) = p X := by
  filter_upwards [R.ext.eventually_dom X, R.alg_le_above x] with p d m
  exact ⟨d, Classical.epsilon_spec (p := fun Y => (𝔽).incl Y = p X) (N.field.exists_incl m)⟩

theorem back_inf (y : R.curve.Alg Y) : ∀ᶠ p in R.ext.copies, back N p (X ⊓ Y) = back N p X ⊓ back N p Y := by
  filter_upwards [incl_back R x, incl_back R y, incl_back R (Class.inf _ x y)] with p a b c
  exact (𝔽).incl.eq_iff.1 (by rw [Hom.map_inf, a.2, b.2, c.2]; exact p.emb.map_inf a.1 b.1)

theorem back_comap (f : Mat κ ι) : ∀ᶠ p in R.ext.copies, back N p (X.comap f) = (back N p X).comap f := by
  filter_upwards [incl_back R x, incl_back R (Class.comap _ (f := f) x)] with p a c
  exact (𝔽).incl.eq_iff.1 (by rw [Hom.map_comap, a.2, c.2]; exact p.emb.map_comap f a.1)

theorem back_map (f : Mat ι κ) : ∀ᶠ p in R.ext.copies, back N p (X.map f) = (back N p X).map f := by
  filter_upwards [incl_back R x, incl_back R (Class.map _ (f := f) x)] with p a c
  exact (𝔽).incl.eq_iff.1 (by rw [Hom.map_map, a.2, c.2]; exact p.emb.map_map f a.1)

theorem back_perm : ∀ᶠ p in R.ext.copies, ∀ g, back N p (perm g X) = perm g (back N p X) := by
  filter_upwards [incl_back R x] with p a g
  have e : (𝔽).incl (perm g (back N p X)) = p (perm g X) := by rw [(𝔽).incl.map_perm, a.2]; exact (p.map_perm g a.1).symm
  exact (𝔽).incl.eq_iff.1 ((Classical.epsilon_spec (p := fun Y => (𝔽).incl Y = p (perm g X)) ⟨_, e⟩).trans e.symm)

theorem on_back {S} (o : On S X) : ∀ᶠ p in R.ext.copies, On S (back N p X) :=
  (back_perm R x).mono fun _ e => let ⟨T, l, c, f⟩ := o; ⟨T, l, c, fun g h => by rw [← e, f g h]⟩
end

theorem back_top : ∀ᶠ p in R.ext.copies, back N p (⊤ : L'.Sub ι) = ⊤ :=
  (incl_back R (Class.top (ι := ι) _)).mono fun p a => (𝔽).incl.eq_iff.1 (a.2.trans (by simp))

theorem back_ker (f : Mat ι κ) : ∀ᶠ p in R.ext.copies, back N p (ker f : L'.Sub ι) = ker f :=
  (incl_back R (X := ker f) (by in_class)).mono fun p a => (𝔽).incl.eq_iff.1 (a.2.trans (by simp))

theorem back_const {X : L'.Sub ι} (x : R.curve.C X) : ∀ᶠ p in R.ext.copies, ∃ Y, (𝔽).const Y = back N p X :=
  (incl_back R (R.curve.alg_of_const x)).mono fun p a => let ⟨Y, _, e⟩ := (𝔽).consts_iff.2 (a.2 ▸ p.neutral a.1 (R.curve.C.neutral x)); ⟨Y, e⟩

def Tied (A : R.curve.Point → L'.Sub ι) (B : Copy L' L → (𝔽).Sq.Sub ι) (s : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X Y : L'.Sub κ) (f : Mat κ ι), R.curve.Alg X ∧ Bdl X ∧ ht X ≤ s ∧ R.curve.Alg Y ∧
    (∀ᶠ y : R.curve.Point in R.curve.generic, A y = (X ⊓ y Y).map f) ∧ ∀ᶠ p in R.ext.copies, B p = ((𝔽).leg₁ (back N p X) ⊓ (𝔽).leg₂ (back N p Y)).map f

theorem map_inf_map (X Y : Ω.Sub κ) (X' Y' : Ω.Sub μ) (f : Mat κ ι) (g : Mat μ ι) : (X ⊓ Y).map f ⊓ (X' ⊓ Y').map g =
    (X.comap .fst ⊓ X'.comap .snd ⊓ ker (f.comp .fst - g.comp .snd) ⊓ (Y.comap .fst ⊓ Y'.comap .snd)).map (f.comp .fst) := by
  ext x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map]
  constructor
  · rintro ⟨⟨u, a, rfl⟩, v, b, e⟩; exact ⟨Sum.elim u v, by simp [a, b, e], by simp⟩
  · rintro ⟨u, ⟨⟨⟨a, b⟩, e⟩, c, d⟩, rfl⟩
    exact ⟨⟨_, ⟨Lin.Sub.mem_comap.1 a, Lin.Sub.mem_comap.1 c⟩, by simp⟩, _, ⟨Lin.Sub.mem_comap.1 b, Lin.Sub.mem_comap.1 d⟩, Eq.symm (by simpa [sub_eq_zero] using e)⟩

theorem comap_map_inf (X Y : Ω.Sub κ) (f : Mat κ ι) (g : Mat μ ι) :
    ((X ⊓ Y).map f).comap g = (X.comap .fst ⊓ ker (f.comp .fst - g.comp .snd) ⊓ Y.comap .fst).map .snd := by
  ext x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map, Lin.Sub.mem_comap]
  constructor
  · rintro ⟨u, a, e⟩; exact ⟨Sum.elim u x, by simp [a, e], by simp⟩
  · rintro ⟨u, ⟨⟨a, e⟩, c⟩, rfl⟩; exact ⟨_, ⟨a, c⟩, by simpa [sub_eq_zero] using e⟩

theorem isPacking_hom {Ω' : Lin} (φ : Hom Ω Ω') {Φ : Ω.Sub (ι ⊕ Unit)} (h : IsPacking Φ) : IsPacking (φ Φ) :=
  ⟨h.source.elim fun Q e => ⟨φ Q, by rw [← Hom.map_map, e, Lax.map_pow]⟩, by simpa using congrArg (φ ·) h.target, by simpa using congrArg (φ ·) h.functional,
    by simpa using congrArg (φ ·) h.injective⟩

namespace Tied
variable {R} {A A' : R.curve.Point → L'.Sub ι} {B B' : Copy L' L → (CoverField.of N).Sq.Sub ι} {X : L'.Sub ι}

theorem congr (h : Tied R A B s) (a : ∀ᶠ y in R.curve.generic, A' y = A y) (b : ∀ᶠ p in R.ext.copies, B' p = B p) (l : s ≤ t) : Tied R A' B' t :=
  let ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h; ⟨κ, i, X, Y, f, x, k, h.trans l, y, EventuallyEq.trans a c, EventuallyEq.trans b d⟩

theorem mono (h : Tied R A B s) (l : s ≤ t) : Tied R A B t := h.congr (by simp) (by simp) l
theorem nonneg : Tied R A B s → 0 ≤ s := fun ⟨_, _, _, _, _, _, k, h, _⟩ => (ht_nonneg k).trans h

theorem left (x : R.curve.Alg X) (b : Bdl X) : Tied R (fun _ => X) (fun p => (𝔽).leg₁ (back N p X)) (ht X) :=
  ⟨ι, _, X, ⊤, 1, x, b, le_rfl, Class.top _, by simp, (back_top R (ι := ι)).mono fun p e => by simp [e]⟩

theorem const (x : R.curve.C X) : Tied R (fun _ => X) (fun p => (𝔽).leg₁ (back N p X)) 0 :=
  (left (R.curve.alg_of_const x) (R.curve.finiteHeight_of_const x)).mono (R.curve.C.neutral x).2.le

theorem right (x : R.curve.Alg X) : Tied R (fun y => y X) (fun p => (𝔽).leg₂ (back N p X)) 0 :=
  ⟨ι, _, ⊤, X, 1, Class.top _, Class.top _, by simp, x, by simp, (back_top R (ι := ι)).mono fun p e => by simp [e]⟩

protected theorem map (h : Tied R A B s) (g : Mat ι μ) : Tied R (fun y => (A y).map g) (fun p => (B p).map g) s :=
  let ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  ⟨κ, i, X, Y, g.comp f, x, k, h, y, c.mono fun _ e => by simp only [e, Lin.Sub.map_map], d.mono fun _ e => by simp only [e, Lin.Sub.map_map]⟩

protected theorem comap (h : Tied R A B s) (g : Mat μ ι) : Tied R (fun y => (A y).comap g) (fun p => (B p).comap g) s := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  have n : R.curve.C (ker (f.comp .fst - g.comp .snd)) := by in_class
  have z := hasSize_zero.1 (((HasSize.of_height_le₂ k h).comap .fst).inf_neutral (R.curve.C.neutral n))
  refine ⟨κ ⊕ μ, _, _, Y.comap .fst, .snd, Class.inf _ (Class.comap _ x) (R.curve.alg_of_const n), z.1, z.2, Class.comap _ y, ?_, ?_⟩
  · filter_upwards [c, R.curve.eventually_dom y] with p e d
    rw [e, comap_map_inf, p.emb.map_comap _ d]
  · filter_upwards [d, back_inf R (Class.comap _ (f := .fst) x) (R.curve.alg_of_const n), back_comap R x (.fst : Mat (κ ⊕ μ) κ), back_comap R y (.fst : Mat (κ ⊕ μ) κ),
      back_ker R (f.comp .fst - g.comp .snd)] with p e₀ e₁ e₂ e₃ e₄
    simp only [e₀, comap_map_inf, e₁, e₂, e₃, e₄, Hom.map_inf, Hom.map_comap, Lax.map_bot]

protected theorem inf (h : Tied R A B s) (h' : Tied R A' B' t) : Tied R (fun y => A y ⊓ A' y) (fun p => B p ⊓ B' p) (s + t) := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  obtain ⟨μ, i', X', Y', g, x', k', h', y', c', d'⟩ := h'
  have n : R.curve.C (ker (f.comp .fst - g.comp .snd)) := by in_class
  have z := (((HasSize.of_height_le₂ k h).prod (.of_height_le₂ k' h')).inf_neutral (R.curve.C.neutral n))
  rw [add_zero, hasSize_zero] at z
  have pr {X : L'.Sub κ} {X' : L'.Sub μ} (x : R.curve.Alg X) (x' : R.curve.Alg X') :
      ∀ᶠ p in R.ext.copies, back N p (X.prod X') = (back N p X).comap .fst ⊓ (back N p X').comap .snd := by
    filter_upwards [back_inf R (Class.comap _ (f := .fst) x) (Class.comap _ (f := .snd) x'), back_comap R x (.fst : Mat (κ ⊕ μ) κ),
      back_comap R x' (.snd : Mat (κ ⊕ μ) μ)] with p a b c using by rw [Lin.Sub.prod, a, b, c]
  refine ⟨κ ⊕ μ, _, _, Y.prod Y', f.comp .fst, Class.inf _ (Class.prod _ x x') (R.curve.alg_of_const n), z.1, z.2, Class.prod _ y y', ?_, ?_⟩
  · filter_upwards [c, c', R.curve.eventually_dom y, R.curve.eventually_dom y'] with p e e' d d'
    rw [e, e', map_inf_map, p.emb.map_prod d d']; rfl
  · filter_upwards [d, d', back_inf R (Class.prod _ x x') (R.curve.alg_of_const n), pr x x', pr y y', back_ker R (f.comp .fst - g.comp .snd)] with p e e' e₁ e₂ e₃ e₄
    simp only [e, e', map_inf_map, e₁, e₂, e₃, e₄, Hom.map_inf, Hom.map_comap, Lax.map_bot]

protected theorem sup (h : Tied R A B s) (h' : Tied R A' B' t) : Tied R (fun y => A y ⊔ A' y) (fun p => B p ⊔ B' p) (s + t) := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (h'.comap _)).map _

protected theorem relSymm {A : _ → L'.Sub (ι ⊕ κ)} {B} (h : Tied R A B s) : Tied R (fun y => (A y).relSymm) (fun p => (B p).relSymm) s := h.comap _

protected theorem relComp {A : _ → L'.Sub (ι ⊕ κ)} {A' : _ → L'.Sub (κ ⊕ μ)} {B B'} (h' : Tied R A' B' t) (h : Tied R A B s) :
    Tied R (fun y => (A' y).relComp (A y)) (fun p => (B' p).relComp (B p)) (s + t) := ((h.comap _).inf (h'.relSymm.comap _)).map _

protected theorem perm (h : Tied R A B s) (g) : Tied R (fun y => perm g (A y)) (fun p => perm g (B p)) s := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  refine ⟨κ, i, perm g X, perm g Y, f, by simpa, by simpa, by rwa [ht_perm g k], by simpa, c.mono fun p e => ?_, ?_⟩
  · simp only [e, Hom.map_map, Hom.map_inf, p.map_perm]
  · filter_upwards [d, back_perm R x, back_perm R y] with p e a b
    simp only [e, a, b, Hom.map_map, Hom.map_inf, SitedFieldEmbedding.map_perm]

theorem exists_on (h : Tied R A B s) : ∃ S : Set Site, S.Countable ∧ (∀ᶠ y in R.curve.generic, On S (A y)) ∧ ∀ᶠ p in R.ext.copies, On S (B p) := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  obtain ⟨S, a, o⟩ := GaussianFoundations.exists_on X
  obtain ⟨T, b, o'⟩ := GaussianFoundations.exists_on Y
  refine ⟨S ∪ T, a.union b, c.mono fun p e => e ▸ Class.map _ (Class.inf _ (On.mono o (by simp)) (p.on (On.mono o' (by simp)))), ?_⟩
  filter_upwards [d, on_back R x o, on_back R y o'] with p e u v
  exact e ▸ Class.map _ (Class.inf _ ((𝔽).leg₁.on (On.mono u (by simp))) ((𝔽).leg₂.on (On.mono v (by simp))))

theorem size_slice (h : Tied R A B s) : ∀ᶠ y in R.curve.generic, Bdl (A y) ∧ ht (A y) ≤ s := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  exact c.mono fun p e => e ▸ hasSize_zero.1 (((HasSize.of_height_le₂ k h).inf_neutral (R.curve.C.neutral (p.const Y))).map f)

theorem size (h : Tied R A B s) : ∀ᶠ p in R.ext.copies, HasSize ((𝔽).sight (B p)) s 0 := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, d⟩ := h
  filter_upwards [d, incl_back R x] with p e a
  have l := p.ht_le a.1 k
  rw [e, Hom.map_map, Hom.map_inf, CoverField.sight_leg₁, CoverField.sight_leg₂, a.2]
  exact ((HasSize.of_height_le₂ ((Cover.stay L).bdl_iff.2 l.1) (((Cover.stay L).ht_eq l.1).trans_le (l.2.trans h))).inf_neutral ((𝔽).neutral_frozen _)).map f

variable [RegularDivisors L'] [MovingDivisors R.curve] [PurePlaces R.curve] [Graphs R.curve] [GraphHeights R.curve] [GraphBoxes R.curve]

theorem bundle_translate_and_height (x : R.curve.Alg X) (b : Bdl X) (z : Z) : Bdl (R.curve.tr z X) ∧ ht (R.curve.tr z X) = Z.exp z * ht X := by
  cases isEmpty_or_nonempty ι
  · simp [show X = ⊤ from top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem X]
  obtain ⟨S, c, o⟩ := GaussianFoundations.exists_on X
  obtain ⟨Φ, p, k, o'⟩ := R.curve.C.ample.exists_packing ι c
  have n := R.curve.C.neutral k; have a := R.curve.alg_of_const k
  have h : Bdl (R.curve.tr z (pack Φ X)) ∧ ht (R.curve.tr z (pack Φ X)) = _ := R.curve.square.ht_tr (Class.pack _ a x) (Bdl.pack n.1 b) z
  rw [show R.curve.tr z (pack Φ X) = pack Φ (R.curve.tr z X) by
    rw [pack, PHom.map_map _ _ (Class.inf _ a (Class.comap _ x)), PHom.map_inf _ a (Class.comap _ x), PHom.map_comap _ _ x, R.curve.tr_const k]; rfl] at h
  have i : Indep (R.curve.tr z X) Φ := ⟨S, R.curve.on_tr z o, o'⟩
  have b' := p.bundle_of_bundle_pack n i h.1
  rw [p.ht_pack n b' i, p.ht_pack n b ⟨S, o, o'⟩, ← mul_div_assoc, div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at h
  exact ⟨b', h.2⟩

theorem exists_tr (h : Tied R A B s) (z : Z) : ∃ B', Tied R (fun y => R.curve.tr z (A y)) B' (Z.exp z * s) := by
  obtain ⟨κ, i, X, Y, f, x, k, h, y, c, -⟩ := h
  have l := bundle_translate_and_height x k z
  refine ⟨_, κ, i, R.curve.tr z X, Y, f, R.curve.alg_tr z x, l.1, l.2.trans_le (mul_le_mul_of_nonneg_left h (Z.exp_pos z).le), y, c.mono fun p e => ?_, .of_forall fun _ => rfl⟩
  have a := R.curve.alg_of_const (p.const Y)
  simp only [e, PHom.map_map _ f (Class.inf _ x a), PHom.map_inf _ x a, R.curve.tr_const (p.const Y)]

theorem exists_rk (h : Tied R A B s) : ∃ r, (∀ᶠ y in R.curve.generic, rk (A y) = r) ∧ ∀ᶠ p in R.ext.copies, rk (B p) = r := by
  obtain ⟨κ, i, X, Y, f, x, -, -, y, c, d⟩ := h
  have key {X : L'.Sub κ} (x : R.curve.Alg X) : ∃ r, (∀ᶠ p : R.curve.Point in R.curve.generic, rk (X ⊓ p Y) = r) ∧
      ∀ᶠ p in R.ext.copies, rk ((𝔽).leg₁ (back N p X) ⊓ (𝔽).leg₂ (back N p Y)) = r := by
    obtain ⟨_, t⟩ := (distant_inf R.curve x y).exists
    refine ⟨_, (distant_inf R.curve x y).mono fun _ u => tendsto_nhds_unique u t, ?_⟩
    choose z pos act using fun n : ℕ => (exists_act_frob N n).2
    have far : Tendsto (fun n : ℕ => (n : ℝ)) atTop (cocompact ℝ) := tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact
    have far' : Tendsto z atTop (cocompact Z) := (tendsto_comap_iff.2 (by simpa [Function.comp_def, pos] using far)).mono_right (comap_cocompact_le Z.continuous_pos)
    filter_upwards [incl_back R x, incl_back R y, eventually_countable_forall.2 fun n => (R.eventually_tr y (z n)).and (R.ext.eventually_dom (R.curve.tr (z n) Y))]
      with p a b e
    refine tendsto_nhds_unique (((𝔽).isFree_legs _ _).comp far) ((t.comp far').congr fun n => ?_)
    refine (p.emb.rk_eq (p.dom.inf a.1 (e n).2)).symm.trans (.trans ?_ ((𝔽).incl.rk_eq _))
    rw [Hom.map_inf, CoverField.incl_flow, ← act n (X := (𝔽).incl (back N p Y)) (N.field.incl_mem _), a.2, b.2, p.emb.map_inf a.1 (e n).2, (e n).1]
  obtain ⟨r, a, b⟩ := key x
  have n : R.curve.Alg (ker f) := by in_class
  obtain ⟨r', a', b'⟩ := key (Class.inf _ x n)
  refine ⟨r - r', ?_, ?_⟩
  · filter_upwards [c, a, a'] with p e u v
    rw [e, ← u, ← v, inf_right_comm, ← rk_exact f (X ⊓ p Y), add_sub_cancel_left]
  · filter_upwards [d, b, b', back_inf R x n, back_ker R f] with p e u v e₁ e₂
    rw [e₁, e₂, Hom.map_inf, Hom.map_comap, Lax.map_bot, inf_right_comm] at v
    rw [e, ← u, ← v]; exact eq_sub_of_add_eq' (rk_exact ..)

theorem exists_dist (h : Tied R A B s) (h' : Tied R A' B' t) :
    ∃ r, (∀ᶠ y in R.curve.generic, dist (A y) (A' y) = r) ∧ ∀ᶠ p in R.ext.copies, dist (B p) (B' p) = r := by
  obtain ⟨r, a, b⟩ := (h.sup h').exists_rk
  obtain ⟨r', a', b'⟩ := (h.inf h').exists_rk
  exact ⟨r - r', by filter_upwards [a, a'] with _ u v using u ▸ v ▸ dist_eq_rk .., by filter_upwards [b, b'] with _ u v using u ▸ v ▸ dist_eq_rk ..⟩

theorem nearIso {A : _ → L'.Sub (Unit ⊕ Unit)} {B} (h : Tied R A B s) (n : ∀ᶠ y in R.curve.generic, NearIso (A y) η) : ∀ᶠ p in R.ext.copies, NearIso (B p) η := by
  obtain ⟨_, a₁, b₁⟩ := h.exists_rk
  obtain ⟨_, a₂, b₂⟩ := (h.comap .inl).exists_rk
  obtain ⟨_, a₃, b₃⟩ := (h.comap .inr).exists_rk
  obtain ⟨y, n, rfl, rfl, rfl⟩ := (n.and (a₁.and (a₂.and a₃))).exists
  filter_upwards [b₁, b₂, b₃] with p e₁ e₂ e₃
  rwa [NearIso, e₁, e₂, e₃]

theorem tilt_unit {A : _ → L'.Sub Unit} {B} (h : Tied R A B s) (rich : (consts R.curve).Rich) (q : 0 < η) (η1 : η ≤ 1)
    (small : ∀ᶠ y in R.curve.generic, ht (A y) ≤ η * η) : ∀ᶠ p in R.ext.copies, tiltHt 1 ((𝔽).sight (B p)) ≤ 10 * η := by
  obtain ⟨S, cS, oA, oB⟩ := h.exists_on
  obtain ⟨F, l, d⟩ := R.curve.square.exists_factor cS η
  have W := F.width_pos
  choose α thin diag le using fun n : ℕ => ((R.curve.square.eventually_diagonal (Nat.one_div_pos_of_nat (n := n))).and
    ((R.curve.square.eventually_diagonal q).and (R.curve.square.eventually_mass_le q))).exists
  have low (n) : ∃ z, ∀ m, ∃ B', Tied R (fun y => sieve R.curve.square z (F.T η) (F.K (α n) ⊔ A y) m) B' (η * η * (mass (α n) / F.width)) := by
    have e := (left (R := R) (F.alg_K (α n)) (F.bundle_kernel_of_finite (diag n).fin)).sup h
    have t0 : 0 < η * η * (mass (α n) / F.width) := by have := (diag n).mass_pos; positivity
    generalize η * η * (mass (α n) / F.width) = t at *
    generalize ht (F.K (α n)) + s = s' at e
    have := e.nonneg
    refine ⟨Z.real (Real.log (t / (t + s'))), Nat.rec ⟨_, (const (F.const_T η)).mono t0.le⟩ fun m ⟨_, k⟩ => ((k.inf e).exists_tr _).imp fun _ k => k.mono ?_⟩
    rw [Z.exp_real, Real.exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]
  choose z B' low using low
  have K (n) := F.bundle_kernel_inf_truncation (diag n).fin l
  have cert (n m) := ((low n m).sup (left (Class.inf _ (F.alg_K (α n)) (R.curve.alg_of_const (F.const_T η))) (K n).1)).inf (const (F.const_T (mass (α n))))
  choose r rA rB using fun n m => (cert n m).exists_dist (h.inf (const (F.const_T (mass (α n)))))
  obtain ⟨n, m, near⟩ : ∃ n m, r n m ≤ 7 * η * (mass (α n) / F.width) := by
    have alg : ∀ᶠ y in R.curve.generic, R.curve.Alg (A y) :=
      let ⟨_, _, _, Y, _, x, _, _, _, c, _⟩ := h; c.mono fun p e => e ▸ Class.map _ (Class.inf _ x (R.curve.alg_of_const (p.const Y)))
    obtain ⟨y, ⟨⟨a, b, -⟩, o, small⟩, k⟩ := (((alg.and h.size_slice).and (oA.and small)).and (eventually_countable_forall.2 fun n =>
      eventually_countable_forall.2 fun m => (rA n m).and (low n m).size_slice)).exists
    obtain ⟨δ, p, e⟩ := R.curve.square.hasBasis_thin.eventually_iff.1 (eventually_exists_of_small_height F a b (On.mono o d.subset_compl_right) q l q small)
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt p
    obtain ⟨m, e⟩ := e ((thin n).mono lt.le) (z n)
    exact ⟨n, m, (k n m).1.ge.trans (e (k n m).2.1 (k n m).2.2)⟩
  have cQ : R.curve.C (F.T (mass (α n))) := F.const_T _
  obtain ⟨E, cE, oE, compl⟩ := rich.exists_isCompl_off (Maass.le_baseConstantPart (show consts R.curve _ from cQ)) cS (F.on_T' d.subset_compl_left)
  have Q := const (R := R) cQ; have E' := const (R := R) (X := E) cE
  obtain ⟨_, a₁, b₁⟩ := Q.exists_rk
  obtain ⟨_, a₂, b₂⟩ := (Q.inf E').exists_rk
  obtain ⟨_, a₃, b₃⟩ := (Q.sup E').exists_rk
  obtain ⟨-, rfl, rfl, rfl⟩ := (a₁.and (a₂.and a₃)).exists
  have pos := (diag n).mass_pos
  have r0 : 0 < mass (α n) / F.width := by positivity
  have rQ : rk (F.T (mass (α n))) = mass (α n) / F.width := by rw [eq_div_iff W.ne', mul_comm, F.rk_T ((le n).trans l), max_eq_left pos.le]
  have hK : ht (F.K (α n) ⊓ F.T η) ≤ 2 * η * (mass (α n) / F.width) := by
    have := (K n).2
    rw [(diag n).comass, max_eq_left (sub_nonneg.2 (le n))] at this
    rw [← mul_div_assoc, le_div_iff₀' W]; linarith [(diag n).E_le, mul_pos pos pos]
  filter_upwards [rB n m, (cert n m).size, oB, b₁, b₂, b₃, Q.size, E'.size, on_back R (R.curve.alg_of_const cQ) (F.on_T' d.subset_compl_left),
    on_back R (R.curve.alg_of_const cE) oE] with p e size o r₁ r₂ r₃ nQ nE oQ oE
  have neutral {X : (Cover.ConstantUltralimit L).Sub Unit} (h : HasSize X 0 0) : Neutral X := let k := hasSize_zero.1 h; ⟨k.1, k.2.antisymm (ht_nonneg k.1)⟩
  have k := (size.move ((((𝔽).sight.dist_eq ..).trans e).trans_le near)).tiltHt_le zero_le_one
  have t := Maass.tiltHt_inf_pow (A := (𝔽).sight (B p)) zero_le_one (neutral nQ) (neutral nE) (by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Hom.map_inf, ← Hom.map_sup]
    exact ⟨(eq_of_le_of_rk_le bot_le (by rw [Emb.rk_eq, r₂, compl.inf_eq_bot]; simp)).symm, eq_of_le_of_rk_le le_top (by rw [Emb.rk_eq, r₃, compl.sup_eq_top]; simp)⟩)
    ⟨S, (𝔽).sight.on o, (𝔽).sight.on ((𝔽).leg₁.on oQ)⟩ ⟨S, (𝔽).sight.on o, (𝔽).sight.on ((𝔽).leg₁.on oE)⟩
  rw [pow_unit, ← Hom.map_inf, Emb.rk_eq, r₁, rQ] at t
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right η1 (mul_pos q r0).le]) r0

theorem tilt {A : _ → L'.Sub (Unit ⊕ Unit)} {B} (h : Tied R A B s) (rich : (consts R.curve).Rich) (q : 0 < η) (η1 : η ≤ 1)
    (small : ∀ᶠ y in R.curve.generic, ht (A y) ≤ η * η) : ∀ᶠ p in R.ext.copies, tiltHt 1 ((𝔽).sight (B p)) ≤ 20 * η := by
  obtain ⟨S, cS, oA, oB⟩ := h.exists_on
  obtain ⟨Ψ, pk, n, o⟩ : ∃ Ψ : L.Sub ((Unit ⊕ Unit) ⊕ Unit), IsPacking Ψ ∧ Neutral Ψ ∧ On Sᶜ Ψ :=
    Class.Ample.exists_packing (P := (Neutral : Class L)) ⟨⟨(constants L).closed, (constants L).perm_mem⟩, World.exists_packing⟩ (Unit ⊕ Unit) cS
  have c := R.const n
  have P := ((const (R := R) c).inf (h.comap .fst)).map .snd
  filter_upwards [oB, incl_back R (R.curve.alg_of_const c), R.ext.eventually_fix Ψ, P.tilt_unit rich q η1 (by
    filter_upwards [small, oA, h.size_slice] with y l o' b
    exact ((isPacking_hom R.ext.toHom pk).ht_pack (R.curve.C.neutral c) b.1 ⟨S, o', R.ext.toFieldEmbedding.on o⟩).trans_le ((div_le_self (ht_nonneg b.1) (by norm_num)).trans l))] with p o' e f t
  rw [Hom.map_map, Hom.map_inf, Hom.map_comap, CoverField.sight_leg₁, e.2, f] at t
  have := (tiltHt_pack zero_le_one (isPacking_hom (Cover.stay L).toHom pk) ⟨(Cover.stay L).bdl_iff.2 n.1, ((Cover.stay L).ht_eq n.1).trans n.2⟩
    ⟨S, (𝔽).sight.on o', (Cover.stay L).toFieldEmbedding.on o⟩).ge.trans t
  norm_num at this; linarith
end Tied
end FormsAsCovers.Powers.Bands
