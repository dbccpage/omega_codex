import Mathlib
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
open Filter Topology Function
variable {G H A : Type} [Group G] [Group H] [CommRing A]

structure IsCoc (c : G → G → A) : Prop where
  assoc : ∀ x y z, c (x * y) z + c x y = c x (y * z) + c y z
  one : ∀ x, c x 1 = 0

namespace IsCoc
variable {c : G → G → A} (h : IsCoc c)

@[ext] structure E (h : IsCoc c) where
  g : G
  a : A

instance : Mul h.E := ⟨fun x y => ⟨x.g * y.g, x.a + y.a + c x.g y.g⟩⟩
instance : One h.E := ⟨1, 0⟩
instance : Inv h.E := ⟨fun x => ⟨x.g⁻¹, -x.a - c x.g⁻¹ x.g⟩⟩
@[simp] theorem mul_g (x y : h.E) : (x * y).g = x.g * y.g := rfl
@[simp] theorem mul_a (x y : h.E) : (x * y).a = x.a + y.a + c x.g y.g := rfl
@[simp] theorem one_g : (1 : h.E).g = 1 := rfl
@[simp] theorem one_a : (1 : h.E).a = 0 := rfl

include h
theorem one' (x) : c 1 x = 0 := by simpa [h.one] using h.assoc 1 1 x

instance : Group h.E := .ofLeftAxioms (fun x y z => E.ext (mul_assoc ..) (by simp only [mul_a, mul_g]; linear_combination h.assoc x.g y.g z.g))
  (fun x => by ext <;> simp [h.one']) fun x => E.ext (inv_mul_cancel x.g) (show -x.a - c x.g⁻¹ x.g + x.a + c x.g⁻¹ x.g = 0 by ring)

def π : h.E →* G := .mk' E.g fun _ _ => rfl

theorem right {u} (k : ∀ x, c x u = 0) (x y) : c x (y * u) = c x y := by simpa [k] using (h.assoc x y u).symm

theorem conj {z x y x' y'} (a : z * x = x' * z) (b : z * y = y' * z) :
    c x' y' + (c z x - c x' z) + (c z y - c y' z) = c z (x * y) - c (x' * y') z + c x y := by
  have := h.assoc x' z y
  rw [← a, b] at this
  linear_combination h.assoc z x y - this + h.assoc x' y' z

theorem pow {z x} (a : Commute z x) (k : ℕ) : c z (x ^ k) - c (x ^ k) z = k * (c z x - c x z) := by
  induction k with
  | zero => simp [h.one, h.one']
  | succ k ih => rw [pow_succ]; push_cast; linear_combination ih - h.conj (a.pow_right k).eq a.eq
end IsCoc

theorem glue {Y T : Type} (R : ℕ → Setoid Y) (anti : Antitone R) {P : Y → T → Prop} (h : ∀ a, ∃ m t, ∀ x, R m a x → P x t) :
    ∃ Θ : Y → T, ∀ a, P a (Θ a) ∧ ∃ m, ∀ x, R m a x → Θ x = Θ a := by
  refine ⟨fun a => (Nat.find_spec (h a)).choose, fun a => ⟨(Nat.find_spec (h a)).choose_spec a (Setoid.refl' _ a), Nat.find (h a), fun x r => ?_⟩⟩
  have e : ∀ m ≤ Nat.find (h a), ∀ y, R m x y ↔ R m a y := fun m l y => ⟨(R m).trans' (anti l r), (R m).trans' ((R m).symm' (anti l r))⟩
  have : Nat.find (h x) = Nat.find (h a) := (Nat.find_eq_iff _).2
    ⟨by simpa only [e _ le_rfl] using Nat.find_spec (h a), fun m l => by simpa only [e _ l.le] using Nat.find_min (h a) l⟩
  have k {Q Q' : T → Prop} (a : ∃ t, Q t) (b : ∃ t, Q' t) (e : Q = Q') : a.choose = b.choose := by subst e; rfl
  refine k _ _ ?_
  rw [this]; simp only [e _ le_rfl]

variable [TopologicalSpace A] [DiscreteTopology A]

section
variable {X Y : Type} [TopologicalSpace Y] {ι : X → Y} (d : DenseRange ι)
include d

omit [CommRing A] in
theorem exists_extend {f : X → A} (h : ∀ a, ∃ α, ∀ᶠ x in 𝓝 a, ∀ g, ι g = x → f g = α) : ∃ F : Y → A, Continuous F ∧ ∀ g, F (ι g) = f g := by
  choose F h using h
  refine ⟨F, ((IsLocallyConstant.iff_eventually_eq _).2 fun a => (h a).eventually_nhds.mono fun x k => ?_).continuous,
    fun g => ((h (ι g)).self_of_nhds g rfl).symm⟩
  obtain ⟨g, a, b⟩ := d.mem_nhds (k.and (h x))
  exact (b g rfl).symm.trans (a g rfl)

theorem zero_of_dense {f : Y → A} (k : Continuous f) {O : Set Y} (o : IsOpen O) (h : ∀ g, ι g ∈ O → f (ι g) = 0) {y} (m : y ∈ O) : f y = 0 := by
  obtain ⟨g, a, b⟩ := d.exists_mem_open (o.inter ((isOpen_discrete {f y}).preimage k)) ⟨y, m, rfl⟩
  exact (Eq.symm b).trans (h g a)
end

omit [CommRing A] in
theorem ev_eq {X Y : Type} [TopologicalSpace Y] {f : Y → A} (k : Continuous f) {u : X → Y} {l y} (t : Tendsto u l (𝓝 y)) : ∀ᶠ x in l, f (u x) = f y :=
  t.eventually (((IsLocallyConstant.iff_continuous f).2 k).eventually_eq y)

variable [TopologicalSpace H] [IsTopologicalGroup H]

structure IsCont (U : Subgroup H) (c : H → H → A) : Prop extends IsCoc c where
  isOpen : IsOpen (U : Set H)
  cont : Continuous ↿c
  zero : ∀ u ∈ U, ∀ x, c x u = 0

variable {U : Subgroup H}

theorem IsCoc.complete {c : G → G → A} (h : IsCoc c) {ι : G →* H} (d : DenseRange ι) (o : IsOpen (U : Set H)) (r : ∀ δ, ι δ ∈ U → ∀ x, c x δ = 0)
    (l : ∀ g, ∀ᶠ x in 𝓝 1, ∀ δ, ι δ = x → c δ g = 0) : ∃ C, IsCont U C ∧ ∀ x y, C (ι x) (ι y) = c x y := by
  have near {W : Set H} (w : W ∈ 𝓝 1) (a : H) : ∃ g, ∀ᶠ x in 𝓝 a, (ι g)⁻¹ * x ∈ W := by
    have t : Tendsto (·⁻¹ * a) (𝓝 a) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨g, m⟩ := d.mem_nhds (t.eventually (eventually_mem_nhds_iff.2 w))
    exact ⟨g, (continuous_const_mul _).tendsto a m⟩
  obtain ⟨C, k, e⟩ := exists_extend (d.prodMap d) (f := ↿c) fun ⟨a, b⟩ => by
    obtain ⟨g', hb⟩ := near (o.mem_nhds U.one_mem) b
    have t : Tendsto ((ι g')⁻¹ * · * ι g') (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨g, ha⟩ := near ((l g').and ((t.eventually_mem (o.mem_nhds U.one_mem)).and (o.eventually_mem U.one_mem))) a
    refine ⟨c g g', (ha.prod_nhds hb).mono ?_⟩
    rintro _ ⟨⟨a1, a2, a3⟩, b1⟩ ⟨x, y⟩ rfl
    obtain ⟨x, rfl⟩ := mul_left_surjective g x
    obtain ⟨y, rfl⟩ := mul_left_surjective g' y
    have e1 := h.right (r (g'⁻¹ * x * g') (by simpa using a2)) g g'
    have e2 := a1 x (by simp)
    refine (h.right (r y (by simpa using b1)) _ _).trans ?_
    simp only [mul_assoc, mul_inv_cancel_left] at e1
    linear_combination h.assoc g x g' + e1 + e2 - r x (by simpa using a3) g
  replace e : ∀ x y, C (ι x, ι y) = c x y := fun x y => e (x, y)
  have z : ∀ u ∈ U, ∀ x, C (x, u) = 0 := fun u m x =>
    zero_of_dense (d.prodMap d) k (o.preimage continuous_snd) (fun g m => (e _ _).trans (r _ m _)) m
  refine ⟨fun x y => C (x, y), ⟨⟨fun x y w => ?_, z 1 U.one_mem⟩, o, k, z⟩, e⟩
  exact d.induction_on₃ (p := fun x y w => C (x * y, w) + C (x, y) = C (x, y * w) + C (y, w)) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun x y w => by simp only [← map_mul, e, h.assoc]) x y w

def con (z : H) (L : Subgroup H) : Subgroup H where
  carrier := {x | ∃ l ∈ L, Tendsto (fun k : ℕ => MulAut.conj (z ^ k) x) atTop (𝓝 l)}
  one_mem' := ⟨1, L.one_mem, by simp only [map_one, tendsto_const_nhds]⟩
  mul_mem' := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ => ⟨_, mul_mem m m', by simpa only [map_mul] using t.mul t'⟩
  inv_mem' := fun ⟨_, m, t⟩ => ⟨_, inv_mem m, by simpa only [map_inv] using t.inv⟩

namespace IsCont
variable {c : H → H → A} (h : IsCont U c) {V : ℕ → Subgroup H} (bas : (𝓝 1).HasAntitoneBasis fun m => (V m : Set H))
include h bas

theorem exists_sec {J : Subgroup H} {j : H → A} (mul : ∀ x ∈ J, ∀ y ∈ J, j (x * y) = j x + j y + c x y) (near : ∀ᶠ x in 𝓝 1, x ∈ J → j x = 0) :
    ∃ ϑ : H → A, Continuous ϑ ∧ ∀ x, ∀ y ∈ J, ϑ (x * y) = ϑ x + j y + c x y := by
  have nh (m) (x : H) : ∀ᶠ y in 𝓝 x, y * x⁻¹ ∈ V m := (continuous_mul_const x⁻¹).tendsto' x 1 (by simp) (bas.mem m)
  obtain ⟨Θ, k⟩ := glue (fun m => DoubleCoset.setoid (V m : Set H) J)
    (P := fun x (ϑ : H → A) => (∀ᶠ y in 𝓝 x, ϑ y = ϑ x) ∧ ∀ y ∈ J, ϑ (x * y) = ϑ x + j y + c x y)
    (fun m m' l x y r => DoubleCoset.rel_iff.2 ((DoubleCoset.rel_iff.1 r).imp fun _ e => ⟨bas.antitone l e.1, e.2⟩)) fun a => by
    have t : Tendsto (a⁻¹ * · * a) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨m, sub⟩ := bas.mem_iff.1 (t.eventually (near.and (h.isOpen.eventually_mem U.one_mem)))
    obtain ⟨ϑ, e⟩ : ∃ ϑ : H → A, ∀ w ∈ V m, ∀ y ∈ J, ϑ (w * a * y) = j y + c (w * a) y := by
      have : FactorsThrough (fun p : V m × J => j p.2 + c (p.1 * a) p.2) fun p => p.1 * a * p.2 := by
        rintro ⟨⟨w, mw⟩, y, my⟩ ⟨⟨w', mw'⟩, y', my'⟩ e
        obtain ⟨d, rfl⟩ := mul_right_surjective y y'
        have md : d ∈ J := (mul_mem_cancel_right my).1 my'
        replace e : w * a = w' * a * d := mul_right_cancel (b := y) (e.trans (mul_assoc ..).symm)
        have s := sub (mul_mem (inv_mem mw') mw)
        rw [Set.mem_setOf, show a⁻¹ * (w'⁻¹ * w) * a = d by simp [mul_assoc, e]] at s
        dsimp only
        rw [mul d md y my, s.1 md, e]
        linear_combination h.assoc (w' * a) d y - h.zero d s.2 (w' * a)
      exact ⟨_, fun w mw y my => this.extend_apply 0 (⟨w, mw⟩, ⟨y, my⟩)⟩
    refine ⟨m, ϑ, fun x r => ?_⟩
    obtain ⟨w, mw, y, my, rfl⟩ := DoubleCoset.rel_iff.1 r
    refine ⟨?_, fun y' my' => ?_⟩
    · have t : Tendsto (fun x => (x * y⁻¹, y)) (𝓝 (w * a * y)) (𝓝 (w * a, y)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [nh m _, ev_eq h.cont t] with x mx (ex : c (x * y⁻¹) y = c (w * a) y)
      rw [e w mw y my, ← ex]
      simpa [mul_assoc] using e _ (mul_mem mx mw) y my
    · rw [mul_assoc _ y, e w mw _ (mul_mem my my'), e w mw y my, mul y my y' my']
      linear_combination -h.assoc (w * a) y y'
  refine ⟨fun x => Θ x x, ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous, fun x y my => ?_⟩ <;> obtain ⟨⟨a, b⟩, m, e⟩ := k x
  · filter_upwards [a, nh m x] with y a my
    rwa [e y (DoubleCoset.rel_iff.2 ⟨_, my, 1, J.one_mem, by simp⟩)]
  · simp only [e (x * y) (DoubleCoset.rel_iff.2 ⟨1, one_mem _, y, my, by simp⟩), b y my]

variable {z : H} (eqc : ∀ m, ∀ x ∈ V m, x ∈ con z ⊤ → ∀ k : ℕ, MulAut.conj (z ^ k) x ∈ V m)
include eqc

theorem exists_con {L : Subgroup H} (mz : z ∈ L) (cz : ∀ l ∈ L, Commute z l) (zero : ∀ x ∈ L, ∀ y ∈ L, c x y = 0) :
    ∃ ϑ : H → A, Continuous ϑ ∧ (∀ l ∈ L, ϑ l = ϑ 1) ∧ ∀ y ∈ con z L, ∃ j, ∀ x, ϑ (x * y) = ϑ x + j + c x y := by
  let e (x : H) := c (z * x * z⁻¹) z - c z x
  have ce : Continuous e := (h.cont.comp₂ (by fun_prop) continuous_const).sub (h.cont.comp₂ continuous_const continuous_id)
  have e0 : ∀ l ∈ L, e l = 0 := fun l m => by simp only [e, (cz l m).mul_inv_cancel, zero _ m _ mz, zero _ mz _ m, sub_zero]
  let j (x : H) := ∑ᶠ k : ℕ, e (MulAut.conj (z ^ k) x)
  have sum : ∀ x ∈ con z L, ∀ᶠ n in atTop, j x = ∑ k ∈ .range n, e (MulAut.conj (z ^ k) x) := fun x ⟨l, m, t⟩ =>
    (eventually_forall_ge_atTop.2 (ev_eq ce t)).mono fun n k => finsum_eq_sum_of_support_subset _ fun i ne =>
      Finset.mem_range.2 (not_le.1 fun le => ne ((k i le).trans (e0 l m)))
  obtain ⟨ϑ, k, eq⟩ := h.exists_sec bas (J := con z L) (j := j) (fun x mx y my => by
    have ⟨l, m, t⟩ := mx
    have ⟨l', m', t'⟩ := my
    obtain ⟨n, a, b, d, f⟩ := ((sum x mx).and ((sum y my).and ((sum _ (mul_mem mx my)).and (ev_eq h.cont (t.prodMk_nhds t'))))).exists
    rw [a, b, d, eq_comm, ← sub_eq_zero]
    refine .trans (b := c (MulAut.conj (z ^ n) x) (MulAut.conj (z ^ n) y)) ?_ (f.trans (zero l m l' m'))
    clear a b d f
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, pow_succ', map_mul, MulAut.mul_apply] at ih ⊢
      generalize MulAut.conj (z ^ n) x = a, MulAut.conj (z ^ n) y = b at ih ⊢
      have := h.conj (inv_mul_cancel_right (z * a) z).symm (inv_mul_cancel_right (z * b) z).symm
      rw [conj_mul] at this
      have : c (MulAut.conj z a) (MulAut.conj z b) = c a b + e a + e b - e (a * b) := by
        simp only [e, MulAut.conj_apply]; linear_combination this
      linear_combination ih - this) (by
    obtain ⟨m, sub⟩ := bas.mem_iff.1 (ev_eq ce tendsto_id)
    exact mem_of_superset (bas.mem m) fun x mx ⟨l, _, t⟩ =>
      finsum_eq_zero_of_forall_eq_zero fun k => Eq.trans (sub (eqc m x mx ⟨l, trivial, t⟩ k)) (e0 1 L.one_mem))
  refine ⟨ϑ, k, fun l m => ?_, fun y m => ⟨j y, fun x => eq x y m⟩⟩
  have fix (k : ℕ) : MulAut.conj (z ^ k) l = l := ((cz l m).pow_left k).mul_inv_cancel
  simpa only [one_mul, h.one', j, fix, e0 l m, finsum_zero, add_zero] using eq 1 l ⟨l, m, by simp only [fix, tendsto_const_nhds]⟩

theorem exists_theta {Z : Subgroup H} {q : ℕ} (hq : (q : A) = 0) (root : ∀ u ∈ U, ∀ t, Commute t u → ∃ r, r ^ q = u ∧ Commute t r)
    (mz : z ∈ Z) (cz : ∀ t ∈ Z, Commute z t) (zero : ∀ x ∈ Z, ∀ y ∈ Z, c x y = 0) : ∃ ϑ : H → A, Continuous ϑ ∧ (∀ t ∈ Z, ϑ t = ϑ 1) ∧
      ∀ y, ∀ t ∈ Z, ∀ u ∈ U, (∀ s ∈ Z, Commute s u) → Tendsto (fun k : ℕ => MulAut.conj (z ^ k) y) atTop (𝓝 (t * u)) → ∃ j, ∀ x, ϑ (x * y) = ϑ x + j + c x y := by
  let L := (Z.subtype.noncommCoprod (U ⊓ .centralizer Z).subtype fun t u => u.2.2 t t.2).range
  have le : Z ≤ L := fun t m => ⟨(⟨t, m⟩, 1), mul_one t⟩
  obtain ⟨ϑ, k, a, b⟩ := h.exists_con bas eqc (le mz) (by rintro _ ⟨⟨t, u⟩, rfl⟩; exact (cz t t.2).mul_right (u.2.2 z mz)) (by
    rintro _ ⟨⟨⟨t, m⟩, u, mu, cu⟩, rfl⟩ _ ⟨⟨⟨t', m'⟩, u'⟩, rfl⟩
    refine (h.right (h.zero _ u'.2.1) (t * u) t').trans ?_
    obtain ⟨r, e, cr⟩ := root u mu t' (cu t' m')
    have a := h.assoc t u t'
    have b := h.pow cr q
    rw [← cu t' m', h.right (h.zero u mu), zero t m t' m', h.zero u mu] at a
    rw [e, hq, h.zero u mu] at b
    linear_combination a - b)
  exact ⟨ϑ, k, fun t m => a t (le m), fun y t m u mu cu lim => b y ⟨_, ⟨(⟨t, m⟩, ⟨u, mu, cu⟩), rfl⟩, lim⟩⟩

end ArtinAllFields.EF.Sh.Meta.MetaplecticWeights.IsCont
