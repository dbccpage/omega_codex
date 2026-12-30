import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r L : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {M M' : GrMod 𝒜 (Spaces R)} {U W : Spaces R} {E : G} {x : B} {m e : ℝ}

theorem isoError_quot {f : U ⟶ U} {g : W ⟶ W} {p : U ⟶ W} [Epi p] (h : f ≫ p = p ≫ g) : isoError g ≤ isoError f := by
  have := rank_sylvester f p
  rw [h, rank_epi_comp, rank_of_epi p] at this; linarith [isoError_eq f, isoError_eq g]

theorem isoError_part {f : U ⟶ U} {g : W ⟶ W} {i : W ⟶ U} [Mono i] (h : g ≫ i = i ≫ f) : isoError g ≤ isoError f := by
  have := rank_sylvester i f
  rw [← h, rank_comp_mono, rank_of_mono i] at this; linarith [isoError_eq f, isoError_eq g]

variable (L 𝔸 M E x m e) in
structure IsSupple : Prop where
  flaws : ∀ i ∈ Icc 1 L, koszulHomologyLength₃ 𝔸 M (i • 𝔸.h) ≤ e ∧ koszulHomologyLength₃ 𝔸 M (i • 𝔸.h + E) ≤ e
  ker : ∀ i ∈ Icc 1 L, kerLen M (i • 𝔸.h) ((i + 1) • 𝔸.h) x ≤ e
  small : ∀ i ∈ Icc 1 L, len (M.obj (i • 𝔸.h)) ≤ m + e
  grow : ∀ i ∈ Icc 1 L, len (M.obj (i • 𝔸.h + E)) ≤ len (M.obj (i • 𝔸.h)) + e

theorem IsSupple.map (h : IsSupple L 𝔸 M E x m e) (f : M ⟶ M') (l : ∀ i ≤ L + r + 1, isoError (f.app (i • 𝔸.h)) ≤ e ∧ isoError (f.app (i • 𝔸.h + E)) ≤ e) :
    IsSupple L 𝔸 M' E x m ((3 + 2 ^ (r + 1) * (r + 2)) * e) := by
  have e0 := (isoError_nonneg _).trans (l 0 (by simp)).1
  have z : 0 ≤ 2 ^ (r + 1) * (r + 2) * e := by positivity
  have size a := abs_le.1 (abs_len_sub_le (f.app a))
  have key {a} (p : koszulHomologyLength₃ 𝔸 M a ≤ e) (q : ∀ k < r + 2, isoError (f.app (a + k • 𝔸.h)) ≤ e) : koszulHomologyLength₃ 𝔸 M' a ≤ (3 + 2 ^ (r + 1) * (r + 2)) * e := by
    have := abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔸) (c := a) f
    grw [sum_le_card_nsmul _ _ e fun k i => q k (mem_range.1 i), card_range, nsmul_eq_mul] at this
    push_cast at this; linarith only [neg_le_of_abs_le this, p, e0]
  constructor <;> intro i k <;> have le := (mem_Icc.1 k).2 <;> have near := l i (by omega)
  · exact ⟨key (h.1 i k).1 fun j _ => add_smul i j 𝔸.h ▸ (l _ (by omega)).1, key (h.1 i k).2 fun j _ => by rw [add_right_comm, ← add_smul]; exact (l _ (by omega)).2⟩
  · linarith only [h.2 i k, neg_le_of_abs_le (kerLen_near f (i • 𝔸.h) ((i + 1) • 𝔸.h) x), near.1, (l (i + 1) (by omega)).1, z]
  · linarith only [h.3 i k, (size (i • 𝔸.h)).1, (size (i • 𝔸.h)).2, near.1, z, e0]
  linarith only [h.4 i k, (size (i • 𝔸.h)).1, (size (i • 𝔸.h)).2, (size (i • 𝔸.h + E)).1, (size (i • 𝔸.h + E)).2, near.1, near.2, z]

open Corner in
theorem Corner.exists_carries [Module ℝ G] [NeZero r] {A : Language.Rich 𝔸} {X : Spaces R} {ω : Lift.Sym A → (X ⟶ X)} (E : Corner M) {h : G} (p : X ⟶ M.obj ((r + 1) • h))
    (q : X ⟶ M.obj ((numbers r).b • h)) {i j} (u : i ≫ p = 𝟙 _) (v : j ≫ q = 𝟙 _) (row : ω .row = q ≫ E.e _ ≫ j)
    (sec : ∀ x, ω (.sec x) = p ≫ (E.e _ ≫ M.act _ _ (DirectSum.decompose 𝒜 x ((numbers r).b • h - (r + 1) • h))) ≫ j) : ∃ c : Carries E.mod h 0 ∅ ω,
      ∀ {x t t'}, t ≫ E.incl.app _ = E.incl.app _ ≫ t' → E.e _ ≫ t' = t' ≫ E.e _ → x ≫ p = p ≫ t' → x ≫ c.fst = c.fst ≫ t := by
  have := epi_of_epi_fac u; have := epi_of_epi_fac v
  refine ⟨⟨p ≫ E.proj _, q ≫ E.proj _, ?_, fun x => ?_, nofun, by simp [rank_of_epi], by simp [rank_of_epi], ?_⟩, fun {x t t'} a b c => ?_⟩
  · simp only [row, Category.assoc, reassoc_of% v]
    rw [← E.proj_incl, Category.assoc, E.incl_proj, Category.comp_id]
  · rw [← cancel_mono (E.incl.app _), sec]
    simp only [Category.assoc, reassoc_of% v, proj_incl, E.incl.comm, proj_incl_assoc]
    rw [E.keeps (Subtype.prop _), act_part]
  · grw [row, ← proj_incl_assoc, ← Category.assoc, rank_comp_le_left (q ≫ _), add_zero]
  have : t' ≫ E.proj _ = E.proj _ ≫ t := (cancel_mono (E.incl.app _)).1 (by simp [a, b])
  simp only [Category.assoc, reassoc_of% c, this]

end

section
variable {G V K Φ 𝔽 N : Type} [AddCommGroup G] [Fintype V] [OpField K] [OpField Φ] [OpField 𝔽] [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ} {S : G → AddSubgroup 𝔽} {deg : V → G}
  {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {F : Λ.Frame fun v w => S (deg w - deg v)} (T : Late S deg F) {φ : Φ →+* Module.End 𝒱.R N} {a b : G}

open IsWord in
theorem IsWord.ends_ratio {W} (h : IsWord F φ W) {s u} (k : s ∈ S (b - a)) (m : u ∈ S (b - a)) {x y : scalars φ W}
    (e : ∀ v w t t', y.1 * F.act v w (t * s * t') = x.1 * F.act v w (t * u * t')) :
    h.ends T a x ≫ onPairs _ (h.pair T b) (translate 𝒱 N 𝔽 u) = h.ends T a y ≫ onPairs _ _ (translate 𝒱 N 𝔽 s) := by
  have same : T.span φ W.hi a ≤ LinearMap.eqLocus (translate 𝒱 N 𝔽 s ∘ₗ after 𝔽 (φ y.1)) (translate 𝒱 N 𝔽 u ∘ₗ after 𝔽 (φ x.1)) := Late.span_le.2 fun v t' _ z _ =>
    AddMonoidHom.ext fun t => congr($((φ.map_mul ..).symm.trans ((congrArg φ (e v T.top t t')).trans (φ.map_mul ..))) z)
  have both := (h.sends_after T y a).comp (h.sends T k)
  exact ((h.sends_after T x a).comp_eq (h.sends T m)).trans (.trans (ObjectProperty.hom_ext _ ((((h.sends_after T x a).comp (h.sends T m)).hom_eq both.hom fun v =>
    congrArg (h.pair T b).cls (Subtype.ext (same v.2).symm)).trans (both.hom_eq _ fun _ => rfl).symm)) ((h.sends_after T y a).comp_eq (h.sends T k)).symm)

end

variable {P P' ι V K Φ N : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h : Deg H'} {T : ℕ+} {δ m η e : ℝ}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱}

variable (f F) in
def IsRatio (q : Frac (X'.self.all.rich H')) (a c : Φ) : Prop := ∀ v w t t', c * F.act v w (t * f.low H' (q.1.s q.2).x * t') = a * F.act v w (t * f.low H' q.1.u.x * t')

structure Ray.Scales (ρ : Ray n deg (k.mid h) F) (w : IsWord F φ W) (E : IsWord.scalars φ W →* End ((ρ.mod w).free k T)) (p : spaceOf W ⟶ ((ρ.mod w).free k T).obj ((d' + 1) • h)) : Prop where
  zero {x} : W.hi ≤ W.lo.comap (φ x.1) → E x = 0
  comm (x) : onPairs W W (φ x.1) ≫ p = p ≫ GrMod.Hom.app (E x) _
  ratio {q x y} : IsRatio f F (H' := H') q x.1.1 y.1.1 → ∀ a b,
    GrMod.Hom.app (E x) a ≫ ((ρ.mod w).free k T).act a b q.1.u.x = GrMod.Hom.app (E y) a ≫ ((ρ.mod w).free k T).act a b (q.1.s q.2).x
  near (x) {j a} : Ray.IsAt n (k.mid h) j (k.mid a) → isoError (GrMod.Hom.app (E x) a) ≤ isoError (onPairs W W (φ x.1))

set_option maxHeartbeats 1200000 in
open Corner in
theorem Ray.exists_scales (ρ : Ray n deg (k.mid h) F) (w : IsWord F φ W) (ξ) (far : d' + 1 ≤ n ∧ (numbers d').b ≤ n) :
    ∃ (E : _) (c : Carries ((ρ.mod w).free k T) h 0 ∅ fun s => onPairs W W (φ (ρ.arrow T ξ s))), ρ.Scales w E c.fst := by
  have cell (a : Deg H') := cellOf_mem f T (f.lines.slope a) (k.mid a)
  obtain ⟨E, eq⟩ := ((ρ.mod w).corner k T).ends (w.ends ρ.toLate <| k.mid ·) (fun x a b _ m => by rw [SecMod.lowered_act _ _ m]; exact w.ends_comm _ (low_mem k m) x)
    fun x a => w.ends_comm _ (cell a) x
  obtain ⟨⟨i, u, -⟩, j, v, back⟩ := And.intro (ρ.exists_section w (isAt far.1)) (ρ.exists_section w (isAt far.2))
  have ratio {q} {x y : IsWord.scalars φ W} (r : IsRatio f F (H' := H') q x.1.1 y.1.1) (a b) :
      GrMod.Hom.app (E x) a ≫ ((ρ.mod w).free k T).act a b q.1.u.x = GrMod.Hom.app (E y) a ≫ ((ρ.mod w).free k T).act a b (q.1.s q.2).x := by
    obtain e | n := eq_or_ne (q.1.u.g + a) b
    swap; rw [GrMod.act_of_ne _ q.1.u.mem n, GrMod.act_of_ne _ (q.1.s q.2).mem (q.1.deg _ ▸ n), comp_zero, comp_zero]
    replace e := eq_sub_of_add_eq e
    have u : q.1.u.x ∈ X'.self.all.deg H' (b - a) := e ▸ Form.mem _
    have s : (q.1.s q.2).x ∈ X'.self.all.deg H' (b - a) := e ▸ q.1.deg q.2 ▸ Form.mem _
    rw [← cancel_mono (((ρ.mod w).corner k T).incl.app _), Category.assoc, Category.assoc, ((ρ.mod w).corner k T).incl.comm, ((ρ.mod w).corner k T).incl.comm,
      reassoc_of% eq, reassoc_of% eq, SecMod.lowered_act _ _ u, SecMod.lowered_act _ _ s]
    exact _ ≫= w.ends_ratio _ (low_mem k s) (low_mem k u) r
  obtain ⟨c, first⟩ := ((ρ.mod w).corner k T).exists_carries (A := X'.self.all.rich H') (h := h) (ω := fun s => onPairs W W (φ (ρ.arrow T ξ s))) _ _ u v (back (isAt far.2) (cell _)) fun x => by
    have m := (DirectSum.decompose (X'.self.all.deg H') x ((numbers d').b • h - (d' + 1) • h)).2
    rw [SecMod.lowered_act _ _ m]
    exact (back (isAt far.1) (ρ.mul (cell _) (low_mem k m))).trans (_ ≫= (ρ.mod w).mul (cell _) (low_mem k m) =≫ j)
  refine ⟨E, c, fun z => GrMod.hom_ext fun a => zero_of_comp_mono _ ((eq _ a).trans ((_ ≫= w.ends_zero _ z _).trans comp_zero)),
    fun x => first (eq x _) (w.ends_comm _ (cell _) x) (w.toRow_ends _ (ρ.deg_eq (isAt far.1)) x), ratio, fun x j a at' => ?_⟩
  have := epi_of_epi_fac (ρ.exists_section w at').choose_spec.1
  exact (isoError_part (eq x a)).trans (isoError_quot (p := ρ.toRow w j (k.mid a)) (w.toRow_ends _ (ρ.deg_eq at') x))

variable (ι d d' n) in
def HasFree (L : ℕ) (C : ℝ) : Prop := ∀ {P P' V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (𝔸) [Same (X'.self.all.axes H') 𝔸] {T δ} (ρ : Ray n deg (k.mid 𝔸.h) F), IsLong n k 𝔸.h T δ →
  ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} {m η θ} (w : IsWord F φ W), 0 ≤ m → (∀ x ∈ ρ.list, IsGeneric φ W m η x) →
    θ ∈ Set.Icc 0 δ → Dom (X'.self.all.rich H') 𝔸.h (θ • k.ends) → IsSupple L 𝔸 ((ρ.mod w).free k T) (θ • k.ends) (X'.self.all.of 𝔸.h 1) m (C * (δ / (T : ℕ) * m + η))

set_option maxHeartbeats 1200000 in
variable (ι d d') in
theorem eventually_free (L : ℕ) : ∃ C ≥ 1, ∀ᶠ n in atTop, HasFree ι d d' n L C := by
  obtain ⟨c, c0, cost⟩ : ∃ c ≥ (0 : ℝ), c = freeCostModuleDefectConstant d d' (Fintype.card ι) * ((d + 2) * 2 ^ (d + 1) * 3 + 1) := ⟨_, by positivity, rfl⟩
  have ι0 := (Fintype.card ι).cast_nonneg (α := ℝ)
  refine ⟨c + 2 + 2 * Fintype.card ι, by linarith, (eventually_gt_atTop (L + 1 + reach d d' (Fintype.card ι) + d + 1)).mono fun n big => ?_⟩
  intro P P' V K Φ _ _ _ _ _ _ _ X X' f H H' k Λ deg F 𝔸 _ T δ ρ long 𝒱 N _ _ φ W m η θ w m0 all ⟨θ0, thin⟩ dom
  have am := k.ample (Y := X.self) long.ample
  have flaws j := ρ.flaw_le_of_forall_isGeneric (j := j) w am m0 all
  have generic {j} (l : |j| < (n : ℤ)) {x} i := all x (Set.mem_biUnion (x := j) ⟨(abs_lt.1 l).1.le, (abs_lt.1 l).2⟩ i)
  have size ⦃j a⦄ (x : |j| < (n : ℤ) ∧ j • k.mid 𝔸.h = a) : |len ((ρ.mod w).obj a) - ‖F.act (ρ.row j) (ρ.row j) 1‖ * m| ≤ η := by
    rw [ρ.len_eq w ⟨x.1.le, x.2⟩]; exact generic x.1 (x := F.act (ρ.row j) (ρ.row j) 1) (.inl rfl)
  have row {j : ℕ} (l : j < n) : |(j : ℤ)| < n ∧ (j : ℤ) • k.mid 𝔸.h = k.mid (j • 𝔸.h) := ⟨by simpa, (Ray.isAt l.le).2⟩
  have η0 := (abs_nonneg _).trans (size (row (j := 0) (by omega)))
  have δ0 := long.mem.1
  obtain ⟨e, eq⟩ : ∃ e, δ / (T : ℕ) * m + η = e := ⟨_, rfl⟩
  have less : η ≤ e := eq ▸ le_add_of_nonneg_left (by positivity)
  have fair {θ : ℝ} (θ0 : 0 ≤ θ) (short : ∀ x, 2 * θ ≤ f.lines.breadth x 𝔸.h) {a} (i : ℕ) (e' : i • 𝔸.h + θ • k.ends = a) (p : 0 < i ∧ i ≤ L + 1) :
      koszulHomologyLength₃ 𝔸 ((ρ.mod w).free k T) a ≤ c * e := by
    obtain ⟨t, le, br⟩ := long.product
    subst e'
    refine ((ρ.mod w).defect_free_exact_le k T (m := m + η) 𝔸 long.ample (ρ.axes am) rfl le δ0 br (fun x => ?_) fun x l y e => ?_).trans (?_ : _ * (_ + (d + 2) * (2 ^ (d + 1) * (3 * η))) ≤ _)
    · have : (1 : ℝ) ≤ i ∧ (i + 1 + reach d d' (Fintype.card ι) : ℝ) ≤ n := mod_cast ⟨p.1, by omega⟩
      rw [map_add, map_nsmul, map_smul, k.breadth_ends, nsmul_eq_mul, smul_eq_mul]
      constructor <;> nlinarith only [this, t.cast_nonneg (α := ℝ), (br x).1, long.period x, θ0, short x]
    · replace e : (i + x) • k.mid 𝔸.h = y := by rw [e, map_add, LinearMap.map_smul, k.mid_ends, smul_zero, add_zero, map_nsmul, add_smul, natCast_zsmul]; rfl
      have lt : |i + x| + d + 1 < n := by have := abs_add_le i.cast x; rw [Nat.abs_cast] at this; omega
      exact ⟨e ▸ flaws _ lt, by linear_combination le_of_abs_le (size ⟨by omega, e⟩) + m * GaussianFoundations.Laurent.rank_le_one (F.act (ρ.row (i + x)) (ρ.row (i + x)) 1)⟩
    have : δ / (T : ℕ) ≤ 1 := div_le_one_of_le₀ long.mem.2 (by simp)
    rw [cost, mul_assoc _ _ e]; gcongr _ * ?_
    linear_combination eq + η * this + (d + 2) * 2 ^ (d + 1) * 3 * less
  have main {a} (i : ℕ) (e : i • 𝔸.h = a) := fair le_rfl (fun x => (mul_zero _).trans_le (f.lines.width x long.ample.nef)) (a := a) i (by rw [zero_smul, add_zero, e])
  have e0 := η0.trans less; have p := mul_nonneg c0 e0; have q := mul_nonneg ι0 e0
  have top {j} (l : j < n) : len ((ρ.mod w).obj (k.mid (j • 𝔸.h))) ≤ m + η := by
    linear_combination le_of_abs_le (size (row l)) + m * GaussianFoundations.Laurent.rank_le_one (F.act (ρ.row j) (ρ.row j) 1)
  rw [eq]; constructor <;> intro j i <;> rw [mem_Icc] at i <;> (have lt : j < n := by omega)
  · exact ⟨(main j rfl (by omega)).trans (by linarith only [e0, q]), (fair θ0 (two_le_breadth dom) j rfl (by omega)).trans (by linarith only [e0, q])⟩
  · have mem : X'.self.all.of 𝔸.h 1 ∈ X'.self.all.deg H' ((j + 1) • 𝔸.h - j • 𝔸.h) := by rw [succ_nsmul, add_sub_cancel_left]; exact of_mem ..
    have one : f.low H' (X'.self.all.of 𝔸.h 1) = 1 := (congrArg (f.lower.comp X'.self.fn) (value_of (X'.self.all.one long.nonneg))).trans (RingHom.map_one _)
    have := (((ρ.mod w).corner k T).kerLen_le (a := j • 𝔸.h) (b := (j + 1) • 𝔸.h) (X'.self.all.of 𝔸.h 1)).trans (c := 2 * η) <| by
      rw [kerLen, SecMod.lowered_act _ _ mem, one]; have l := (row (j := j) (by omega)).1
      exact ρ.ker_le (i := j) (j := (j + 1 : ℕ)) w m0 (generic l (.inl rfl)) (generic l (.inr (.inl rfl))) (Ray.isAt (by omega)) (Ray.isAt (by omega)) (one ▸ low_mem k mem)
    linarith only [this, less, p, q]
  · grw [SecMod.len_free _ (long.within lt.le), (long.within lt.le).share.2, one_mul, top lt]; exacts [by linarith only [less, p, q, e0], len_nonneg _]
  have small : θ / (T : ℕ) * m ≤ e := by grw [thin, ← eq, ← η0, add_zero]
  linear_combination long.len_le (ρ.mod w) θ0 dom lt m0 η0 (top lt) + 2 * (Fintype.card ι : ℝ) * small + less + p + e0

end FormsAsCovers.Summit.Far.Line
