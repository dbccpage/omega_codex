import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LongCellWord
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GlobalTestAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.FractionsOnBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CrossDensity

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
open Grand.GradedComplexes (Kills)
open Grand.Limit (IsConvex)
open Lift (huge huge_pos lean partAlongDirection)
open Lift.Wider (Walled gap Bonds)
open Far.Scales (Lies)
open FormsAsCovers.Bound.Flat (Values)

variable {P P' ι V K Φ E J : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype J] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ]
  [Grand.Variety.Consts K Φ] {Λ₀ Λ : Degrees K Φ} {deg : V → Deg H} [AddCommGroup E] [Module ℚ E] [Countable E] {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}
  (σ : Scalars f E F.act) {h : Deg H'} {T : ℕ+} {δ C m η : ℝ}

local notation "𝐀" => X'.self.all.rich H'

theorem Scalars.ratio_pencil {q : Frac 𝐀} {u ψ} (p : q.IsPencil u (σ.x ψ)) (regular : σ.IsRegular Λ ψ) {r : Frac 𝐀} (e : r.1 = q.1) (v w t t') :
    F.act v w (t * f.low H' (r.1.s r.2).x * t') = σ.value Λ r * F.act v w (t * f.low H' r.1.u.x * t') := by
  obtain ⟨_, i⟩ := r; obtain rfl : _ = q.1 := e
  obtain rfl | is := p.other i
  · exact (σ.ratio_of_is p.is ..).trans (congrArg (·.1 * _) ((σ.represents_fraction_of_n_eq_two p.two p.is).value regular).symm)
  rw [← σ.one] at is
  rw [(σ.represents_fraction_of_n_eq_two (q := ⟨_, i⟩) p.two is).value ⟨0, by simpa using Λ.const 0 1⟩]; exact σ.ratio_of_is is ..

theorem eventually_sec {x} : (∃ c, x ∈ Λ.sec c) → ∀ᶠ c in atTop, x ∈ Λ.sec c
  | ⟨a, m⟩ => (eventually_ge_atTop a).mono fun c l => by simpa [l] using Λ.mul m (Λ.const (c - a) 1)

theorem Ray.bounded_products (ρ : Ray n deg (k.mid h) F) (far : d' + 1 ≤ n ∧ (numbers d').b ≤ n) (ξ) {𝓛 : Set _} (fin : 𝓛.Finite)
    (each : ∀ p ∈ 𝓛, ∃ c, FreeRing.lift (ρ.arrow T ξ) p ∈ Λ.sec c) (j) : Boxes.Bounded F.ring (FreeRing.lift (ρ.arrow T ξ) '' products 𝓛 j) Λ := by
  obtain ⟨c, all⟩ := (fin.eventually_all.2 fun p m => eventually_sec (each p m)).exists
  have ring a : ρ.arrow T 1 a ∈ F.ring := by
    obtain ⟨_, _, _, m, e⟩ | ⟨_, e⟩ := ρ.arrow_cases (T := T) (ξ := 1) far a <;> rw [e]; exacts [F.mem m, one_mem F.ring]
  have one c : 1 ∈ Λ.sec c := by simpa using Λ.const c 1
  have prod (l : List _) (m : ∀ a ∈ l, a ∈ 𝓛) : FreeRing.lift (ρ.arrow T ξ) l.prod ∈ Λ.sec (l.length * c) := by
    induction l with
    | nil => simpa using one _
    | cons a l old => rw [List.prod_cons, RingHom.map_mul, List.length_cons, add_one_mul, add_comm]; exact Λ.mul (all _ (m _ (.head _))) (old (m · <| .tail _ ·))
  filter_upwards [eventually_ge_atTop (j * c)] with b le
  rintro _ ⟨_, rfl | ⟨I, _, x, l, each, rfl⟩, rfl⟩
  · exact AddSubgroup.subset_closure ⟨_, ring .row, 1, one b, (mul_one _).trans (FreeRing.lift_of (ρ.arrow T ξ) .row).symm⟩
  rw [map_sum]
  exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, ring (.sec (x i)), FreeRing.lift (ρ.arrow T ξ) (l i).prod,
    by simpa [(each i).1, le] using Λ.mul (prod _ (each i).2) (one (b - j * c)), by rw [RingHom.map_mul, FreeRing.lift_of]; rfl⟩

theorem Ray.eqOn_products (ρ : Ray n deg (k.mid h) F) {ξ ζ} {𝓛 : Set _} (each : 𝓛.EqOn (FreeRing.lift (ρ.arrow T ξ)) (FreeRing.lift (ρ.arrow T ζ))) (j) :
    (products 𝓛 j).EqOn (FreeRing.lift (ρ.arrow T ξ)) (FreeRing.lift (ρ.arrow T ζ)) := by
  rintro _ (rfl | ⟨I, _, x, l, all, rfl⟩) <;> simp only [map_sum, RingHom.map_mul, FreeRing.lift_of, map_list_prod]
  exacts [rfl, sum_congr rfl fun i _ => congrArg (_ * List.prod ·) (List.map_congr_left fun a m => each ((all i).2 a m))]

variable (n h m) in
structure Cells (core : P' → ℝ) (u : ℕ → J → σ.Ω) (v : ℕ → E) (t : σ.Ω) where
  {Λ : Degrees K Φ}
  tame : Λ.IsTame F.ring
  𝓦 : ℕ → Filter (Words.Lat Λ)
  {I : Type}
  {φ : I → σ.Ω}
  {s : Finset I}
  {h₀ : Deg H'}
  cls : Lift.PointClass X'.self.all core h₀ (σ.ord <| φ ·) (σ.roots φ) s (n : ℝ)⁻¹
  le : h - cls.D.h ∈ (𝐀).nef
  fibre : ∀ r ≥ (0 : ℚ), σ.IsRegular Λ (r • t : σ.Ω)
  regular : ∀ r ≥ (0 : ℚ), (∀ i, σ.IsRegular Λ (r • φ i : σ.Ω)) ∧ ∀ l, σ.IsRegular Λ (r • v l) ∧ ∀ j, σ.IsRegular Λ (r • (v l + u l j))
  deep : Words.Lat.IsDeep (atTop.bind 𝓦) id {F.ring}
  short : ∀ᶠ W in atTop.bind 𝓦, W.base.space.len ≤ m ∧ ∀ i ∈ s, ∃ j : ℕ, W.hi ≤ W.lo.comap (W.φ (σ.χ ((cls.k : ℚ)⁻¹ • φ i : σ.Ω) ^ j))
  kills (k : ℕ) : ∀ᶠ κ : ℕ in atTop, ∀ l j, ∀ᶠ W in 𝓦 k, (W.pair tame).hi ≤ (W.pair tame).lo.comap (W.φ (σ.χ (v l + u l j) ^ κ))
  cone (k l : ℕ) : ∀ r ≥ (0 : ℚ), ∀ ε > 0, ∀ᶠ W in 𝓦 k, isoError (onPairs (W.pair tame) (W.pair tame) (W.φ (σ.χ (r • v l)))) ≤ ε

variable {σ} {b : Far.Scales.Band P'} {lineTestList : List (Far.Scales.LinePolynomialData d' b)} {x : Bool → Far.Scales.Point b} {u : ℕ → J → σ.Ω} {v : ℕ → E} {t : σ.Ω}

set_option maxHeartbeats 3200000 in
variable (J h) in
def LandsImpliesReady (A m η : ℝ) (D D' : Lift.Support 𝐀) {𝒱 : Values} (Z Z' : Ops (Lift.Sym 𝐀) (Spaces 𝒱.R)) : Prop := ∀ ⦃γ : Fence J X'.self H'⦄ ⦃z num den l⦄ ⦃N : ℕ⦄, 0 < N → m ≤ N * η →
  γ.Lands h z num den l m η D Z → γ.Ready N h z num den l (A * m) (A * η) D' Z'

set_option maxHeartbeats 3200000 in
theorem HasLands.eventually_landsImpliesReady [Grand.Variety.Serves K Φ] (lands : HasLands ι d d' n C) (C1 : 1 ≤ C) (far : d' + 1 ≤ n ∧ (numbers d').b ≤ n) (ρ : Ray n deg (k.mid h) F)
    (long : IsLong n k h T δ) (δ0 : 0 < δ) (η0 : 0 < η) (m0 : 0 ≤ m) (ends : k.ends.1 ≤ h) (top : ∃ a : ℕ, ∀ p, Far.Scales.top lineTestList p ≤ a * k.ends.1 p)
    (fibre : ∃ a : ℕ, IsConvex ((a : ℝ) • (-σ.ord t ⊔ 0) - b.z)) {B w j₀} (broad : Far.Scales.IsBroad lineTestList X'.self.all B h) (agrees : Far.Scales.Agrees lineTestList x (σ.ord <| u · ·) j₀ B w H')
    (under : σ.ord t ∈ Deg H' ∧ σ.ord t ⊔ 0 ∈ Deg H') {core : Bool → P' → ℝ}
    (inside : ∀ e (V : Values) (Q : (X'.self.all.axes H').Mod V.R), Lies (core e) Q → Lies b.V Q → Lies (x e).core Q) (c : ∀ e, Cells n σ h m (core e) u v t) :
    ∀ᶠ i in atTop, ∃ 𝓐, letI a e := ρ.arrow T (σ.value (c e).Λ); (∃ z den l, ∃ num : J → _, 𝓐 = products (Fence.letters z num den) l) ∧
      Boxes.Bounded F.ring (FreeRing.lift (a false) '' 𝓐) (c false).Λ ∧ 𝓐.EqOn (FreeRing.lift (a false)) (FreeRing.lift (a true)) ∧
      ∃ 𝒲 ∈ (c false).𝓦 i, ∀ᶠ W' in (c true).𝓦 i, ∀ W ∈ 𝒲, ∀ (p : Bool → Lift.Worlds.Part 𝐀) ⦃α μ⦄,
        (∀ e, ((p e).D.h = h ∧ ∀ (V : Values) Q, (p e).D.Has (R := V.R) Q → Lies (core e) Q) ∧
          ∀ (V : Values) Q, Lies (x e).core Q → (p e).t V Q = α * (x e).value lineTestList Q - μ * lean h Q) →
        huge d' * (|α| * (Far.Scales.localNorm lineTestList / B ^ lineTestList.length) + |μ| * huge d') ≤ 1 → |α| * w ≤ min (huge d')⁻¹ (δ / (T : ℕ)) → letI e := C * (δ / (T : ℕ) * m + η)
        ∀ ⦃A Z Z'⦄, 0 ≤ A → LandsImpliesReady J h A (C * (m + η)) e ((c false).cls.D.raise h (c false).le) (p false).D (W.ops (c false).tame (a false)).spaces Z →
          LandsImpliesReady J h A (C * (m + η)) e ((c true).cls.D.raise h (c true).le) (p true).D (W'.ops (c true).tame (a true)).spaces Z' →
            Bonds 𝓐 (p false).family (p true).family (A * e) (A * e) Z Z' := by
  have ample := long.ample; have hp := huge_pos (r := d'); have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have E0 p : 0 ≤ k.ends.1 p := by rw [Lines.Fits.ends, Submodule.coe_sum, Finset.sum_apply]; exact sum_nonneg fun _ _ => le_max_right ..
  obtain ⟨θ, θ0, narrow⟩ : ∃ θ > 0, θ ∈ Set.Icc 0 δ ∧ Dom 𝐀 h (θ • k.ends) ∧ (θ • k.ends + θ • k.ends).1 ≤ h := by
    obtain ⟨a, two, big, dom⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop δ⁻¹).and (ample.eventually k.ends))).exists
    have a0 := two_pos.trans_le two; have p := inv_pos.2 a0
    exact ⟨_, p, ⟨p.le, inv_le_of_inv_le₀ δ0 big⟩, (dom.smul p.le).congr (inv_smul_smul₀ a0.ne' _) rfl, fun q => le_trans (b := k.ends.1 q)
      (show a⁻¹ * k.ends.1 q + a⁻¹ * k.ends.1 q ≤ _ by have := E0 q; grw [← two]; linarith) (ends q)⟩
  obtain ⟨N, N0, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < C * (δ / (T : ℕ) * m + η) by positivity)).eventually_ge_atTop
    (d' * (C * (m + η))))).exists
  filter_upwards [eventually_all.2 fun e => eventually_bind.1 ((c e).short.and ((show ρ.list.Finite from finite_frameList ..).eventually_all.2 fun _ i =>
    eventually_generic (c e).tame (c e).deep rfl (ρ.list_subset (k.ample (Y := X.self) ample) i) η0))] with i generic
  obtain ⟨⟨κ, kills⟩, ⟨a, top⟩, a', fibre⟩ := And.intro (eventually_all.2 fun e => (c e).kills i).exists (And.intro top fibre)
  let S : Deg H' := ⟨_, agrees.1⟩
  obtain ⟨s, s0, flat, steep⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and ((ample.eventually ((⌈huge d'⌉₊ * κ : ℝ) • S)).and
    ((tendsto_id.atTop_mul_const θ0).eventually_ge_atTop ((2 * n + N * gap d' * ⌈huge d'⌉₊ : ℕ) * κ * a))))).exists
  obtain ⟨l, G, ⟨τ, agree⟩, mem, wall, lies⟩ := agrees.2 s (mod_cast s0)
  replace mem : ∀ j : Option J, σ.ord (j.elim t (u l)).1 ∈ Deg H' ∧ σ.ord (j.elim t (u l)).1 ⊔ 0 ∈ Deg H' := Option.forall.2 ⟨under, mem⟩
  let U j : Deg H' := ⟨_, (mem j).2⟩ - ⟨_, (mem j).1⟩
  obtain ⟨r, r0, small⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_id.atTop_mul_const (lt_min (inv_pos.2 n0) (inv_pos.2 hp))).eventually (eventually_all.2 (ample.eventually <| U ·))))).exists
  have inv := inv_pos.2 r0
  have part {a : ℝ} (p : 0 ≤ a) (v : P' → ℝ) : a • v ⊔ 0 = a • (v ⊔ 0) := funext fun _ => by simp [mul_max_of_nonneg _ _ p]
  choose q pencil using fun j => (σ.isMonomial_roots (Option.elim · t (u l)) j r).exists_pencil (H := H') (Divisors.unit_mem (neg_mem (Submodule.smul_mem _ _ (σ.unit _))))
    (Submodule.smul_mem _ _ (mem j).1) (part inv.le _ ▸ Submodule.smul_mem _ _ (mem j).2)
  replace small j : Dom 𝐀 (min (n : ℝ)⁻¹ (huge d')⁻¹ • h) (q j).1.u.g := ((small j).smul inv.le).congr (by rw [id, mul_smul, inv_smul_smul₀ r0.ne']) <| Subtype.ext <| by
    rw [(pencil j).poles, ← smul_neg, part inv.le]; exact congrArg (_ • ·) (show σ.ord (j.elim t (u l)).1 ⊔ 0 - σ.ord (j.elim t (u l)).1 = _ by simp [sup_sub, sup_comm])
  let γ : Fence J X'.self H' := ⟨_, (q <| some ·), (⟨_, pencil <| some ·⟩), fun _ => Submodule.smul_mem _ _ (σ.unit _), κ * r, j₀, (r : ℝ)⁻¹ • (s : ℝ)⁻¹ • S, (r : ℝ)⁻¹ • ⟨_, wall⟩,
    ⟨((Far.Scales.convex_top (k := lineTestList)).const_mul (inv_pos.2 s0).le).const_mul inv.le, fun p => mul_nonneg inv.le (mul_nonneg (inv_pos.2 s0).le (Far.Scales.le_top lineTestList p).1)⟩,
    (part inv.le _).symm.trans (congrArg (· ⊔ 0) (smul_sub ..))⟩
  have thin (j : ℕ) (le : j ≤ 2 * n + N * gap d' * ⌈huge d'⌉₊) p : j * γ.ν * γ.t.1 p ≤ θ * k.ends.1 p := by
    have := E0 p
    calc _ = (s : ℝ)⁻¹ * (j * κ * Far.Scales.top lineTestList p) := show j * (κ * r : ℕ) * ((r : ℝ)⁻¹ * ((s : ℝ)⁻¹ * Far.Scales.top lineTestList p)) = _ by push_cast; field_simp
      _ ≤ _ := by grw [top, le, ← mul_assoc _ (a : ℝ), steep, id, mul_assoc, inv_mul_cancel_left₀ s0.ne']
  have whole : (r • (q none).1.u.g).1 = -σ.ord t ⊔ 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Submodule.coe_smul, (pencil none).poles, ← smul_neg, part inv.le, smul_inv_smul₀ r0.ne']; rfl
  have tiny e j : Dom 𝐀 ((n : ℝ)⁻¹ • h) ((c e).cls.frac j).1.u.g :=
    (((c e).cls.small j).add (.zero ((𝐀).nef.smul_mem (inv_pos.2 n0).le (c e).le))).congr (by rw [(c e).cls.eq]; module) (add_zero _)
  choose name names using σ.exists_hasCharacterValue H'
  have root {j : ℕ} e := (c e).regular (j : ℚ)⁻¹ (by positivity)
  have below e := (names ((r : ℚ)⁻¹ • v l)).value ((root e).2 l).1; have above e j := (names ((r : ℚ)⁻¹ • (v l + u l j))).value (((root e).2 l).2 j)
  have common e := (c e).fibre (r : ℚ)⁻¹ (by positivity)
  obtain ⟨len, bonds⟩ := Fence.IsSmall.exists_bonds (γ := γ) (z := q none) (fun j => name ((r : ℚ)⁻¹ • (v l + u l j))) (name ((r : ℚ)⁻¹ • v l))
    ⟨ample, long.nonneg, N0, ⟨_, _, pencil none⟩, Set.forall_mem_insert.2 ⟨(small none).of_le ample.nef (min_le_right ..),
      Set.forall_mem_range.2 fun j => (small (some j)).of_le ample.nef (min_le_right ..)⟩, by convert (flat.smul (inv_pos.2 s0).le).2 using 1; simp only [γ]; match_scalars <;> field_simp,
      fun p => le_of_eq_of_le (by push_cast; ring) ((thin _ le_add_self p).trans (le_of_add_le_of_nonneg_left (narrow.2.2 p) (mul_nonneg θ0.le (E0 p))))⟩ (l * a' * r)
  refine ⟨products (Fence.letters (q none) (fun j => name ((r : ℚ)⁻¹ • (v l + u l j))) (name ((r : ℚ)⁻¹ • v l))) len,
    ⟨_, _, _, _, rfl⟩, ρ.bounded_products far _ (((Set.finite_range _).insert _).insert _) ?_ _, ρ.eqOn_products ?_ _, ?_⟩
  · rintro _ (rfl | rfl | ⟨j, rfl⟩) <;> simp only [RingHom.map_mul, FreeRing.lift_of]
    exacts [σ.value_mem _, ⟨_, Degrees.mul _ (σ.value_mem _).choose_spec (σ.value_mem _).choose_spec⟩, σ.value_mem _]
  · have value e := (σ.represents_fraction_of_n_eq_two (pencil none).two (pencil none).is).value (common e)
    rintro _ (rfl | rfl | ⟨j, rfl⟩) <;> simp only [RingHom.map_mul, FreeRing.lift_of, Ray.arrow, below, above, value]
  obtain ⟨ε, ε0, less⟩ := exists_pos_mul_lt η0 ((γ.ν ^ Fintype.card J + 2) * (Fintype.card J * γ.ν) + len : ℕ)
  have each e : ∀ᶠ W in (c e).𝓦 i, γ.Lands h (q none) (fun j => name ((r : ℚ)⁻¹ • (v l + u l j))) (name ((r : ℚ)⁻¹ • v l)) len (C * (m + η)) (C * (δ / (T : ℕ) * m + η))
      ((c e).cls.D.raise h (c e).le) (W.ops (c e).tame (ρ.arrow T (σ.value (c e).Λ))).spaces := by
    filter_upwards [generic e, eventually_all.2 (kills e l), (c e).cone i l (r : ℚ)⁻¹ (by positivity) ε ε0] with W generic kills cone
    have short := (Words.Pair.len_eq ..).ge.trans generic.1.1
    have sends (q : Frac 𝐀) : Sends (W.pair (c e).tame) (W.pair (c e).tame) (W.φ (σ.value (c e).Λ q)) :=
      have := W.mem_ring (c e).tame (.inr ⟨σ.value_mem q, fun a _ => (Submonoid.mem_center_iff.1 (σ.value _ q).2 a).symm⟩); ⟨this.1, this.2⟩
    refine (lands ρ long (j := len) (γ := γ) (ξ := σ.value (c e).Λ) (z := q none) (num := fun j => name ((r : ℚ)⁻¹ • (v l + u l j))) (den := name ((r : ℚ)⁻¹ • v l))
      (D := (c e).cls.D.raise h (c e).le) (𝒩 := (c e).cls.frac '' (c e).s) (φ := W.φ) (isWord_pair (F := { F with isRing := { F.isRing with tame := (c e).tame } }) (c e).tame W (.id _) le_rfl |> fun w => ⟨w.1, w.2⟩)
      ⟨ENNReal.toReal_nonneg, η0.le⟩ generic.2 narrow (fun p => mod_cast thin _ le_self_add p) ⟨fun _ => sends _, fun m => ?_⟩ ?_
      ⟨(Finset.finite_toSet _).image _, Set.forall_mem_image.2 fun j m => ⟨(c e).cls.charts.ge ⟨j, rfl⟩, (generic.1.2 j m).imp fun _ k => ?_⟩⟩
      (fun _ k => ((c e).cls.cuts.raise _).has.2 ((c e).cls.lies fun j m => k _ ⟨j, m, rfl⟩)) (sends _) (fun j => ⟨sends _, ?_, fun _ _ _ _ => ?_⟩)
      (by rw [below]; exact (mul_le_mul_of_nonneg_left cone (Nat.cast_nonneg _)).trans less.le)).mono (m' := C * (m + η)) (η' := C * (δ / (T : ℕ) * m + η))
      (by gcongr _ * (?_ + _); exact short) (by gcongr _ * (_ * ?_ + _); exact short)
    · exact m.elim (σ.ratio_pencil (pencil none) (common e)) fun m => let ⟨j, hj⟩ := (c e).cls.charts.le m; σ.ratio_pencil ((c e).cls.pencil j) ((root e).1 j) hj.symm
    · rintro _ ((rfl | m) | ⟨j, rfl⟩)
      exacts [(small none).of_le ample.nef (min_le_left ..), let ⟨j, hj⟩ := (c e).cls.charts.le m; hj ▸ tiny e j, (small (some j)).of_le ample.nef (min_le_left ..)]
    · rw [(σ.represents_fraction_of_n_eq_two ((c e).cls.pencil j).two ((c e).cls.pencil j).is).value ((root e).1 j)]; exact kills_pair _ (x := _ ^ _) k
    · rw [above, ← SubmonoidClass.coe_pow, ← σ.χ.map_nsmul_eq_pow, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (mod_cast r0.ne'), σ.χ.map_nsmul_eq_pow]; exact kills j
    rw [above, below, σ.ratio_of_is (pencil (some j)).is, smul_add, σ.χ.map_add_eq_mul, ← mul_assoc]; rfl
  refine ⟨_, each false, ?_⟩
  filter_upwards [each true] with W' second W first p α μ parts light close A Z Z' A0 left right
  have on {V : Values} {Q : (X'.self.all.axes H').Mod V.R} (k : γ.LiesOnAll Q) : Lies G Q ∧ Lies b.V Q :=
    lies ((show Lies ((r : ℝ)⁻¹ • (σ.ord (u l j₀) - (s : ℝ)⁻¹ • S.1)) Q by rw [smul_sub]; exact k.1).of_smul inv.le) fun j => (k.2 j).of_smul inv.le
  have near e : γ.Nears h (min (huge d')⁻¹ (δ / (T : ℕ))) (fun _ Q => α * τ (partAlongDirection Q).obj.chi - μ * lean h Q) (p e) := by
    refine ⟨(parts e).1.1, fun V Q has k => ?_⟩
    replace has := inside e V Q ((parts e).1.2 V Q has) (on k).2
    have := size_nonneg h Q
    grw [(parts e).2 V Q has, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, (agree broad (on k).1).2 e has, ← mul_assoc, close]
  have few := (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 NeZero.one_le)).trans many
  have scale {a b c d : ℝ} (l : a * b ≤ c * d) : a * (A * b) ≤ c * (A * d) := by linear_combination A * l
  refine bonds (fun g le V Q k => ?_) light ⟨by positivity, min_le_left ..⟩ 
    ⟨(mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left ?_ A0), scale many⟩ (near _) (near _) (left N0 few first) (right N0 few second)
  · have more : g - h ∈ (𝐀).nef := by convert add_mem le (nsmul_mem (q none).1.nef (l * a' * r)) using 1; abel
    have up {U} (c : IsConvex (h.1 - U)) : IsConvex (g.1 - U) := sub_add_sub_cancel g.1 h.1 U ▸ Divisors.add_mem more c
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (one_pos.trans_le broad.one_le) _)]
    refine (agree ⟨by simpa using ample.add more, up broad.above, broad.one_le, (up <| broad.long · ·)⟩ (on k).1).1 ?_
    replace le : IsConvex (g.1 - (h.1 + (l * a') • (-σ.ord t ⊔ 0))) := by rw [← whole]; rw [mul_smul] at le; exact le
    exact ((le.add broad.above).add (fibre.const_mul l.cast_nonneg)).congr fun _ => by simp; ring
  have one : δ / (T : ℕ) ≤ 1 := div_le_one_of_le₀ long.mem.2 (by simp)
  grw [min_le_right, mul_left_comm, mul_add, mul_le_of_le_one_left η0.le one]

theorem HasLands.eventually_bonds [Grand.Variety.Serves K Φ] (lands : HasLands ι d d' n C) (C1 : 1 ≤ C) (far : d' + 1 ≤ n ∧ (numbers d').b ≤ n) (ρ : Ray n deg (k.mid h) F)
    (long : IsLong n k h T δ) (δ0 : 0 < δ) (η0 : 0 < η) (m0 : 0 ≤ m) (ends : k.ends.1 ≤ h) (top : ∃ a : ℕ, ∀ p, Far.Scales.top lineTestList p ≤ a * k.ends.1 p)
    (fibre : ∃ a : ℕ, IsConvex ((a : ℝ) • (-σ.ord t ⊔ 0) - b.z)) {B w j₀} (broad : Far.Scales.IsBroad lineTestList X'.self.all B h) (agrees : Far.Scales.Agrees lineTestList x (σ.ord <| u · ·) j₀ B w H')
    (under : σ.ord t ∈ Deg H' ∧ σ.ord t ⊔ 0 ∈ Deg H') {core : Bool → P' → ℝ}
    (inside : ∀ e (V : Values) (Q : (X'.self.all.axes H').Mod V.R), Lies (core e) Q → Lies b.V Q → Lies (x e).core Q) (c : ∀ e, Cells n σ h m (core e) u v t) :
    ∀ᶠ i in atTop, ∃ 𝓐, letI a e := ρ.arrow T (σ.value (c e).Λ)
      Boxes.Bounded F.ring (FreeRing.lift (a false) '' 𝓐) (c false).Λ ∧ 𝓐.EqOn (FreeRing.lift (a false)) (FreeRing.lift (a true)) ∧
      ∃ 𝒲 ∈ (c false).𝓦 i, ∀ᶠ W' in (c true).𝓦 i, ∀ W ∈ 𝒲, ∀ (p : Bool → Lift.Worlds.Part 𝐀) ⦃α μ⦄,
        (∀ e, (p e).D = (c e).cls.D.raise h (c e).le ∧ ∀ (V : Values) Q, Lies (x e).core Q → (p e).t V Q = α * (x e).value lineTestList Q - μ * lean h Q) →
        huge d' * (|α| * (Far.Scales.localNorm lineTestList / B ^ lineTestList.length) + |μ| * huge d') ≤ 1 → |α| * w ≤ min (huge d')⁻¹ (δ / (T : ℕ)) → letI e := C * (δ / (T : ℕ) * m + η)
        Bonds 𝓐 (p false).family (p true).family e e (W.ops (c false).tame (a false)).spaces (W'.ops (c true).tame (a true)).spaces :=
  (lands.eventually_landsImpliesReady C1 far ρ long δ0 η0 m0 ends top fibre broad agrees under inside c).mono fun _ => .imp fun _ ⟨_, a, b, 𝒲, large, k⟩ => ⟨a, b, 𝒲, large, k.mono
    fun _ k W m p _ _ parts light close => one_mul (C * _) ▸ k W m p (fun e => ⟨⟨congrArg _ (parts e).1, fun _ _ has => ((c e).cls.cuts.raise _).has.1 ((parts e).1 ▸ has)⟩, (parts e).2⟩)
      light close zero_le_one (fun _ _ _ _ _ _ _ _ l => by rw [one_mul, one_mul, (parts _).1]; exact l.ready long.nonneg)
        fun _ _ _ _ _ _ _ _ l => by rw [one_mul, one_mul, (parts _).1]; exact l.ready long.nonneg⟩

end FormsAsCovers.Summit.Far.Line
