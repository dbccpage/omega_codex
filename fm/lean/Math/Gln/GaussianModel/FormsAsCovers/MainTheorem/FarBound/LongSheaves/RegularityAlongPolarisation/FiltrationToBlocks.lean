import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondFiltration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow.First
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead)
open Second (cover native)
open Wide (via via_inf via_le worse acting IsLadder)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => ParametrisedFamilies.gauge _

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {l : Filter I} {S : Diagonal.Scales J B H.1 l} {i : I} {Q : LatticeQuotientFamily S} {f : ScaledKernel κ t}
  (F : First i Q f) (θ : ℝ) (s K : ℕ) (c : Numbers P) (m e w : ℝ≥0) (γ : Deg (S.h i)) {G b : Deg (S.h i)} {U V W : (Q.A i).Sub} {n : ℕ} {y : ℝ≥0}

local notation "𝐡" => Tests.Space.polar (Diagonal.Scales.h S i)
local notation "𝐚" => lift (dom S i) ((3 * d : ℝ) • Tests.Space.polar (eighth H))

abbrev rung (V : (Q.A i).Sub) : (native f (Q.L i).host).Sub := cover f (Q.L i).host (F.deg (3 * d + lead d s)) ((Q.L i).hull V (θ • (S.h i).1))

structure Serves : Prop where
  on : F.p.RuleLiesOnSites (.range TestsBoundedBy.odd)
  far : PartialClassEmbedding.more d c.N + 3 * d + lead d s ≤ 8 * F.K
  rows : 3 * d ≤ c.N
  pos : w ≠ 0
  saturated (j) ⦃M a⦄ : (native f (Q.L i).host).Lattice M → Ahead (X.self.all.rich (S.h i)) K a →
    𝔤 (M ((K + 1) • 𝐡)) (F.part s j ((K + 1) • 𝐡 + (3 * d : ℝ) • 𝐡)) ≤ ↑(9 * F.e) → 𝔤 (M a) (F.part s j (a + (3 * d : ℝ) • 𝐡)) ≤ w
  error : 4 * w + 4 * F.e ≤ e ∧ e ≤ c.η ∧ m ≤ c.m

variable (G) in
structure IsCorner : Prop where
  mem : behind (3 * d + s) γ ∈ F.𝒞 ∧ Ahead (X.self.all.rich (S.h i)) K γ
  nonneg : 0 ≤ θ • (S.h i).1
  peak : ∃ e m Γ', F.Peak θ s γ G (K + 1) e m Γ'
  null : 𝔤 ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1)) (Q.W F.U true i (behind F.o (behind (3 * d + s) γ))) = 0
  margin (j) : 𝔤 (Q.V j i (F.first (behind (3 * d + s) γ))) (Q.V j i (F.foot θ s γ)) ≤ ↑(F.y / 2)
  regular (j) : IsRegular c.N c.δ m e (dom S i) (corner (dom S i) 0 (F.part s j) γ)
  blocks : ∀ V ≤ Q.Γ i (F.foot θ s γ), IsRegular c.N c.δ m e (dom S i) (F.rows s ((Q.L i).hull V (θ • (S.h i).1)))
  long : (native f (Q.L i).host).Lattice (F.rows s ((Q.L i).hull (Q.Z i (F.foot θ s γ + G)) (θ • (S.h i).1)))

variable (b) in
structure IsRegularTwist : Prop where
  regular (j) : IsRegular c.N c.δ m e (dom S i) (corner (dom S i) 0 (F.part s j) b)
  ahead : ∀ n ≤ c.b + 3, Ahead (X.self.all.rich (S.h i)) K (b + ((n : ℝ) • fibre S i + c.δ • 𝐡))

variable (n) in
structure AreHullFiltrations (Y Z R : ℕ → (native f (Q.L i).host).Sub) : Prop where
  le : Z ≤ Y ∧ Y n ≤ F.rung θ s (Q.Γ i (F.foot θ s γ))
  block : ∃ N, letI V (j) := corner (dom S i) 0 (F.part s j) γ; c.IsBlock e (dom S i) m (V true) (V false) N ∧ ∀ (L : (native f (Q.L i).host).Limit) [Boxes.Faithful L] ⦃y⦄,
    c.Allow X (eighth H) (S.h i) y → 𝔤 (slow L (dom S i) (N ⊓ V false) 0) (L.lim (Z 0)) ≤ e ∧ ∀ k ≤ n, ∀ D ∈ Set.Icc 0 ((c.δ / 2) • (S.h i).1), c.Stands L (dom S i) e N (L.hull (Y k) D)
  under (L : (native f (Q.L i).host).Limit) [Boxes.Faithful L] ⦃y b⦄ : c.Allow X (eighth H) (S.h i) y → F.IsRegularTwist s K c m e b →
    letI hull V := L.hull V (b - γ + (c.δ / 2) • 𝐡 : Deg (S.h i)); letI top := hull (F.rung θ s (Q.Γ i (F.foot θ s γ)))
    c.Under L (dom S i) (w + e) (corner (dom S i) 0 (F.part s true) b) top ∧ c.Under L (dom S i) (w + e) (corner (dom S i) 0 (F.part s false) b) (hull (Z n) ⊔ top ⊓ hull (R n))

variable {F θ s K c m e w γ}

theorem rows_hull_eq_firstCoverBlock : F.rows s ((Q.L i).hull V (θ • (S.h i).1)) 𝐚 = F.rung θ s V := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using F.rows_eq s (n := 3 * d) (V := (Q.L i).hull V (θ • (S.h i).1))

theorem monotone_filtration_level : Monotone (F.rung θ s) := fun _ _ le => Second.cover_mono f le_rfl ((Q.L i).hull_mono le)

variable (i Q f) in
def Agreed (x : X.self.Ring) : Prop := Wide.Over (f.scene (Q.L i).host) ((Q.L i).w (mk₃ fun _ => X.self.fn x)) (acting (native f (Q.L i).host) x)

theorem filtration_level_map_le_sup {x} (central : x ∈ Subring.center X.self.Ring) (lies : Agreed i Q f x) (le : U.map (acting _ x) ≤ V ⊔ W) : (F.rung θ s U).map (acting _ x) ≤ F.rung θ s V ⊔ F.rung θ s W := by
  refine (lies.map ..).trans_le ((Second.cover_mono f (A := (Q.L i).host) le_rfl ?_).trans (Wide.prod_sup (f.scene (Q.L i).host) _).le)
  refine ((Q.L i).map_hull (π := acting _ x) (mk₃_surjective.forall.2 fun z => (Commute.map (x := fun _ => X.self.fn x) (y := z)
    (funext fun _ => (Subring.mem_center_iff.1 (PartialClassEmbedding.fn_central ⟨x, central⟩) _).symm) mk₃).map (Q.L i).w) fun _ => (Q.L i).map ..).trans_le
      (((Q.L i).hull_mono le).trans (spanned_le fun z m v k => ?_))
  obtain ⟨_, a, _, b, rfl⟩ := Submodule.mem_sup.1 (((Q.L i).sup ..).le k)
  rw [map_add]; exact Submodule.add_mem_sup (mem_spanned m a) (mem_spanned m b)

theorem sum_steps {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (G : Gauge R) {F : ℕ → Submodule R M} (mono : Monotone F) (p) : ∑ j ∈ .range p, G (F (j + 1)) (F j) ≤ G (F p) ⊥ := by
  induction p with | zero => simp | succ p ih => grw [Finset.sum_range_succ_comm, ih, G.add_of_le (mono p.le_succ) bot_le]

theorem exists_ladders [Boxes.Faithful (Q.L i)] {T} {g : Deg (S.h i)} {p : ℕ} {Φ N : ℕ → (Q.A i).Sub} (serves : F.Serves s K c m e w) (k : F.IsCorner θ s K c m e γ G) (scalars : Wide.AreScalars T g)
    (short : (n • g).1 ≤ G.1) (lies : ∀ x ∈ Subring.closure T, Agreed i Q f x) (ladder : IsLadder (acting _) T (p * n) Φ N) (up : Wide.Raises (acting _) T N)
    (many : 𝔤 ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1)) ⊥ + m < p * w)
    (inside : ∀ j, Φ j ≤ Q.Γ i (F.foot θ s γ)) (low : Q.Z i (F.foot θ s γ) ≤ Φ 0 ⊓ N 0) (last : N (p * n) ≤ Q.Z i (F.foot θ s γ + G)) (large : 𝔤 (Q.Γ i (F.foot θ s γ)) (Φ 0) ≤ ↑(F.y / 2)) :
    letI hull V := (Q.L i).hull V (θ • (S.h i).1)
    ∃ j, j + n ≤ p * n ∧ p * 𝔤 (hull (Φ (j + n))) (hull (Φ j)) ≤ 𝔤 (hull (Q.Γ i (F.foot θ s γ))) ⊥ + m ∧ ∃ Z, letI Y (a) := F.rung θ s (Φ (j + a)); letI R (a) := F.rung θ s (N (j + a))
      IsLadder (acting _) T n Y R ∧ IsLadder (acting _) T n Z R ∧ Wide.Raises (acting _) T R ∧
        F.AreHullFiltrations θ s K c m e w γ n Y Z fun _ => F.rung θ s (Q.Z i (F.foot θ s γ + G)) := by
  obtain ⟨_, _, _, peak⟩ := k.peak
  have size (j) : 𝔤 (F.rung θ s (Φ j)) ⊥ ≤ m := (Gauge.mono_left _ (rows_hull_eq_firstCoverBlock.ge.trans ((k.blocks _ (inside j)).mono (c := lift (dom S i) ((c.N : ℝ) • Tests.Space.polar (eighth H)))
    (smul_le_smul_of_nonneg_right (show (3 * d : ℝ) ≤ c.N from mod_cast serves.rows) (F.gauges _ k.mem.1).2.large.nonneg)))).trans (k.blocks _ (inside j)).bounded
  have p0 : p ≠ 0 := by rintro rfl; simp at many
  have mono : Monotone (Φ <| · * n) := fun _ _ l => ladder.mono (Nat.mul_le_mul_right n l)
  obtain ⟨j, lt, least⟩ := (Finset.range p).exists_min_image (fun j => 𝔤 ((Q.L i).hull (Φ ((j + 1) * n)) (θ • (S.h i).1)) ((Q.L i).hull (Φ (j * n)) (θ • (S.h i).1)) +
    𝔤 (F.rung θ s (Φ ((j + 1) * n))) (F.rung θ s (Φ (j * n)))) (by simpa)
  replace least := (Finset.card_nsmul_le_sum _ _ _ least).trans (Finset.sum_add_distrib.trans_le (add_le_add
    ((sum_steps (ParametrisedFamilies.gauge _) (F := fun j => (Q.L i).hull (Φ (j * n)) (θ • (S.h i).1)) (fun _ _ l => (Q.L i).hull_mono (mono l)) p).trans (Gauge.mono_left _ ((Q.L i).hull_mono (inside _))))
    ((sum_steps (ParametrisedFamilies.gauge _) (F := fun j => F.rung θ s (Φ (j * n))) (monotone_filtration_level.comp mono) p).trans (size _))))
  rw [Finset.card_range, nsmul_eq_mul, Nat.succ_mul, mul_add] at least
  have flat : 𝔤 (F.rung θ s (Φ (j * n + n))) (F.rung θ s (Φ (j * n + 0))) ≤ w := (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 p0) (by simp)).1 (le_add_self.trans (least.trans many.le))
  replace lt : j * n + n ≤ p * n := (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right n (Finset.mem_range.1 lt))
  generalize j * n = j at lt flat least
  have step {U V W x} (o : x ∈ T) := filtration_level_map_le_sup (F := F) (θ := θ) (s := s) (U := U) (V := V) (W := W) (scalars.le o).1 (lies x (Subring.subset_closure o))
  have first : IsLadder (acting _) T n (fun a => F.rung θ s (Φ (j + a))) fun a => F.rung θ s (N (j + a)) :=
    ⟨fun _ _ l => monotone_filtration_level (ladder.mono (by omega)), fun a _ l o => step o (ladder.step (k := j + a) (by omega) o)⟩
  have raises : Wide.Raises (acting _) T fun a => F.rung θ s (N (j + a)) := fun a x o => (step o ((up (j + a) x o).trans (sup_idem _).ge)).trans (sup_idem _).le
  have bounds (b) {E} (lattice : (native f (Q.L i).host).Lattice E) (top) : F.Bounds s γ K w b E := ⟨lattice, fun _ o => serves.saturated b (lattice.twist _) o top⟩
  have each (x) (o : x ∈ AddSubmonoid.closure (T ^ n)) :=
    have mem := Wide.scalars_mono short (AddSubmonoid.closure_le.2 (scalars.pow n).le o)
    bounds false (lattice_of_mem_center serves.on (k.blocks _ le_rfl).1 k.long mem.1) (peak.lastRung_le mem (lies x (AddSubmonoid.closure_le (S := (Subring.closure T).toAddSubmonoid).2
      (Submonoid.pow_subset (S := (Subring.closure T).toSubmonoid) Subring.subset_closure) o)))
  have long := (monotone_filtration_level (F := F) (θ := θ) (s := s) ((up.mono scalars.one lt).trans last)).trans rows_hull_eq_firstCoverBlock.ge
  have hull (V) : (Q.L i).lim V ≤ (Q.L i).hull V (θ • (S.h i).1) := le_spanned _ k.nonneg
  have main := exists_ladder scalars.finite scalars.one first raises (by have := serves.far; omega) k.mem.1 k.mem.2 (full_hull (Q.L i) (Q.Z i (F.foot θ s γ)) (θ • (S.h i).1))
    ((Gauge.anti_right _ (hull _)).trans (((Q.L i).gauge ..).trans (worse (k.margin false) (NNReal.half_le_self _)))) each (ne_top_of_le_ne_top ENNReal.coe_ne_top (size _)) flat serves.pos
  rw [Nat.cast_mul, Nat.cast_ofNat] at main
  obtain ⟨x, o, Z, le, second, top, gap, -⟩ := main (rows_hull_eq_firstCoverBlock.trans_le (le_inf (monotone_filtration_level ((le_inf_iff.1 low).1.trans (ladder.mono j.zero_le)))
    (monotone_filtration_level ((le_inf_iff.1 low).2.trans (up.mono scalars.one j.zero_le))))) ((monotone_filtration_level (inside _)).trans rows_hull_eq_firstCoverBlock.ge) long
  have less {u : ℝ≥0} {z : ℝ≥0∞} (v : ℝ≥0) (l : z ≤ u) (eq : u + v = 4 * w + 4 * F.e := by ring) : z ≤ e := worse l ((le_self_add.trans eq.le).trans serves.error.1)
  have regular := k.blocks _ (inside (j + n))
  refine ⟨j, lt, le_self_add.trans least, Z, first, second, raises, ⟨le, monotone_filtration_level (inside _)⟩, ⟨_, ⟨List.forall_mem_cons.2 ⟨k.regular _, List.forall_mem_cons.2 ⟨k.regular _, List.forall_mem_singleton.2 regular⟩⟩, fun a l => ?_⟩,
    fun L _ y allow => ⟨(L.gauge ..).trans ?_, fun a l D mem => ?_⟩⟩, fun L _ y b allow later => ?_⟩
  · have := F.covers s (n := a) (by have := serves.far; omega) k.mem.1 (full_hull (Q.L i) (Φ (j + n)) (θ • (S.h i).1))
      (nonpos_iff_eq_zero.1 ((Gauge.mono_left _ ((Q.L i).hull_mono (inside _))).trans k.null.le))
      ((Gauge.anti_right _ (hull _)).trans (((Q.L i).gauge ..).trans (worse (via (k.margin true) ((Gauge.anti_right _ (ladder.mono (Nat.zero_le _))).trans large)) (add_halves _).le)))
    exact this.imp (less (4 * w + F.e) ·) (less (4 * w + F.e) ·)
  · rw [Nat.cast_zero, zero_add, Pi.inf_apply, rows_hull_eq_firstCoverBlock]; exact less 0 (via (via_inf flat (via_le le_rfl)) gap)
  · exact Numbers.stands_hull regular (fun D _ u => (Boxes.Faithful.size u (regular.full D) (regular.finite D)).ge) allow serves.error.2.2 serves.error.2.1 ((first.mono l).trans rows_hull_eq_firstCoverBlock.ge)
      ((Gauge.mono _ rows_hull_eq_firstCoverBlock.le (first.mono a.zero_le)).trans (less (3 * w + 4 * F.e) flat)) mem
  have pos : 0 < c.δ := allow.small.trans_lt' (mul_pos (by positivity) allow.pos); have big := allow.large.isBig (X := X) (S.h i).2 allow.le
  have room : (𝐚).1 + (b - γ + (c.δ / 2) • 𝐡).1 + (c.δ / 4) • (S.h i).1 ≤ (3 * d : ℝ) • (eighth H).1 + (b - γ + c.δ • 𝐡).1 :=
    (le_add_of_nonneg_right (smul_nonneg (div_nonneg pos.le zero_le_four) (allow.large.nonneg.trans allow.le))).trans_eq
      (show (3 * d : ℝ) • (eighth H).1 + (b.1 - γ.1 + (c.δ / 2) • (S.h i).1) + _ + _ = _ + (b.1 - γ.1 + c.δ • (S.h i).1) by module)
  have near {z E} (u : F.Bounds s γ K w z E) (a) (l : a ≤ c.b + 3) := u.near (later.regular z) ((add_le_add l le_rfl).trans allow.far) (later.ahead a l)
  exact ⟨((Numbers.under_hull (L := L) (k.blocks _ le_rfl).1 big pos rows_hull_eq_firstCoverBlock.ge room).trans (near (bounds true (k.blocks _ le_rfl).1 peak.rows_le))).le le_rfl (zero_add _).le,
    (Numbers.under_kernel (fun _ u v => (Boxes.Faithful.size (L := L) le_rfl u v).ge) (k.blocks _ le_rfl).1 k.long (each x o).1
      (fun _ => inf_le_inf_left _ (le_sup_of_le_right le_sup_right)) big pos top rows_hull_eq_firstCoverBlock.ge room (near (each x o))).mono (sup_le_sup_left (inf_le_inf_left _ (L.hull_mono rows_hull_eq_firstCoverBlock.ge)) _)⟩

end FormsAsCovers.Summit.Far.Slow.First
