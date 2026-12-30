import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.FiltrationToBlocks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MultipleCoverTest

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead)
open Second (cover native)
open Wide (via via_sup via_inf via_le worse)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {c : Numbers P} {f : ScaledKernel κ t} {e y m : ℝ≥0}

section

variable {L : A.Limit} {dom : H.1 ∈ Deg h} {Γ Z Γ' : Deg h → A.Sub} {U : L.host.Sub} {G G' a : Deg h}

omit [NeZero d] in
theorem isTwice_along : IsTwice (A := Double.power (Fin 4) A) (Double.along {0, 1} <| Γ ·) (Double.along .univ <| Γ ·) := by
  let move (s : Finset (Fin 4)) : maps (Double.power (Fin 4) A) := ⟨.pi fun i => if i ∈ s then .proj (i + 2) else 0, by
    rintro _ ⟨x, rfl⟩; refine LinearMap.ext fun v => funext fun i => ?_; by_cases k : i ∈ s <;> simp [k]⟩
  have val (s v i) : (move s).1 v i = if i ∈ s then v (i + 2) else 0 := by by_cases k : i ∈ s <;> simp [move, k]
  refine ⟨move {2, 3}, move {0, 1}, fun a => ⟨le_antisymm (fun v k => ?_) (sup_le (fun v k => ?_) (Submodule.map_le_iff_le_comap.2 fun v k => ?_)), fun v k => ?_⟩⟩ <;> replace k := Double.mem_along.1 k
  · refine Submodule.mem_sup.2 ⟨![v 0, v 1, 0, 0], ?_, _, ⟨![v 2, v 3, 0, 0], ?_, rfl⟩, funext fun i => by fin_cases i <;> simp [val]⟩ <;>
      exact Double.mem_along.2 ⟨fun i => by fin_cases i <;> simp [k.1], fun i => by fin_cases i <;> simp⟩
  · exact Double.mem_along.2 ⟨k.1, by simp⟩
  · exact Double.mem_along.2 ⟨fun i => by rw [val]; split_ifs <;> simp [k.1], by simp⟩
  constructor <;> funext i <;> fin_cases i <;> simp [val, k.2 2 (by decide), k.2 3 (by decide)] <;> rfl

theorem lasts_joint [Fintype J] [DecidableEq J] {T : Finset J} {φ} (r : Double.Repeats T φ G Γ) (top : A.Lattice Γ) (bot : A.Lattice Z) (up : 0 ≤ G'.1) (one : Double.Lasts Γ Z G a e)
    (two : Double.Lasts Γ Z (G' + G) a e) : Double.Lasts (A := Double.power J A) (Double.along T <| Γ ·) (Double.joint T φ G Γ Z) G' a (3 * e) := by
  rw [Double.Lasts, Double.equationDefect, ← add_assoc] at two; obtain ⟨o, mem, eq⟩ := r.one
  have le : Z (a + G) ≤ Z (a + G' + G) := bot.mono (add_le_add (le_add_of_nonneg_right up) le_rfl)
  have inj : 𝔤 (Γ (a + G) ⊓ Z (a + G' + G)) (Z (a + G)) ≤ ↑(e + 0 + 0 + e) := via (via (via_inf (le_self_add.trans one) (via_le le_rfl))
    (via_le ((inf_comm ..).trans_le ((inf_sup_assoc_of_le (Γ a) le).ge.trans_eq (by rw [inf_comm])))))
      ((Gauge.sup_self ..).trans_le ((Gauge.anti_right _ (bot.mono (le_add_of_nonneg_right r.nonneg))).trans (le_add_self.trans two)))
  have onto : 𝔤 (Double.along T (Γ (a + G'))) (Double.along T (Γ a) ⊔ Double.joint T φ G Γ Z (a + G')) ≤ ↑(0 + e + 0) :=
    via (via_both (via_le le_rfl) ((Gauge.mono_left _ (r.total_le _)).trans ((Gauge.comap_le ..).trans (le_self_add.trans two)))) (via_le fun v k => by
      obtain ⟨u, x, z, w, sum⟩ := Submodule.mem_sup.1 k.2
      exact Submodule.mem_sup.2 ⟨Pi.single o u, Double.single_mem mem x, v - Pi.single o u, ⟨sub_mem k.1 (Double.single_mem mem (top.mono (le_add_of_nonneg_right up) x)),
        by simpa [← sum, eq]⟩, add_sub_cancel ..⟩)
  exact (add_le_add onto ((Gauge.mono_left _ (inf_le_inf_left _ inf_le_right)).trans ((r.gauge_le _ a).trans inj))).trans_eq (by push_cast; ring)

theorem hull_sup (L : A.Limit) (V W D) : L.hull (V ⊔ W) D = L.hull V D ⊔ L.hull W D := (sup_le (L.hull_mono le_sup_left) (L.hull_mono le_sup_right)).antisymm' (spanned_le fun z m v k => by
  obtain ⟨_, a, _, b, rfl⟩ := Submodule.mem_sup.1 ((L.sup ..).le k); rw [map_add]; exact Submodule.add_mem_sup (mem_spanned m a) (mem_spanned m b))

theorem IsTwice.lattice (k : IsTwice Γ Γ') (top : A.Lattice Γ) : A.Lattice Γ' := by
  obtain ⟨π, _, k⟩ := k
  refine ⟨fun a b s m => ?_, fun a => (k a).1 ▸ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨top.finite a, top.finite a⟩)
    ((Gauge.sup_le_add ..).trans (add_le_add le_rfl (by simpa using Gauge.map_le 𝔤 π.1 (Γ a) ⊥)))⟩
  rw [(k a).1, (k b).1]; exact Wide.sup_comap (top.maps s m) (Submodule.map_le_iff_le_comap.2 fun v j => ⟨_, top.maps s m j, (LinearMap.congr_fun (π.2 _ ⟨_, rfl⟩) v).symm⟩)

theorem IsTwice.doubledCover_regular {N} (k : IsTwice Γ Γ') (top : A.Lattice Γ) (fair : PartialClassEmbedding.IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N Γ e) : PartialClassEmbedding.IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N Γ' (e + e) := by
  have lattice := k.lattice top; obtain ⟨π, σ, k⟩ := k
  have comm : PartialClassEmbedding.Commutes (A.action h).hom (A.action h).hom σ.1 := fun x v => by
    induction x using DirectSum.Decomposition.inductionOn (X.self.all.deg h) with
    | zero => simp
    | homogeneous x => rw [PartialClassEmbedding.IsAction.hom_eq _ x.2]; exact (LinearMap.congr_fun (σ.2 _ ⟨_, rfl⟩) v).symm
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  have parts {a v} (m : v ∈ Γ' a) : ∃ u ∈ Γ a, σ.1 v ∈ Γ a ∧ u + π.1 (σ.1 v) = v := by
    obtain ⟨u, x, _, ⟨w, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ((k a).1.le m)
    rw [map_add, ((k a).2 u x).1, ((k a).2 w z).2, zero_add]; exact ⟨u, x, z, rfl⟩
  refine ⟨fun _ _ => lattice.finite _, fun n p l => (Double.defect_le_add_of_shortExact (f := .id) (g := σ.1) (top.keeps.toSpace _) (lattice.keeps.toSpace _) (top.keeps.toSpace _) (fun _ _ => rfl)
    (fun _ => comm _) Function.injective_id (fun a => ?_) (fun a => ?_) _).1.trans (add_le_add (fair.2 n p l) (fair.2 n p l))⟩
  · rw [Submodule.map_id]
    exact le_antisymm (fun v m => ⟨(k _).1.ge (Submodule.mem_sup_left m), ((k _).2 v m).1⟩) fun v m => let ⟨u, x, _, eq⟩ := parts m.1; by rwa [← eq, LinearMap.mem_ker.1 m.2, map_zero, add_zero]
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => (parts m).choose_spec.2.1) fun v m => ⟨_, (k _).1.ge (Submodule.mem_sup_right ⟨v, m, rfl⟩), ((k _).2 v m).2⟩

theorem IsTwice.regular {N δ m'} (k : IsTwice Γ Γ') (r : IsRegular N δ m' e dom Γ) (size : 𝔤 (Γ' (lift dom ((N : ℝ) • 𝐩 H))) ⊥ ≤ m) : IsRegular N δ m (e + e) dom Γ' :=
  have lattice : A.Lattice (Γ <| lift dom ·) := ⟨fun a b => @r.maps (lift dom a) (lift dom b), fun _ => r.finite _⟩
  ⟨k.lattice r.1, IsTwice.doubledCover_regular (k.imp fun _ => .imp fun _ k _ => k _) lattice r.fair, IsTwice.doubledCover_regular (k.imp fun _ => .imp fun _ k _ => k _) (lattice.twist _) r.later,
    fun n i => by obtain ⟨π, _, k⟩ := k; rw [(k _).1, (k _).1]; exact via_sup (r.margin n i) ((Gauge.map_le ..).trans (r.margin n i)), size⟩

theorem IsTwice.stands {D} (k : IsTwice Γ Γ') (lifting : Lifting L) (s : c.Stands L dom e Γ (L.hull (Γ a) D)) (r : IsRegular c.N c.δ c.m c.η dom Γ') [Boxes.Faithful L] :
    c.Stands L dom (e + e) Γ' (L.hull (Γ' a) D) := by
  obtain ⟨π, _, k⟩ := k; obtain ⟨F, lifts, -⟩ := lifting; replace lifts := lifts π
  refine ⟨r, fun D _ u => (Boxes.Faithful.size u (r.full D) (r.finite D)).ge, full_hull _ _ _, ?_, ?_⟩ <;> rw [(k a).1, hull_sup, ← L.map_hull lifts.1 lifts.2]
  · rw [slow, (k _).1, L.sup, ← lifts.2]; exact via_sup s.large ((Gauge.map_le ..).trans s.large)
  refine (s.under.le (fun _ => le_sup_left.trans (k _).1.ge) le_rfl).sup fun n l => ((Gauge.map_le _ (F π) ..).trans (s.under n l)).trans'
    (Gauge.mono _ (spanned_le ?_) ((lifts.2 _).trans_le (L.mono (le_sup_right.trans (k _).1.ge))))
  rintro x m _ ⟨v, j, rfl⟩; exact ⟨_, mem_spanned m j, LinearMap.congr_fun (lifts.1 x) v⟩

theorem Numbers.Stands.closure (s : c.Stands L dom e Γ U) : c.Stands L dom e Γ ((𝔤).closure U) := ⟨s.1, s.2, s.3.closure, (Gauge.closure_right ..).trans_le s.4, fun n l =>
  ((Gauge.closure_left ..).trans_le (s.5 n l)).trans' (Gauge.mono_left _ (spanned_le fun _ m _ j => closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 fun _ => mem_spanned m)) j))⟩

theorem Numbers.Gauges.closure {p} (g : c.Gauges f L dom p y U) : c.Gauges f L dom p y ((𝔤).closure U) := ⟨g.1, g.2, g.3, g.4, fun V le n l => by
  have null := Second.cover_null (f := f) (A := L.host) (D := (t * (n + c.δ / 16)) • H.1) ((Gauge.self_inf ..).trans ((Gauge.le_closure_iff _).1 le))
  refine le_trans ?_ ((g.high (V ⊓ U) inf_le_right n l).trans (mul_le_mul_right (add_le_add (Gauge.mono_left _ (spanned_le fun _ m _ j => mem_spanned m (Submodule.mem_inf.1 j).1)) le_rfl) _))
  rw [f.len_row, f.len_row]; exact (Gauge.triangle ..).trans (add_le_of_nonpos_left null.le)⟩

end

namespace First

variable {l : Filter I} {S : Diagonal.Scales J B H.1 l} {i : I} {Q : LatticeQuotientFamily S} (F : First i Q f) {θ ρ : ℝ} {s K n : ℕ} {γ G : Deg (S.h i)} {Γ' : Deg (S.h i) → (Q.A i).Sub} [Boxes.Faithful (Q.L i)]

omit [Boxes.Faithful (Q.L i)] in
theorem _root_.FormsAsCovers.Summit.Far.Slow.LatticeQuotientFamily.top_eq (up : ∀ j, 0 ≤ (S.g i j).1) (U D) : Q.W U true i D = (Q.L i).hull (Q.Γ i (d • 𝐩 (S.h i))) (D + (U + (2 * d : ℝ) • (S.E i).1)) :=
  (Q.L i).lattice_self up

theorem _root_.FormsAsCovers.Summit.Far.Slow.LatticeQuotientFamily.Stand.twice {U b} (k : Q.Stand c U K m e i) (mem : b ∈ window S K i) (up : ∀ j, 0 ≤ (S.g i j).1) (twice : IsTwice (Q.Γ i) Γ')
    (lifting : Lifting (Q.L i)) (size : 𝔤 (corner (dom S i) 0 Γ' b ((c.N : ℝ) • fibre S i)) ⊥ ≤ m) (le : m ≤ c.m ∧ e + e ≤ c.η) :
    letI Δ := (Q.L i).hull (Γ' (d • 𝐩 (S.h i))) (b.1 + (U + (2 * d : ℝ) • (S.E i).1))
    c.Stands (Q.L i) (dom S i) (e + e) (corner (dom S i) 0 Γ' b) Δ ∧ ∀ y ≥ e + e, c.IsTop (Q.L i) (dom S i) m y Δ := by
  obtain ⟨regular, stands⟩ := k true mem.1 mem.2
  replace twice : IsTwice (corner (dom S i) 0 (Q.Γ i) b) (corner (dom S i) 0 Γ' b) := twice.imp fun _ => .imp fun _ k _ => k _
  have eq (V : Deg (S.h i) → (Q.A i).Sub) : V (d • 𝐩 (S.h i)) = corner (dom S i) 0 V b ((3 * d : ℝ) • fibre S i - b - (2 * d : ℝ) • 𝐩 (S.h i)) := congrArg V (by simp only [map_smul]; module)
  rw [Q.top_eq up, eq (Q.Γ i)] at stands; rw [eq Γ']; replace regular := twice.regular regular size
  replace stands := twice.stands lifting stands (regular.weaken le.1 le.2)
  exact ⟨stands, fun y more => ⟨_, regular.weaken le_rfl le.2, stands.keeps, stands.under.le le_rfl more⟩⟩

variable {Γ : (P → ℝ) → (Q.A i).Sub} (free : Boxes.IsFree (Q.A i) Γ ρ) (eq : ∀ D, Q.Γ i D = Γ ↑(D + (n : ℝ) • 𝐩 (S.h i))) (up : ∀ j, 0 ≤ (S.g i j).1) (above : (2 * d : ℝ) • H.1 ≤ F.U)
  (large : IsLarge (S.h i).1) (narrow : θ ∈ Set.Icc 0 1) (cv : IsConvex γ.1)
include free eq up above large narrow cv

theorem null_of_free {a b : Deg (S.h i)} (nef : IsConvex a.1) (sum : γ + a = b) :
    𝔤 ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1 + a.1)) (Q.W F.U true i (behind F.o (behind (3 * d + s) b))) = 0 := by
  subst sum; have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d); have n0 := n.cast_nonneg (α := ℝ)
  obtain ⟨x, val⟩ : ∃ x, (F.o + (3 * d + s) : ℝ) • (S.E i).1 + γ.1 = x := ⟨_, rfl⟩
  have base : IsConvex x := val ▸ isConvex_add₂ (isConvex_smul (B.convex (S.E i).2) _) cv
  have first := free.hull_le (Q.L i) (isConvex_add₂ base (isConvex_smul (S.h i).2 (3 * d - θ + n) (by linarith only [one, narrow.2, n0]))) (isConvex_add₂ (isConvex_smul (S.h i).2 θ narrow.1) nef)
  have second := (Gauge.le_closure_iff _).1 ((Gauge.le_closure ..).trans (Second.closure_hull free (Q.L i) (isConvex_smul (S.h i).2 (d + n)) (Second.large_smul (by linarith only [one, n0]) large)
    (isConvex_add₂ (isConvex_add₂ base nef) (isConvex_smul (S.h i).2 (2 * d)))).ge)
  rw [show x + (3 * d - θ + n) • (S.h i).1 + (θ • (S.h i).1 + a.1) = (d + n : ℝ) • (S.h i).1 + (x + a.1 + (2 * d : ℝ) • (S.h i).1) by module] at first
  rw [Q.top_eq up, eq, eq]
  refine nonpos_iff_eq_zero.1 ((Gauge.mono _ ((Q.L i).hull_mono (congrArg Γ ?_).le) (((Q.L i).hull_mono (congrArg Γ ?_).le).trans (spanned_mono ?_))).trans
    ((Gauge.triangle ..).trans (add_nonpos first.le second.le)))
  · change (behind F.o _).1 + (3 * d : ℝ) • (S.h i).1 - θ • (S.h i).1 + (n : ℝ) • (S.h i).1 = _; rw [val_behind, val_behind, ← val]; module
  · change _ = d • (S.h i).1 + (n : ℝ) • (S.h i).1; module
  exact le_of_eq_of_le (by rw [val_behind, val_behind, Submodule.coe_add, ← val, congrArg ((2 * d : ℝ) • ·) (S.eq i)]; module) (add_le_add le_rfl (add_le_add above le_rfl))

theorem peak_of_free {m' Δ} (far : 3 * d + 8 * K + lead d s ≤ 8 * F.K) (mem : behind (3 * d + s) (behind K 0) ∈ F.𝒞 ∧ (behind K (-γ)).1 ∈ B.cone) (pos : 0 ≤ (behind K (-γ)).1 ∧ 0 ≤ G.1) (t0 : 0 < t)
    (lifting : Lifting (Q.L i)) (twice : IsTwice (Q.Γ i) Γ') (error : 3 * e + F.c.η ≤ F.y) (lattice : (Q.A i).Lattice (Q.Γ i) ∧ (Q.A i).Lattice (Q.Z i))
    (trades : HullsTransferDivisors f H θ (F.o + F.θ + (3 * d + 8 * K + lead d s : ℕ) / 8) m' F.e (S.h i)) (g : F.c.Gauges f (Q.L i) (dom S i) F.p F.y Δ) : letI b : Deg (S.h i) := behind (3 * d + s) (behind K 0)
    Δ = (Q.L i).hull (Γ' (d • 𝐩 (S.h i))) ((behind F.o b).1 + (F.U + (2 * d : ℝ) • (S.E i).1)) → F.c.Stands (Q.L i) (dom S i) e (corner (dom S i) 0 Γ' (behind F.o b)) Δ →
    (∀ n ≤ F.c.b + 3, ∀ δ ∈ [0, F.c.δ], Double.Lasts (Q.Γ i) (Q.Z i) G ((n : ℝ) • fibre S i + δ • 𝐩 (S.h i) + F.first b) e) → 𝔤 (Γ' (F.first b + 𝐩 (S.h i) + G)) ⊥ ≤ m' →
      F.Peak θ s γ G K e m' Γ' ∧ (native f (Q.L i).host).Lattice (F.rows s ((Q.L i).hull (Q.Z i (F.foot θ s γ + G)) (θ • (S.h i).1))) := by
  rintro rfl stands lasts bound
  have sub : Q.Γ i ≤ Γ' := let ⟨_, _, k⟩ := twice; fun _ => le_sup_left.trans (k _).1.ge
  have null := F.null_of_free (s := s) free eq up above large narrow cv (B.convex mem.2) (b := behind K 0) (by simp only [behind]; module)
  have size : 𝔤 ((Q.L i).hull (Γ' (F.foot θ s γ + G)) (θ • (S.h i).1 + (behind K (-γ)).1)) ⊥ ≤ m' :=
    (Gauge.mono_left _ ((Q.L i).hull_le (large.isBig (S.h i).2 le_rfl) (twice.lattice lattice.1) _ (θ • 𝐩 (S.h i) + behind K (-γ)) one_pos)).trans ((Gauge.closure_left ..).trans_le
      (((Q.L i).gauge_bot _).trans ((Gauge.mono_left _ (congrArg Γ' (by simp only [foot, first, behind]; module)).le).trans bound)))
  have long := (Gauge.mono_left _ ((Q.L i).hull_mono ((F.sub.1 _).trans (sub _)))).trans size
  refine ⟨⟨far, mem, lifting, twice, pos.2, error, lattice.2, lasts, ⟨null, _, stands.closure, g.closure, (Q.top_eq up ..).trans_le (((Q.L i).hull_mono (sub _)).trans (Gauge.le_closure ..)), ?_⟩,
    trades, List.forall_mem_cons.2 ⟨(Gauge.mono_left _ ((Q.L i).hull_mono ((twice.lattice lattice.1).mono (le_add_of_nonneg_right pos.2)))).trans size, List.forall_mem_singleton.2 long⟩⟩, ?_⟩
  · obtain ⟨π, _, k⟩ := twice; obtain ⟨_, lifts, -⟩ := lifting
    rw [Q.top_eq up] at null; rw [(k _).1, (k _).1, hull_sup, hull_sup, ← (Q.L i).map_hull (lifts π).1 (lifts π).2, ← (Q.L i).map_hull (lifts π).1 (lifts π).2]
    exact (Gauge.le_closure_iff _).2 (nonpos_iff_eq_zero.1 ((Gauge.sup_sup ..).trans (add_nonpos null.le ((Gauge.map_le ..).trans null.le))))
  have pθ : 0 < F.θ := (mul_pos two_pos g.pos).trans_le F.numbers.2.2.1
  have fin := (trades (Q.L i) _ (b := θ • (S.h i).1) (isConvex_congr convex_zero) mem.2 long).1.finite
  refine Second.IsFinite.lattice (fun D nef => ne_top_of_le_ne_top ((Second.spanned_cover f _ t0.le).finite (G := ParametrisedFamilies.gauge _) (Second.large_smul (by positivity) (smul_inv_smul₀ (by simp : (8 : ℝ) ≠ 0) H.1 ▸ Second.large_smul (by simp) g.large)) fin
    (isConvex_smul (Divisors.sup_mem nef convex_zero) t⁻¹) (smul_nonneg (by positivity) le_sup_right)) (Gauge.mono_left _ (Second.cover_mono f (A := (Q.L i).host)
      (le_sup_left.trans (smul_inv_smul₀ t0.ne' _).ge) (spanned_mono (le_add_of_nonneg_right pos.1))))) t0.le (isConvex_smul (isConvex_smul H.2 _) t) _

end First

end FormsAsCovers.Summit.Far.Slow
