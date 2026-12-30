import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ProductExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RegularQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LocalTestCombination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.CoverKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open CategoryTheory Limits RamanujanBound Finset Filter Topology Transport Diagonal PartialClassEmbedding
open Subquotient₃ (Last IsNearlyRegularOnWindow HasApproximateTest)
open QuaternionForms (Gauge)
open Grand.Limit (Divisors)
open Robustness.Inner (shift)
open Robustness.Ranks (nef_sub weight)
open Language.Thick (coh)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P V J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (convex P).Convex}

local notation "𝐡" => Tests.Space.polar h

local instance : Same (X.self.all.axes h) (X.self.all.axes h) :=
  have self : (X.self.all.axes h).NoZero (.range (X.self.all.axes h).x) := fun j => ⟨1, by simpa using Ideal.subset_span (Set.mem_range_self j)⟩; ⟨self, self⟩

section
variable {𝒱 : FormsAsCovers.Bound.Flat.Values} {M : Line.SecMod 𝒱.R X h} {z : J → Deg h} {K k : ℕ} {e L : ℝ} {ℓ : ℕ → ℝ}

theorem defect_le_of_isNearlyRegularOnWindow (r : IsNearlyRegularOnWindow M z K e L ℓ) (le : k + d < K) : Robustness.Ranks.koszulHomologyLength₃ (X.self.all.axes h) M.ground (k • 𝐡) ≤ e :=
  r.flaw _ fun j l => add_nsmul 𝐡 k j ▸ ⟨nsmul_mem (X.self.all.rich h).mem _, nef_sub (X.self.all.rich h).mem (by omega)⟩

end

variable (d) in
theorem exists_thick (N : ℕ) : ∃ C : ℕ, ∀ {P J : Type} [Divisors P] {X : Summit.Model P d} {h} {𝒱 : FormsAsCovers.Bound.Flat.Values} {M : Line.SecMod 𝒱.R X h} {z : J → _} {K e L ℓ T},
    IsNearlyRegularOnWindow M z K e L ℓ → Test.IsPlain T → Test.Suits (stage X h ∅ 𝒱.R) T → N + C + d < K → ∃ (E : (X.self.all.axes h).Mod 𝒱.R) (Z : _) (u : Z ⟶ M.ground) (v : Z ⟶ coh 0 E),
      Infinity.Thickness.Thick T.ξ E ∧ ∀ n ≤ N, letI c := n • (convex P).polar h; IsIso (u.app c) ∧ isoError (v.app c) + Frame.irreg E c ≤ C * e := by
  refine (Robustness.Ranks.exists_bare d N).exists.imp fun C bare P J _ X h 𝒱 M z K e L ℓ T r plain suits far => ?_
  let l : Robustness.Ranks.Stage d := { stage X h ∅ 𝒱.R with κ := ⟨(T.ξ · |>.x) '' .Ioi 0, ∅, ∅⟩ }
  have nef := (X.self.all.rich h).mem
  have : Same l.𝔸 (X.self.all.axes h) := inferInstanceAs (Same (X.self.all.axes h) (X.self.all.axes h))
  obtain ⟨E, k⟩ := bare l (X.self.all.axes h) rfl M.ground
  obtain ⟨Z, u, v, near⟩ := k.near
  have ahead {c} (m : c ∈ l.window C) : c ∈ l.A.nef ∧ K • l.h - c ∈ l.A.nef := ⟨sub_add_cancel c l.h ▸ add_mem m.1 nef, Robustness.Ranks.nef_trans (nef_sub nef (by omega)) m.2⟩
  replace suits : Test.Suits l T := ⟨rfl, rfl, suits.γ, fun δ p => ⟨δ, p, rfl⟩, suits.unique⟩
  refine ⟨E, Z, u, v, suits.thick suits.mem (k.has (fun _ m => r.len_le (ahead m)) rfl (by constructor <;> simp [l]) (by simp [l]) fun ε pos => ?_).thick, fun n le =>
    (near _ (nsmul_mem nef n) (nef_sub nef le)).imp_right (· e fun j lt => ⟨defect_le_of_isNearlyRegularOnWindow r (by omega), add_nsmul ((convex P).polar h) n j ▸ defect_le_of_isNearlyRegularOnWindow r (by omega)⟩)⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul L).tendsto 0).eventually_le_const ((mul_zero L).trans_lt pos))] with θ (p : 0 < θ) (small : L * θ ≤ ε)
  rintro _ ⟨δ, q, rfl⟩ mem c - top
  have thin := r.thin p.le (c := c) (ahead top)
  rw [M.ground_act (by rwa [add_sub_cancel_left]), plain.2 δ q]
  rw [Line.isoError_eq_sub] at thin
  exact show len (M.obj (c + θ • (convex P).polar h)) ≤ rank (M.act c (c + θ • (convex P).polar h) (X.self.fn 1)) + ε by rw [map_one]; linarith only [thin, small, rank_le_src (M.act c (c + θ • (convex P).polar h) 1)]

variable {A : Native X} [AddCommGroup V] [Module A.R V] (S : Last V J X h ⟨A.R⟩) (π : A.N →ₗ[A.R] V) (Γ : Deg h → A.Sub) (o n s : ℕ) {N K k : ℕ} {e m : ℝ≥0} {L : ℝ} {ℓ : ℕ → ℝ}

def part (j : Bool) (a : Deg h) : A.Sub := Γ a ⊓ ((S.sub n j).row (a + s • 𝐡 + o • 𝐡)).comap π

variable (N e) in
structure Covers : Prop extends A.Lattice Γ where
  comm {D x} : x ∈ secs X D → π ∘ₗ A.y x = S.u x ∘ₗ π
  moves {a b : Deg h} {D x} : x ∈ secs X D → a.1 + D ≤ b.1 → Γ a ≤ (Γ b).comap (A.y x)
  linear (k q : ℕ) {δ : ℝ≥0} : (2 * d + 1) * q * δ ≤ 1 → q * 𝔤 (Γ ((k + δ : ℝ) • 𝐡)) (Γ ((k : ℝ) • 𝐡)) ≤ (d + 1) * 𝔤 (Γ ((k : ℝ) • 𝐡)) ⊥
  inside (k : ℕ) : 𝔤 (Γ (k • 𝐡)) (((S.sheet o n).row (k • 𝐡 + s • 𝐡)).hi.comap π) = 0
  onto : ∀ k ≤ N, 𝔤 ((S.sheet o n).row (k • 𝐡 + s • 𝐡)).hi ((Γ (k • 𝐡)).map π) ≤ e
  gaps : ∀ k ≤ N, gap 𝔤 A.y (axis X h) (Γ (k • 𝐡 - 𝐡)) (Γ (k • 𝐡)) ≤ e / (d + 2)

variable {S π Γ o n s}

theorem annihilates_of_nearlyRegularOnWindow {J'} {z : J' → Deg h} (r : IsNearlyRegularOnWindow (S.sheet o n).mod z K e L ℓ) (closed : (𝔤).Closed (S.T false)) {y a b} (up : 0 ≤ (z y).1) (eq : b - a = z y) :
    ((S.sheet o n).row a).hi ≤ ((S.sheet o n).row b).lo := by
  have fin : (shift (S.sub n true) (o • 𝐡)).IsFinite := fun _ => S.finite_sub n true _
  have null := (fin.rank_act (C := shift (S.sub n false) (o • 𝐡)) (x := X.self.all.of (z y) 1) (eq ▸ Tests.Filtration.of_mem ..)).symm.trans
    ((Robustness.RegularPairs.rank_iso (S.nonempty_iso (o := o) n).some a b _).symm.trans ((congrArg rank (r.ground up a b)).trans (rank_zero ..)))
  rw [show (S.action.exact h 1).hom (X.self.all.of (z y) 1) = .id from (IsAction.hom_of _ (X.self.all.one up)).trans (S.action.exact h 1).one, Submodule.map_id] at null
  have sat {T} (c : (𝔤).Closed T) (g : Deg h) : (𝔤).Closed (Subquotient₃.sat S.u T g) := .iInf fun _ => c.comap _
  have late (k : ℕ) : (𝔤).Closed (Subquotient₃.beyondRow h S.u (S.T true) k) := by cases k <;> exact Gauge.closed_closure _ _
  have all : (𝔤).Closed ((S.sheet o n).row b).lo := Gauge.Closed.inf (.iInf fun k => sat (late k) _) ((sat closed _).inf (.iInf fun _ => sat closed _))
  exact all (((ENNReal.toReal_eq_zero_iff _).1 null).resolve_right (fin.ne_top _))

namespace Covers
variable (c : Covers S π Γ o n s N e)
include c

theorem covers_shift (le : K + k ≤ N) : Covers S π (Γ <| · + k • 𝐡) o n (k + s) K e := ⟨c.toLattice.twist _, c.comm,
  fun m l => c.moves m ((add_right_comm ..).trans_le (add_le_add_left l _)), fun j q δ l => by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ k, ← add_smul, Nat.cast_add, add_right_comm] using c.linear (j + k) q l, fun j => by simpa only [add_nsmul, add_assoc] using c.inside (j + k),
  fun j l => by simpa only [add_nsmul, add_assoc] using c.onto (j + k) (by omega), fun j l => by simpa only [add_nsmul, add_sub_right_comm] using c.gaps (j + k) (by omega)⟩

theorem isMap : Robustness.IsMap (A.action h).hom (S.action.exact h 1).hom π := (A.action h).commutes _ fun _ _ m => c.comm (fn_mem m)

def sub (j : Bool) : Robustness.Sub (X.self.all.deg h) (A.action h).hom := ⟨part S π Γ o n s j, fun _ _ _ m v x =>
  ⟨c.keeps m v x.1, Set.mem_of_eq_of_mem (s := (S.sub n j).row _) (c.isMap _ v) ((shift (shift (S.sub n j) (o • 𝐡)) (s • 𝐡)).stable m x.2)⟩⟩

theorem isFinite (j) : (c.sub j).IsFinite := fun a => ne_top_of_le_ne_top (c.finite a) (Gauge.mono_left _ inf_le_left)

theorem sub_le : c.sub false ≤ c.sub true := fun _ => inf_le_inf_left _ (Submodule.comap_mono (S.sub_le n _))

theorem lattice (j) : A.Lattice (part S π Γ o n s j) := ⟨((A.action h).keeps (N := (c.sub j).row)).1 fun _ _ _ m _ x => (c.sub j).stable m x, c.isFinite j⟩

theorem null (k : ℕ) : 𝔤 (Γ (k • 𝐡)) (part S π Γ o n s true (k • 𝐡)) = 0 := (Gauge.self_inf ..).trans (c.inside k)

theorem exists_map : ∃ φ : (c.sub true).sp (c.sub false) ⟶ (S.sheet o n).mod.ground.twist (s • 𝐡), ∀ k ≤ N, isoError (φ.app (k • 𝐡)) ≤ e := by
  let W j := shift (shift (S.sub n j) (o • 𝐡)) (s • 𝐡); have fin : (W true).IsFinite := fun _ => S.finite_sub n true _
  obtain ⟨φ, rank⟩ := (c.isFinite true).exists_hom (C := c.sub false) (C' := W false) fin c.isMap (fun _ => Submodule.map_le_iff_le_comap.2 inf_le_right)
    fun _ => Submodule.map_le_iff_le_comap.2 inf_le_right
  have i := (Robustness.Inner.nonempty_shift (A := shift (S.sub n true) (o • 𝐡)) (fun _ => S.finite_sub n true _) _ (s • 𝐡)).some ≪≫
    (GrMod.twistF _ _ (s • 𝐡)).mapIso (S.nonempty_iso (o := o) n).some.symm
  refine ⟨φ ≫ i.hom, fun k le => (isoError_comp_le (φ.app _) (i.hom.app _)).trans ?_⟩
  have top : 𝔤 (((c.sub true).row (k • 𝐡)).map π) ((W false).row (k • 𝐡)) ≠ ∞ := (Gauge.map_left ..).trans_ne ((c.isFinite true).ne_top _)
  have a := ENNReal.toReal_mono top (((Gauge.anti_right 𝔤 (inf_le_inf_right _ inf_le_left : _ ≤ (c.sub false).row (k • 𝐡))).trans (Gauge.self_inf ..).le).trans (Gauge.map_left ..).ge)
  have b := ENNReal.toReal_le_add ((Gauge.triangle 𝔤 ((W true).row (k • 𝐡)) ..).trans (add_le_add (c.onto k le) ((Gauge.triangle ..).trans
    ((add_le_add_left ((Gauge.map_le ..).trans (c.null k).le) _).trans (zero_add _).le)))) (by simp) top
  rw [isoError_of_isIso (i.hom.app _), Line.isoError_eq_sub, rank, fin.len_sp_obj_eq_toReal, (c.isFinite true).len_sp_obj_eq_toReal, add_zero, sub_le_iff_le_add]
  exact (add_le_add a b).trans_eq (by rw [add_left_comm, two_mul]; rfl)

variable {J' : Type} {z : J' → Deg h} (r : IsNearlyRegularOnWindow (S.sheet o n).mod z K e L ℓ)
include r

theorem quotient_part_regular (far : N + s ≤ K) (j) : IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N (part S π Γ o n s j) ((2 + 2 ^ (d + 1) * (d + 2)) * e) := by
  have ray {Z} (k : A.Lattice Z) : Keeps (Axes.spaceDeg d) ((A.action h).hom.comp (X.self.all.axes h).toSpace.ring) (Z ∘ (X.self.all.axes h).toSpace.deg) :=
    fun _ _ _ m => k.keeps (by rw [← map_sub]; exact (X.self.all.axes h).toSpace.mem _ _ m)
  have top (a : ℤ) (p : d < a) (q : a ≤ N) := ((ray (c.lattice true)).koszulIrregularity_le_add (c := 0) (ray c.1) (on_rows (𝔸 := X.self.all.axes h)
    (P := fun a => 𝔤 (part S π Γ o n s true a) (Γ a) ≤ 0 ∧ 𝔤 (Γ a) (part S π Γ o n s true a) ≤ 0) (fun k _ => ⟨(Gauge.eq_zero _ inf_le_left).le, (c.null k).le⟩) p q)).trans
      ((add_le_add ((nearlyRegular_of_gap_le c.1 c.gaps).flaw a p q) (mul_zero _).le).trans (add_zero _).le)
  refine ⟨fun _ _ => c.isFinite j _, fun a p q => ?_⟩
  specialize top a p q
  cases j; swap; · exact top.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (le_add_right one_le_two)))
  let O : Robustness.Sub _ (A.action h).hom := PartialClassEmbedding.none (l := stage X h ∅ A.R)
  obtain ⟨k, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt p)
  obtain ⟨⟨φ, near⟩, _, _, _, short⟩ := And.intro c.exists_map ((c.isFinite true).exists_short c.sub_le O)
  replace short := (Robustness.Ranks.koszulHomologyLength_shortExact_le (𝔸 := X.self.all.axes h) (c := k • 𝐡) short).2.2
  replace near := (Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := X.self.all.axes h) (c := k • 𝐡) φ fun j l => add_nsmul 𝐡 k j ▸ near (k + j) (by omega)).1
  replace top := ENNReal.ofReal_le_coe.1 ((Robustness.RegularPairs.irregularity_eq_koszulHomologyLength (O := O) (c.isFinite true) rfl k).ge.trans top)
  refine (Robustness.RegularPairs.irregularity_eq_koszulHomologyLength (O := O) (c.isFinite false) rfl k).trans_le (ENNReal.ofReal_le_coe.2 ?_)
  dsimp only at short
  rw [show c.sub false ⊔ O = _ from sup_eq_left.2 fun _ => bot_le] at short; rw [Robustness.Hodge.koszulHomologyLength_twist, ← add_nsmul, weight] at near; rw [natCast_zsmul] at top ⊢
  exact short.trans ((add_le_add (near.trans (add_le_add_left (defect_le_of_isNearlyRegularOnWindow r (by omega)) _)) top).trans_eq (by push_cast; ring))

theorem size_le (a : k ≤ N) (b : k + s ≤ K) : (𝔤 (part S π Γ o n s true (k • 𝐡)) (part S π Γ o n s false (k • 𝐡))).toReal ≤ ℓ (k + s) + 2 * e := by
  obtain ⟨φ, near⟩ := c.exists_map
  specialize near k a; have top : len (((S.sheet o n).mod.ground.twist (s • 𝐡)).obj (k • 𝐡)) ≤ _ := (add_nsmul 𝐡 k s ▸ r.ray _ b :)
  refine (c.isFinite true).len_sp_obj_eq_toReal (C := c.sub false) |>.ge.trans ?_
  rw [Line.isoError_eq_sub] at near; linarith only [near, top, rank_le_tgt (φ.app (k • 𝐡))]

omit r in
theorem margin (small : ∀ y, 𝐡 - S.z y ∈ (X.self.all.rich h).nef) (far : k + s + o + d + 2 ≤ n) {q : ℕ} {δ : ℝ≥0} (q0 : 0 < q) (one : (2 * d + 1) * q * δ ≤ 1) (j) :
    q * 𝔤 (part S π Γ o n s j ((k + δ : ℝ) • 𝐡)) (part S π Γ o n s j ((k : ℝ) • 𝐡)) ≤ (d + 1) * (𝔤 (Γ ((k : ℝ) • 𝐡)) ⊥ + 𝔤 (Γ (((k + 1 : ℕ) : ℝ) • 𝐡)) ⊥) := by
  let R (x : ℝ) := (S.row n j (x • 𝐡 + s • 𝐡 + o • 𝐡)).comap π; have first := c.linear k q one; have d0 := d.cast_nonneg (α := ℝ)
  have nef {a : Deg h} (x : ℝ) (e : a = x • 𝐡) (p : 0 ≤ x) : a ∈ (X.self.all.rich h).nef := e ▸ (X.self.all.rich h).nef.smul_mem p (X.self.all.rich h).mem
  rify at far
  have short {i : ℕ} (l : i ≤ q) : (2 * d + 1) * (i * δ : ℝ) ≤ 1 ∧ (i * δ : ℝ) ≤ 1 :=
    have k : (2 * d + 1) * (i * δ : ℝ) ≤ 1 := (by grw [l, ← mul_assoc]; exact mod_cast one); ⟨k, (le_mul_of_one_le_left (by positivity) (by linarith)).trans k⟩
  have row (x : ℝ) (l : x ≤ k + 1) : part S π Γ o n s j (x • 𝐡) = Γ (x • 𝐡) ⊓ R x := by rw [part, S.sub_row n j (nef (n - x - s - o - d) (by module) (by linarith))]
  have keeps {x y g : ℝ} {z} (m : z ∈ secs X (g • h.1)) (e : x + g = y) : R x ≤ (R y).comap (A.y z) := fun v i => Set.mem_of_eq_of_mem (s := S.row n j _)
    (LinearMap.congr_fun (c.comm m) v) (S.lattice n j z (by rw [show y • 𝐡 + s • 𝐡 + o • 𝐡 - (x • 𝐡 + s • 𝐡 + o • 𝐡) = g • 𝐡 by rw [← e]; module]; exact m) _ i)
  have key (i : ℕ) (l : i ≤ q) : i * 𝔤 (Γ ((k : ℝ) • 𝐡) ⊓ R (k + δ)) (R k) ≤ (d + 1) * 𝔤 (Γ (((k + 1 : ℕ) : ℝ) • 𝐡) ⊓ R (k + i * δ)) ⊥ := by
    induction i with
    | zero => simp
    | succ i ih =>
    replace l := Nat.le_of_succ_le l
    let g : (convex P).Convex := ⟨(i * δ : ℝ) • h.1, Boxes.isConvex_smul h.2 _⟩; have mem e := scalars_mem g.2 (axis_mem (X := X) g e)
    have back {T v} {a b : Deg h} (each : ∀ e, π (A.y (axis X g e) v) ∈ Subquotient₃.sat S.u T a) (eq : b - (i * δ : ℝ) • 𝐡 = a) (room : b - 𝐡 ∈ (X.self.all.rich h).nef) :
        π v ∈ Subquotient₃.sat S.u T b := Subquotient₃.mem_sat.2 fun z m => by
      obtain ⟨w, inside, rfl⟩ := skoda g (Boxes.isConvex_add₂ (U := b.1 - h.1) room (Boxes.isConvex_smul h.2 _ (sub_nonneg.2 (short l).1))) (sections_mono₂ (le_of_eq (by simp only [g]; module)) m)
      simp only [fun e => ((axis X g e).2.comm (w e)).eq]
      rw [Subquotient₃.act_sum S.action _ fun e => mul_mem_sections₂ (inside e) (mem e), LinearMap.sum_apply]
      refine sum_mem fun e _ => ?_
      rw [S.action.mul (inside e) (mem e), Module.End.mul_apply, ← show π _ = S.u _ (π v) from LinearMap.congr_fun (c.comm (mem e)) v]
      exact Subquotient₃.mem_sat.1 (each e) _ (sections_mono₂ (le_of_eq (by rw [← eq]; change _ + (2 * d) • (i * δ : ℝ) • h.1 = b.1 - (i * δ : ℝ) • h.1; module)) (inside e))
    rw [Nat.cast_succ i (R := ℝ≥0∞), add_one_mul (i : ℝ≥0∞), add_comm, ← Gauge.add_of_le 𝔤 (inf_le_inf_left (Γ (((k + 1 : ℕ) : ℝ) • 𝐡)) (show R (k + i * δ) ≤ R (k + (i + 1 : ℕ) * δ) from
      fun v m => by simpa using keeps (y := k + (i + 1) * δ) (one_mem_secs_of_nonneg (smul_nonneg δ.coe_nonneg S.large.nonneg)) (by ring) m)) bot_le, mul_add]
    refine add_le_add ((Gauge.anti_right _ fun v m => ?_).trans ((Gauge.iInf_le_sum 𝔤 _ fun e => (R (k + i * δ)).comap (A.y (axis X g e))).trans
      ((sum_le_card_nsmul _ _ _ fun e _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul, Nat.cast_succ])))) (ih l)
    · rw [Submodule.mem_iInf] at m
      exact ⟨back (m · |>.1) (by module) (nef (n - k - s - o - 1) (by module) (by linarith)), (Submodule.mem_iInf _).2 fun y => back (fun e => (Submodule.mem_iInf _).1 (m e).2 y) (by module)
        ((congrArg (· ∈ (X.self.all.rich h).nef) (by module)).mp (add_mem (small y) (nef (a := (n - k - s - o - 2 : ℝ) • 𝐡) _ rfl (by linarith))))⟩
    rw [← Gauge.map_left, inf_comm (b := R (k + i * δ)), Gauge.inf_right, Gauge.eq_zero _ (inf_le_of_left_le inf_le_left), add_zero]
    exact Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (inf_le_inf (c.moves (mem e) ((add_smul (k : ℝ) _ h.1).ge.trans
      (smul_le_smul_of_nonneg_right (by simpa using (short l).2) S.large.nonneg))) (keeps (mem e) (by push_cast; ring))))
  rw [row _ (by simpa using (short q0).2), row k (by simp), mul_add]
  refine (mul_le_mul_right ((Gauge.inf_right ..).trans_le (add_le_add (Gauge.mono_left _ inf_le_left) (Gauge.mono_left _ ?_))) _).trans
    ((mul_add ..).trans_le (add_le_add first ((key q le_rfl).trans (mul_le_mul_right (Gauge.mono_left _ inf_le_left) _))))
  exact fun _ m => ⟨m.2, m.1.2⟩

end Covers

structure IsShift (T T' : Test (X.self.all.axes h)) (κ : ℝ) (s : ℕ) : Prop where
  old : T.IsPlain ∧ T.γ = 𝐡
  new : T'.IsPlain ∧ T'.γ = 𝐡
  same : T.ξ = T'.ξ
  value (χ : Deg h → ℝ) : ∑ a ∈ T'.t.support, T'.t a * χ (a + s • 𝐡) = κ * ∑ a ∈ T.t.support, T.t a * χ a

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_abs_sub_sub_mul_le (N₀ s : ℕ) : ∃ N : ℕ, ∃ C : ℝ≥0, ∀ {P V J J' : Type} [Divisors P] [Nonempty P] {X : Summit.Model P d} {h} {A : Native X} [AddCommGroup V] [Module A.R V]
    {S : Last V J X h ⟨A.R⟩} {π Γ o n N' K e L ℓ T T' η a a' v c₀} {κ : ℝ} {z : J' → _}, Covers S π Γ o n s N' e → IsNearlyRegularOnWindow (S.sheet o n).mod z K e L ℓ → HasApproximateTest (S.sheet o n).mod T o N₀ c₀ e v →
      N ≤ N' ∧ N ≤ K → e ≤ η → 0 ≤ c₀ → IsShift T T' κ (s + o) → T'.Has (A.action h).hom N (part S π Γ o n s true) η a → T'.Has (A.action h).hom N (part S π Γ o n s false) η a' →
        |a - a' - κ * v| ≤ C * (1 + |κ| * c₀) * η := by
  obtain ⟨N, back⟩ := Subquotient₃.exists_back d
  obtain ⟨⟨C, C0, back⟩, R, round⟩ := And.intro (back 0) (exists_thick d (N₀ + N + s))
  refine ⟨N₀ + N + s + R + d + 1, ⟨(C + 1) * (R + 2 * (d + 1)), by positivity⟩, fun {P V J J' _ _ X h A _ _ S π Γ o n N' K e L ℓ T T' η a a' v c₀ κ z} c r scores far le c0 t top bot => ?_⟩
  have suits := t.new.1.suits S.large t.new.2 ∅ A.R
  obtain ⟨⟨E, Z, u, w, thick, near⟩, φ, close⟩ := And.intro (round r t.old.1 (t.old.1.suits S.large t.old.2 ∅ A.R) far.2) c.exists_map
  have both : (e + R * e : ℝ) ≤ (R + 2 * (d + 1)) * η := by rw [← one_add_mul]; gcongr ?_ * ?_; exacts [by norm_cast; omega, le]
  have less := And.intro (le_of_add_le_of_nonneg_left both (by positivity)) (le_of_add_le_of_nonneg_right both e.2)
  have x := scores u w thick _ less.1 fun k m => by
    obtain ⟨_, l⟩ := near k (by rw [mem_Icc] at m; omega)
    rw [isoError_of_isIso, zero_add]; exact l.trans less.2
  have zero j : shift (c.sub j) (0 • (convex P).polar h) = c.sub j := by simp only [shift, zero_smul, add_zero]
  let twist := GrMod.twistF (X.self.all.deg h) (GenericFibreTheory.Rational.Spaces A.R) (s • (convex P).polar h)
  obtain ⟨i⟩ := Rate.Fast.rows_tw 0 (s • (convex P).polar h) E
  have y := back (l := stage X h ∅ A.R) (ε := (R + 2 * (d + 1)) * η) suits (c.isFinite true) c.sub_le (top.mono (by omega) le_rfl) (bot.mono (by omega) le_rfl)
    ((t.same ▸ thick).twist (X.self.all.rich h).toAmple (s • (convex P).polar h)) (by gcongr; simp) <| by
    rw [zero, zero]
    refine ⟨_, _, pullback.fst φ (twist.map u), pullback.snd _ _ ≫ twist.map w, i.hom, fun k m => ?_⟩
    obtain ⟨iso, l⟩ := near (k + s) (by rw [mem_Icc] at m; omega)
    have square := (IsPullback.of_hasPullback φ (twist.map u)).map (GrMod.eval _ _ (k • (convex P).polar h))
    rw [add_nsmul] at iso l
    exact ⟨(Lift.isoError_pullback square.flip.flip).trans ((@isoError_of_isIso _ _ _ _ _ _ _ iso).trans_le (by positivity)),
      (isoError_comp_le ..).trans ((add_le_add ((Lift.isoError_pullback square.flip).trans (close k (by rw [mem_Icc] at m; omega)))
        (le_of_add_le_of_nonneg_left l (Frame.irreg_nonneg ..))).trans both), (isoError_of_isIso (i.hom.app _)).trans_le (by positivity),
      Frame.irreg_tw.trans_le ((le_of_add_le_of_nonneg_right l (isoError_nonneg _)).trans less.2)⟩
  rw [show PartialClassEmbedding.value T'.t _ = κ * PartialClassEmbedding.value T.t ((Shear.tw _ _ (-(o • (convex P).polar h))).obj E) by
    simpa [PartialClassEmbedding.value, Axes.Large.chi, add_nsmul, add_assoc] using t.value fun g => E.obj.chi (g + -(o • (convex P).polar h))] at y
  grw [abs_sub_le _ (κ * PartialClassEmbedding.value T.t ((Shear.tw _ _ (-(o • (convex P).polar h))).obj E)), abs_sub_comm, y, ← mul_sub, abs_mul, x]
  exact (le_add_of_nonneg_right (show 0 ≤ (1 + C * |κ| * c₀) * ((R + 2 * (d + 1)) * η) by positivity)).trans_eq (by change _ = (C + 1) * (R + 2 * (d + 1)) * _ * (_ : ℝ); ring)

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_quotient (N N₀ s : ℕ) : ∃ N' : ℕ, ∃ C : ℝ≥0, ∀ {P V J J' : Type} [Divisors P] [Nonempty P] {X : Summit.Model P d} {h} {A : Native X} [AddCommGroup V] [Module A.R V]
    {S : Last V J X h ⟨A.R⟩} {π Γ o K e L T T' v c₀ κ} {m ζ : ℝ≥0} {q : ℕ} {z : J' → _}, letI n := o + (K + d + 2) + 1
      Covers S π Γ o n s N' e → IsNearlyRegularOnWindow (S.sheet o n).mod z K e L (fun _ => ζ) → HasApproximateTest (S.sheet o n).mod T o N₀ c₀ e v → N' + s ≤ K → 0 ≤ c₀ → IsShift T T' κ (3 * d + s + o) →
      (∀ y, (convex P).polar h - S.z y ∈ (X.self.all.rich h).nef) → (𝔤).Closed (S.T false) → (∀ y, 0 ≤ (z y).1) →
      𝔤 (Γ ((N + 1) • (convex P).polar h)) ⊥ ≤ m → 0 < q → m ≤ q * e →
        ∃ x, A.Quotient T' z N ((2 * d + 1) * q)⁻¹ m (C * e) (ζ + 2 * e) (part S π Γ o n s true) (part S π Γ o n s false) x ∧ |x - κ * v| ≤ C * (1 + |κ| * c₀) * e := by
  obtain ⟨M, C, score⟩ := exists_abs_sub_sub_mul_le d N₀ (3 * d + s)
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, a = 2 + 2 ^ (d + 1) * (d + 2) := ⟨_, rfl⟩
  obtain ⟨b, first, second, third, fourth⟩ := ((eventually_ge_atTop a).and ((eventually_ge_atTop (more d (N + M) * a)).and ((eventually_ge_atTop (C * (more d (N + M) * a))).and
    (eventually_ge_atTop (2 * (d + 1) : ℝ≥0))))).exists
  refine ⟨more d (N + M) + M + N + 1 + 3 * d, b, fun {P V J J' _ _ X h A _ _ S π Γ o K e L T T' v c₀ κ m ζ q z} c r scores far c0 t small closed up bound q0 many => ?_⟩
  have later := c.covers_shift le_rfl
  choose x has using fun j => (acts_of_plain t.new.1 (A.action h)).exists_has (b := N + M) (later.lattice j).keeps ((later.quotient_part_regular r (by omega) j).mono (by omega) (ha ▸ le_rfl : _ ≤ a * e))
  have size {k : ℕ} (l : k ≤ N + 1) : 𝔤 (Γ ((k : ℝ) • (convex P).polar h)) ⊥ ≤ m := by
    rw [Nat.cast_smul_eq_nsmul]; exact (Gauge.mono_left _ (c.mono (nsmul_le_nsmul_left S.large.nonneg l))).trans bound
  have tame j : A.Tame T' N ((2 * d + 1) * q)⁻¹ m (b * e) (part S π Γ o (o + (K + d + 2) + 1) s j) (x j) := by
    refine ⟨c.lattice j, (c.quotient_part_regular r far j).mono (by omega) (by rw [← ha]; gcongr), ?_, fun k i => ?_, (Gauge.mono_left _ inf_le_left).trans (size (by omega))⟩
    · convert (has j).mono le_self_add (show _ ≤ b * e by rw [← mul_assoc]; gcongr) using 2
      simp only [part, add_nsmul, add_assoc, ← Nat.cast_smul_eq_nsmul ℝ (3 * d), Nat.cast_mul, Nat.cast_ofNat]
    rw [mem_Icc] at i
    obtain ⟨δ, eq⟩ : ∃ δ : ℝ≥0, δ = ((2 * d + 1) * q : ℝ≥0)⁻¹ := ⟨_, rfl⟩
    have one : (2 * d + 1) * q * δ ≤ 1 := eq ▸ mul_inv_le_one
    rw [show ((2 * d + 1) * q : ℝ)⁻¹ = δ by simp [eq]]
    refine (ENNReal.mul_le_mul_iff_right (mod_cast q0.ne') (by simp)).1 ((c.margin small (by omega) q0 one j).trans ?_)
    grw [size (by omega), size (by omega), ← fourth, many]; push_cast; exact le_of_eq (by ring)
  refine ⟨x true - x false, ⟨⟨x false, (sub_add_cancel (x true) _).symm ▸ tame true, tame false⟩, c.sub_le, fun y D => inf_le_inf (c.mono (sub_le_self _ (up y)))
    (Submodule.comap_mono (annihilates_of_nearlyRegularOnWindow r closed (up y) (by abel))), fun k i => ?_⟩, ?_⟩
  · rw [mem_Icc] at i; rw [Nat.cast_smul_eq_nsmul]; exact (ENNReal.toReal_le_toReal ((c.isFinite true).ne_top _) ENNReal.coe_ne_top).1 (c.size_le r (by omega) (by omega))
  grw [score later r scores (by omega) (by rw [← mul_assoc]; exact le_mul_of_one_le_left' (one_le_mul (mod_cast Nat.one_le_of_lt Test.lt_more) (ha ▸ le_add_right one_le_two))) c0 t
    ((has true).mono le_add_self le_rfl) ((has false).mono le_add_self le_rfl), ← third]
  exact le_of_eq (by push_cast; ring)

end FormsAsCovers.Summit.Far.Second
