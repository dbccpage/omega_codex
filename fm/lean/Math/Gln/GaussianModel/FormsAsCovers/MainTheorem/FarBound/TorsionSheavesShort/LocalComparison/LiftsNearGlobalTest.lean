import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PencilApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Wall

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

variable {P R J : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [Fintype J] {d N l : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H}
  {Q : (Y.all.axes H).Mod R}

local notation "𝐀" => Y.all.rich H
local notation "𝐟" => Tests.Cox.form (Y.all.cox H)

def products (𝓛 : Set (FreeRing (Lift.Sym 𝐀))) (n : ℕ) : Set (FreeRing (Lift.Sym 𝐀)) := insert (.of .row) {y | ∃ (ι : Type) (_ : Fintype ι) (x : ι → _) (l : ι → List _),
  (∀ k, (l k).length = n ∧ ∀ a ∈ l k, a ∈ 𝓛) ∧ ∑ k, .of (.sec (x k)) * (l k).prod = y}

theorem isoError_comp {U : Spaces R} (f g : U ⟶ U) : isoError (f ≫ g) ≤ isoError f + isoError g := by simp only [isoError_eq]; linarith [rank_sylvester f g]

theorem isoError_power {U : Spaces R} (f : End U) : ∀ n : ℕ, isoError (f ^ n : End U) ≤ n * isoError f
  | 0 => (isoError_of_isIso (𝟙 U)).trans_le (by simp)
  | n + 1 => by rw [pow_succ]; exact (isoError_comp ..).trans (by grw [isoError_power f n]; push_cast; linarith)

namespace Fence
variable (γ : Fence J Y H)

def LiesOnAll (Q : (Y.all.axes H).Mod R) : Prop := Lies (γ.u γ.first - γ.t.1) Q ∧ ∀ j, Lies (γ.u j) Q

theorem on_of_kill (k : ∀ w ∈ γ.kill, Kills w (𝟙 Q.obj)) : γ.LiesOnAll Q := by
  refine ⟨(Far.Scales.lies_iff_nil (γ.eq ▸ γ.wall.2)).2 ?_, fun j => (γ.pencil j).choose_spec.lies (k _ (.inr ⟨j, rfl⟩))⟩
  have := k _ (.inl rfl)
  rw [← Nat.cast_smul_eq_nsmul ℝ, (Y.all.cox H).form_smul (g := γ.wall) (le_sup_right.trans γ.eq.ge)] at this
  rw [show (⟨(γ.u γ.first - γ.t) ⊔ 0, _⟩ : Deg H) = γ.wall from Subtype.ext γ.eq.symm]
  exact Lift.nil_iff_sec.2 ⟨γ.ν, (Category.id_comp _).symm.trans ((Lift.kills_iff (f := 𝟙 Q)).1 this)⟩

variable (N h) in
structure IsSmall (z : Frac 𝐀) : Prop where
  ample : IsAmple 𝐀 h
  nonneg : 0 ≤ h.1
  pos : 0 < N
  pencil : ∃ u x, z.IsPencil u x
  charts : ∀ c ∈ insert z.1 (Set.range (γ.q · |>.1)), Dom 𝐀 ((huge d)⁻¹ • h) c.u.g
  slope : h - (⌈huge d⌉₊ * γ.ν) • γ.t ∈ (𝐀).nef
  thin (p) : (N * gap d * (⌈huge d⌉₊ * γ.ν) : ℕ) * γ.t.1 p ≤ h.1 p

variable {γ} {z : Frac (Y.all.rich H)}

set_option maxHeartbeats 1600000 in
theorem IsSmall.exists_walled (k : γ.IsSmall N h z) (l : ℕ) (den num) : ∃ β : Walled 𝐀, (β.h = h ∧ β.N = N ∧ β.den = den ∧ β.num = num ∧ β.seen = {z.1}) ∧
    β.charts = insert z.1 (Set.range (γ.q · |>.1)) ∧ (β.far.U = ∅ ∧ β.far.nil = ∅ ∧ β.far.kill = γ.kill) ∧ β.far.h - (h + l • z.1.u.g) ∈ (𝐀).nef ∧
    β.e ∣ β.y * equation Y.all ((N : ℝ)⁻¹ • h) ∧ ∀ (V : Values) (Q : (Y.all.axes H).Mod V.R), γ.LiesOnAll Q → Lift.Inv β.walls Q := by
  classical
  obtain ⟨O, cO, out, wall⟩ := γ.exists_out
  have p := huge_pos (r := d); have nef := k.ample.nef
  obtain ⟨a, a0, small⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_id.atTop_mul_const (inv_pos.2 p)).eventually (k.ample.eventually O)))).exists
  have O0 : 0 ≤ O.1 := fun p => (le_max_right ..).trans (out p).ge
  have root := (Y.all.rich H).nef.smul_mem (inv_pos.2 a0).le cO
  obtain ⟨c, ec⟩ : ∃ c : Lift.Chart 𝐀, c.u = 𝐟 ((a : ℝ)⁻¹ • O) := by
    obtain ⟨s, deg, all⟩ := (Y.all.rich H).spans root
    obtain ⟨n, all⟩ := (tendsto_natCast_atTop_atTop.eventually all).exists
    exact ⟨⟨_, s, deg, fun i => ⟨n, all _ (Nat.cast_smul_eq_nsmul ℝ n (Y.all.axes H).h ▸ SetLike.pow_mem_graded n ((Y.all.axes H).mem i))⟩, root⟩, rfl⟩
  obtain ⟨𝒰, eU⟩ : ∃ 𝒰, 𝒰 = insert z.1 (Set.range (γ.q · |>.1)) := ⟨_, rfl⟩
  have pencil : ∀ c ∈ 𝒰, c.n = 2 ∧ 0 ≤ c.u.g.1 ∧ c.u = 𝐟 c.u.g := eU ▸ Set.forall_mem_insert.2 ⟨let ⟨_, _, h⟩ := k.pencil; ⟨h.two, h.is.1, h.is.2.1⟩,
    Set.forall_mem_range.2 fun j => let ⟨_, h⟩ := γ.pencil j; ⟨h.two, h.is.1, h.is.2.1⟩⟩
  have mem {c} (m : c ∈ 𝒰) (n : ℕ) := pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem Lift.Chart.u m)) n
  have slope := k.slope; have thin := k.thin
  have big : (γ.ν : ℝ) ≤ (huge d)⁻¹ * (⌈huge d⌉₊ * γ.ν : ℕ) := by grw [Nat.cast_mul, ← Nat.le_ceil, inv_mul_cancel_left₀ p.ne']
  generalize ⌈huge d⌉₊ * γ.ν = M at slope thin big
  obtain ⟨y, my, each⟩ : ∃ y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), ∀ c ∈ 𝒰, ∀ n ≤ l + M + N * gap d * M, ∃ w ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), c.u ^ n * w = y := by
    lift 𝒰 to Finset (Lift.Chart 𝐀) using eU ▸ (Set.finite_range _).insert _
    refine ⟨∏ c ∈ 𝒰, c.u ^ (l + M + N * gap d * M), prod_mem fun _ m => mem m _, fun c m n le => ⟨_, mul_mem (mem m (l + M + N * gap d * M - n))
      (prod_mem (t := 𝒰.erase c) fun _ m => mem (mem_of_mem_erase m) (l + M + N * gap d * M)), ?_⟩⟩
    rw [← mul_assoc, pow_mul_pow_sub _ le]; exact mul_prod_erase 𝒰 (fun c => c.u ^ _) m
  have form {y} (m : y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰)) : 0 ≤ y.g.1 ∧ y = 𝐟 y.g := by
    induction m using Submonoid.closure_induction with
    | mem _ m => obtain ⟨c, m, rfl⟩ := m; exact (pencil c m).2
    | one => exact ⟨le_rfl, by simpa using! ((Y.all.cox H).form_smul (g := 0) le_rfl 0).symm⟩
    | mul u v _ _ a b => exact ⟨add_nonneg a.1 b.1, (congrArg₂ _ a.2 b.2).trans ((Y.all.cox H).form_add (g := u.g) (g' := v.g) a.1 b.1).symm⟩
  replace each {c} (m : c ∈ insert z.1 (Set.range (γ.q · |>.1))) (n) (le : n ≤ l + M + N * gap d * M := by omega) : y.g - n • c.u.g ∈ (𝐀).nef ∧ (n • c.u.g).1 ≤ y.g := by
    obtain ⟨w, m, rfl⟩ := each c (eU.ge m) n le
    exact ⟨by simpa using Lift.nef_of_mem m, le_add_of_nonneg_right (form m).1⟩
  have ev : c.u ^ (M * a) = 𝐟 (M • O) := by
    rw [ec, ← (Y.all.cox H).form_smul (g := (a : ℝ)⁻¹ • O) (smul_nonneg (inv_pos.2 a0).le O0), Nat.cast_mul, mul_smul, smul_inv_smul₀ a0.ne', Nat.cast_smul_eq_nsmul]
  have more := add_mem (Lift.nef_of_mem my) (nsmul_mem cO M); have N0 : (0 : ℝ) < N := Nat.cast_pos.2 k.pos; have sum := add_nonneg k.nonneg (form my).1
  have dom {g w} (c : g ∈ (𝐀).nef) (x : Dom 𝐀 g w) (le : h + (y.g + M • O) - M • g ∈ (𝐀).nef) : Dom 𝐀 ((huge d)⁻¹ • (h + (y.g + M • O))) (γ.ν • w) :=
    (((x.smul γ.ν.cast_nonneg).of_le c big).add ((Dom.zero le).smul (inv_pos.2 p).le)).congr (by module) (by module)
  refine ⟨⟨h, 𝒰, {c}, y, 𝐟 (M • O), 𝐟 ((N : ℝ)⁻¹ • (h + y.g)), ⟨h + (y.g + M • O), ∅, ∅, γ.kill, ∅, k.ample.add more, Transport.Frame.moves .., ?_, nofun⟩, N, k.ample, my,
    .inr (mul_mem (Submonoid.closure_mono (Set.image_mono Set.subset_union_left) my) (ev ▸ pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem _ (.inr rfl))) _)), more, rfl, rfl,
    ?_, fun c m => ?_, k.pos, rfl, ?_, den, num, {z.1}, Set.singleton_subset_iff.2 (eU.ge (.inl rfl))⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, eU, ⟨rfl, rfl, rfl⟩, by convert add_mem (each (.inl rfl) l).1 (nsmul_mem cO M) using 1; dsimp only; abel, ?_, ?_⟩
  · rintro _ (⟨_, ⟨⟩, -⟩ | rfl | ⟨j, rfl⟩)
    · exact dom (add_mem γ.slope.1 cO) wall (by convert add_mem slope (Lift.nef_of_mem my) using 1; module)
    have n := (γ.q j).1.nef
    rw [Grand.GradedComplexes.pow_g, (γ.q j).1.deg]
    exact dom n ⟨add_mem n n, by simp⟩ (by convert add_mem (add_mem nef (nsmul_mem cO M)) (each (.inr ⟨j, rfl⟩) M).1 using 1; abel)
  · rintro u (m | (rfl : u = c))
    exacts [k.charts u (eU.le m), by simpa only [ec, id, mul_smul, inv_smul_smul₀ a0.ne'] using! small.smul (inv_pos.2 a0).le]
  · rw [(pencil c m).1]; exact le_trans (by norm_num) (Lift.le_huge (n := 0))
  · rw [← (Y.all.cox H).form_smul (g := M • O) (nsmul_nonneg O0 M)]
    refine form_dvd_form (smul_nonneg (gap d).cast_nonneg (nsmul_nonneg O0 M)) fun p => (le_inv_mul_iff₀ N0).2 ?_
    have le : O.1 p ≤ γ.t.1 p + (γ.q γ.first).1.u.g.1 p := by have : 0 ≤ γ.t.1 p := γ.slope.2 p; rw [out, γ.poles]; clear * - this; grind
    refine le_trans ?_ (add_le_add (thin p) ((each (.inr ⟨γ.first, rfl⟩) (N * gap d * M)).2 p))
    change N * (gap d * M • O.1 p) ≤ _ + (N * gap d * M) • (γ.q γ.first).1.u.g.1 p
    grw [nsmul_eq_mul, nsmul_eq_mul, le]; exact le_of_eq (by push_cast; ring)
  · have part : 0 ≤ ((N : ℝ)⁻¹ • h).1 := smul_nonneg (inv_pos.2 N0).le k.nonneg
    refine (form_dvd_form (g' := (N : ℝ)⁻¹ • h + y.g) (smul_nonneg (inv_pos.2 N0).le sum) fun p =>
      (mul_add ..).trans_le (add_le_add le_rfl (mul_le_of_le_one_left ((form my).1 p) N.cast_inv_le_one))).trans (dvd_of_eq ?_)
    rw [(Y.all.cox H).form_add (g := (N : ℝ)⁻¹ • h) (g' := y.g) part (form my).1, ← (form my).2, equation_eq part, mul_comm]
  intro V Q on u (e : u = c)
  refine (ObjectProperty.isIso_hom_iff _).1 (show Tests.Mods.Avoids _ Q.obj from ?_)
  rw [e, ec]; exact on.1.avoids (γ.eq ▸ γ.wall.2) (smul_nonneg (inv_pos.2 a0).le O0) fun p q =>
    mul_eq_zero_of_right _ ((out p).trans (max_eq_right (sub_nonpos.2 (sub_pos.1 q).le)))

variable (γ z h) (num : J → Frac (Y.all.rich H)) (den : Frac (Y.all.rich H))

structure Nears (w : ℝ) (T : ∀ V : Values, (Y.all.axes H).Mod V.R → ℝ) (p : Lift.Worlds.Part 𝐀) : Prop where
  eq : p.D.h = h
  close (V : Values) {Q} : p.D.Has Q → γ.LiesOnAll Q → |p.t V Q - T V Q| ≤ w * size h Q

structure Lands (n : ℕ) (m η : ℝ) (D : Lift.Support 𝐀) (Z : Ops (Lift.Sym 𝐀) (Spaces R)) : Prop where
  cleared : ∃ 𝒰 𝒩 Q, γ.Cleared 𝒰 𝒩 num den m η Z h Q ∧ insert z.1 D.charts ⊆ 𝒰 ∧ D.Has Q
  comm (a) : Z.e a ≫ Z.e (.frac den) = Z.e (.frac den) ≫ Z.e a
  tiny : n * isoError (Z.e (.frac den)) ≤ η

variable {γ z h num den} in
theorem Lands.mono {n m m' η η' D} {Z : Ops _ (Spaces R)} (k : γ.Lands h z num den n m η D Z) (a : m ≤ m') (b : η ≤ η') : γ.Lands h z num den n m' η' D Z :=
  let ⟨_, _, Q, q, has⟩ := k.cleared; let ⟨u, v⟩ := q.carries
  ⟨⟨_, _, Q, ⟨q.inv, q.nil, q.kill, (q.reg · · |>.trans b), q.small.imp (·.trans a) (·.trans a), q.ker.trans b, u.mono b, v⟩, has⟩, k.comm, k.tiny.trans b⟩

variable (N) in
structure Suffices (n : ℕ) (𝒰 : Set (Lift.Chart 𝐀)) (m η : ℝ) (Z : Ops (Lift.Sym 𝐀) (Spaces R)) (Q : (Y.all.axes H).Mod R) : Prop where
  inv : Lift.Inv 𝒰 Q
  kill : ∀ w ∈ γ.kill, Kills w (𝟙 Q.obj)
  reg : ∀ n ∈ Icc 1 (numbers d).N, irreg Q (n • h) ≤ η
  small : size h Q ≤ m ∧ len ((coh 0 Q).obj ((numbers d).b • h)) ≤ m
  ker : kerLen (coh 0 Q) ((numbers d).b • h) ((numbers d).b • h + (N : ℝ)⁻¹ • h) (Y.all.of ((N : ℝ)⁻¹ • h) 1) ≤ η
  carries : ∃ c : Carries (coh 0 Q) h η 𝒰 Z.e, (∀ j, Z.e (.frac (num j)) ≫ c.fst ≫ (coh 0 Q).act _ ((d + 1) • h + (γ.q j).1.u.g) (γ.q j).1.u.x =
    Z.e (.frac den) ≫ c.fst ≫ (coh 0 Q).act _ _ ((γ.q j).1.s (γ.q j).2).x) ∧
      ∃ x : Z ⟶ Z, x.f ≫ c.fst = Hall.act (Lift.Worlds.poly Z.e) (.of (.frac den) ^ n) ≫ c.fst ∧ isoError x.f ≤ η

variable (N) in
structure Ready (n : ℕ) (m η : ℝ) (D : Lift.Support 𝐀) (Z : Ops (Lift.Sym 𝐀) (Spaces R)) : Prop where
  cleared : ∃ 𝒰 Q, γ.Suffices N h num den n 𝒰 m η Z Q ∧ insert z.1 D.charts ⊆ 𝒰 ∧ D.Has Q
  comm (f) : Z.e (.frac f) ≫ Z.e (.frac den) = Z.e (.frac den) ≫ Z.e (.frac f)

omit [Algebra ℚ R] [NeZero d] in
variable {h} in
theorem _root_.FormsAsCovers.Summit.Far.Line.kerLen_part (M : GrMod (Y.all.deg H) (Spaces R)) {θ : ℝ} (pos : 0 ≤ h.1) (mem : θ ∈ Set.Icc 0 1) (a b) :
    kerLen M a (a + θ • h) (Y.all.of (θ • h) 1) ≤ kerLen M a b (Y.all.of h 1) := by
  have := rank_comp_le_left (M.act a (a + θ • h) (Y.all.of (θ • h) 1)) (M.act _ b (Y.all.of ((1 - θ) • h) 1))
  rw [M.act_comp (by rw [add_sub_cancel_left]; exact of_mem ..), ← of_mul (g := (1 - θ) • h) (g' := θ • h) (g'' := h) (Y.all.one (smul_nonneg (sub_nonneg.2 mem.2) pos))
    (Y.all.one (smul_nonneg mem.1 pos)) (by module), one_mul] at this
  exact sub_le_sub_left this _

open Lift.Worlds in
variable {γ z h num den} in
theorem Lands.exists_power {n m η D} {Z : Ops _ (Spaces R)} (k : γ.Lands h z num den n m η D Z) : ∃ x : Z ⟶ Z, x.f = Hall.act (poly Z.e) (.of (.frac den) ^ n) ∧ isoError x.f ≤ η :=
  ⟨⟨(End.of (Z.e (.frac den)) ^ n : End _), fun a => Commute.pow_left (a := End.of (Z.e (.frac den))) (b := Z.e a) (k.comm a) n⟩,
    ((map_pow (poly Z.e) ..).trans (congrArg (fun f : End Z.obj => f ^ n) (poly_of ..))).symm, (isoError_power (Z.e (.frac den)) _).trans k.tiny⟩

variable {γ z h num den} in
theorem Lands.ready {n m η D} {Z : Ops _ (Spaces R)} (k : γ.Lands h z num den n m η D Z) (pos : 0 ≤ h.1) : γ.Ready N h z num den n m η D Z :=
  let ⟨_, _, Q, q, has⟩ := k.cleared; let ⟨u, v⟩ := q.carries
  ⟨⟨_, Q, ⟨q.inv, q.kill, q.reg, q.small, (kerLen_part _ pos ⟨by simp, N.cast_inv_le_one⟩ ..).trans q.ker, u, v, k.exists_power.imp fun _ => .imp_left (· =≫ _)⟩, has⟩, fun _ => k.comm _⟩

def letters : Set (FreeRing (Lift.Sym 𝐀)) := insert (.of (.frac den)) (insert (.of (.frac z) * .of (.frac den)) (.range fun j => .of (.frac (num j))))

variable {γ z h}

set_option maxHeartbeats 1600000 in
open Lift.Worlds in
theorem IsSmall.exists_bonds (k : γ.IsSmall N h z) (l : ℕ) : ∃ n, ∀ ⦃τ : (Deg H → ℝ) →ₗ[ℝ] ℝ⦄ ⦃a α μ w m η : ℝ⦄,
    (∀ g, g - (h + l • z.1.u.g) ∈ (𝐀).nef → ∀ (V : Values) (Q : (Y.all.axes H).Mod V.R), γ.LiesOnAll Q → |τ (partAlongDirection Q).obj.chi| ≤ a * size g Q) →
    huge d * (|α| * a + |μ| * huge d) ≤ 1 → w ∈ Set.Icc 0 (huge d)⁻¹ → w * m ≤ η ∧ d * m ≤ N * η →
    letI T (V : Values) (Q : (Y.all.axes H).Mod V.R) := α * τ (partAlongDirection Q).obj.chi - μ * lean h Q
    ∀ ⦃p p'⦄ ⦃V V' : Values⦄ ⦃Z : Ops _ (Spaces V.R)⦄ ⦃Z' : Ops _ (Spaces V'.R)⦄, γ.Nears h w T p → γ.Nears h w T p' → γ.Ready N h z num den n m η p.D Z →
      γ.Ready N h z num den n m η p'.D Z' → Bonds (products (letters z num den) n) p.family p'.family η η Z Z' := by
  have name (f : Frac 𝐀) (m : f.1 ∈ insert z.1 (Set.range (γ.q · |>.1))) : ∃ a : FreeRing (Lift.Sym 𝐀), a = .of (.frac den) ∧ f.1.s f.2 = f.1.u ∨
      a = .of (.frac z) * .of (.frac den) ∧ f = z ∨ ∃ j, .of (.frac (num j)) = a ∧ f = γ.q j := by
    obtain ⟨_, i⟩ := f
    obtain (rfl : _ = z.1) | ⟨j, (rfl : (γ.q j).1 = _)⟩ := m
    · obtain rfl | e := k.pencil.choose_spec.choose_spec.same i; exacts [⟨_, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨_, .inl ⟨rfl, e⟩⟩]
    obtain rfl | e := (γ.pencil j).choose_spec.same i; exacts [⟨_, .inr (.inr ⟨j, rfl, rfl⟩)⟩, ⟨_, .inl ⟨rfl, e⟩⟩]
  choose! top name using name
  obtain ⟨β, ⟨rfl, rfl, below, rfl, seen⟩, charts, ⟨noU, noNil, kill⟩, deep, ⟨q, dvd⟩, walls⟩ := k.exists_walled l (.of (.frac den)) top
  refine ⟨β.length, fun τ a α μ w m η norm tiny small le p p' V V' Z Z' x x' y y' => ?_⟩
  have on {V : Values} {Q : (Y.all.axes H).Mod V.R} (k : β.far.Has Q) : γ.LiesOnAll Q :=
    γ.on_of_kill fun w m => (Lift.kills_iff (f := 𝟙 Q)).2 ((Category.id_comp _).trans (k.kill w (kill.ge m)))
  have holds {p} {V : Values} {Z : Ops _ (Spaces V.R)} (x : γ.Nears β.h w (fun _ Q => α * τ (partAlongDirection Q).obj.chi - μ * lean β.h Q) p) (y : γ.Ready β.N β.h z num den β.length m η p.D Z) :
      β.Holds η w p (fun _ Q => α * τ (partAlongDirection Q).obj.chi - μ * lean β.far.h Q) Z := by
    refine ⟨x.eq, fun V Q inv far c m => m.elim (fun m => ?_) (walls V Q (on far) c), fun V Q has inv far => ?_, ?_⟩
    · obtain rfl | ⟨j, rfl⟩ := charts.le m
      · exact inv _ (.inr (seen.ge rfl))
      obtain ⟨_, k⟩ := γ.pencil j; obtain ⟨g, e, -⟩ := k.zeros
      exact k.isIso ((on far).2 j) (e ▸ g.2) fun _ => le_of_lt
    · have row (n : ℕ) j : Q.obj.hl (n • β.far.h) j = Q.obj.hl (n • β.h) j := by
        have := Lift.Wider.isIso_of_flat inv β.flat n
        rw [β.eq, smul_add, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr (@asIso _ _ _ _ _ (isIso_act (X := Q) (y := ((β.y * β.v) ^ n).cen) (g := ((β.y * β.v) ^ n).g) _ j))).symm
      rw [show lean β.far.h Q = lean β.h Q by simp only [lean, Lift.charge, Large.chi, ← add_smul, row], x.eq]; exact x.close V has (on far)
    obtain ⟨𝒰, Q, c, sub, has⟩ := y.cleared
    have far : β.far.Has Q := has_of noU (β.none ▸ nofun) (kill ▸ c.kill) (noNil ▸ nofun)
    obtain ⟨carries, hidden, power⟩ := (x.eq ▸ c).carries
    refine ⟨Q, carries.near (Set.insert_subset_iff.1 sub).2 has (x.eq ▸ c.reg), ⟨fun f m => ?_, fun f m => ?_, below ▸ power,
      fun _ m => c.inv _ (sub (.inl (seen.le m))), fun f m => carries.frac f (sub (.inl (seen.le m)))⟩, far,
      (mul_le_mul_of_nonneg_left ((congrArg (size · Q) x.eq).trans_le c.small.1) small.1).trans le.1, (mul_le_mul_of_nonneg_left c.small.2 d.cast_nonneg).trans le.2, ?_⟩
    · obtain ⟨e, k⟩ | ⟨e, rfl⟩ | ⟨j, e, rfl⟩ := name f (charts.le m)
      · rw [e, k, below]
      · rw [e, below, ← Hall.act_comp, Category.assoc]; exact _ ≫= (poly_of .. =≫ _).trans (carries.frac _ (sub (.inl rfl)))
      rw [← e, below, poly_of, poly_of]; exact hidden j
    · have comm f : Commute (poly Z.e (.of (.frac den))) (poly Z.e (.of (.frac f))) := show Hall.act (poly Z.e) _ ≫ Hall.act (poly Z.e) _ = Hall.act (poly Z.e) _ ≫ Hall.act (poly Z.e) _ by
        simpa only [poly_of] using y.comm f
      change Commute (poly Z.e β.den) (poly Z.e _)
      obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨j, e, -⟩ := name f (charts.le m)
      exacts [by rw [below, e], by rw [below, e, map_mul]; exact (comm _).mul_right (comm _), by rw [below, ← e]; exact comm _]
    have inv : Lift.Inv β.charts Q := charts ▸ Set.forall_mem_insert.2 ⟨c.inv _ (sub (.inl rfl)), Set.forall_mem_range.2 fun j =>
      let ⟨_, k⟩ := γ.pencil j; let ⟨g, e, _⟩ := k.zeros; k.isIso ((on far).2 j) (e ▸ g.2) fun _ => le_of_lt⟩
    have := inv.isIso β.mem
    have : IsIso ((coh 0 Q).act ((numbers d).b • β.h + (β.N : ℝ)⁻¹ • β.h) ((numbers d).b • β.h + (β.N : ℝ)⁻¹ • β.h + β.y.g) β.y.x) := isIso_act (y := β.y.cen) (g := β.y.g) ..
    have ker := c.ker
    rw [kerLen, ← rank_comp_mono _ ((coh 0 Q).act _ ((numbers d).b • β.h + (β.N : ℝ)⁻¹ • β.h + β.y.g) β.y.x), GrMod.act_comp _ (by rw [add_sub_cancel_left]; exact of_mem ..),
      show β.y.x * Y.all.of ((β.N : ℝ)⁻¹ • β.h) 1 = q.x * β.e.x from congrArg Form.x (dvd.trans (mul_comm ..)), ← GrMod.act_comp _ (b := (numbers d).b • β.h + β.e.g) (by simpa using β.e.mem)] at ker
    exact (sub_le_iff_le_add'.1 ker).trans (add_le_add_left (rank_comp_le_left ..) _)
  have sub : β.polys ⊆ products (letters z num den) β.length := Set.insert_subset_insert fun _ ⟨ι, _, x, l, h, e⟩ => ⟨ι, _, x, l, fun k => (h k).imp_right fun h a m => by
    obtain rfl | ⟨f, i, rfl⟩ := h a m
    exacts [.inl below, (name f (charts.le i)).imp (·.1) (.imp (·.1) (.imp fun _ => (·.1)))], e⟩
  have test (V : Values) := β.far.isTest_tilt (R := V.R) (t := fun Q => τ (partAlongDirection Q).obj.chi) (fun _ _ _ e _ _ _ => Far.Scales.test_ext τ (Far.Scales.isExt_image_at_point e))
    (fun Q k => norm _ deep V Q (on k)) tiny
  have bonds := Walled.bonds test small (holds x y) (holds x' y')
  exact fun _ _ _ a b c d e => (bonds a b c d e).mono fun _ h _ _ _ k => h ⟨k.1, k.2, (k.3 · <| sub ·)⟩

end Fence
end FormsAsCovers.Summit.Far.Line
