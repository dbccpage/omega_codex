import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.ClosedLatticeFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.GlobalSimplicity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.LengthRescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.ReferenceModules

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Wide
open Grand.Limit (Divisors)
open Ser (C)
open Cone (Stage StableLatticeDatum steps)
open scoped NNReal FormsAsCovers.Summit.Far.Cone

variable {K F P B J I E α : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {S : Boxes.Surface K F P} {r N M k u : ℕ} {D₀ : S.Excess} {Q : Set Site} (b : Blocks Q) {A : Subring F}

theorem IsSlim.scale {Λ Θ : Degrees K F} {w η m t} {Y : Lat (Cone.degrees (Cone.coarse Λ w) Θ)} (h : IsSlim A η m b k u Y) (pos : 0 < t) : IsSlim A (t * η) (t * m) b k u (Y.scale t) :=
  ⟨mul_le_mul' le_rfl h.size, mul_le_mul' le_rfl h.narrow, mul_le_mul' le_rfl h.shift, fun J o m =>
    (congrArg (fun Z => t * length Y.V (Y.hi ⊓ Z) Y.lo) (Lat.span_scale (P := Y.move J) pos _)).trans_le (mul_le_mul' le_rfl (h.pure J o m))⟩

theorem eventually_of_tendsto_curry {l : Filter α} {n w : α → ℕ} {p : ℕ → ℕ → Prop} (late : Tendsto (fun i => (n i, w i)) l (atTop.curry atTop)) (h : ∀ᶠ n in atTop, ∀ᶠ w in atTop, p n w) :
    ∀ᶠ i in l, p (n i) (w i) := late.eventually (p := p.uncurry) h

theorem tendsto_steps : Tendsto steps atTop atTop :=
  (tendsto_pow_atTop four_ne_zero).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (Nat.tendsto_div_const_atTop (by simp)))

variable [Algebra ℚ F] {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' : ℕ} [NeZero d'] {X : Summit.Model P₁ d} {X' : Summit.Model P₂ d'}
  {f : Line.Product ι X X'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} {T : ℕ → Stage S r D₀} {fits : f.lines.Fits H H'} {a : ℕ → ℝ} {c top : ℝ≥0} {ε G size : ℝ}

variable (κ A N M fits a c ε) in
def IsGlobal (x : StableLatticeDatum (Lift.Sym (X'.self.all.rich H')) B J I E Q T) : Prop :=
  ∃ (π : Line.Pairing κ I E N M fits (T x.n).ρ.cross.degrees Q a c ε) (w 𝓓 v : _), π.low.ring = A ∧ π.top = x.L ∧ Lift.Worlds.ruleOf π.far w = x.R ∧
    π.IsGlobal ((T x.n).𝔠 ∩ Submonoid.center F) 𝓓 ∧ (∀ z ∈ 𝓓, z ∈ (T x.n).𝔠 ∧ z ∈ Submonoid.center F ∧ x.Y.hi ≤ x.Y.lo.comap (x.Y.φ (C z))) ∧
      steps x.n ^ 20 * v ≤ x.w ∧ Cone.Extends (T x.n).ρ.cross.degrees A x.L.ring (T x.n).𝔠 v

variable {l : Filter α} {Z : α → StableLatticeDatum (Lift.Sym (X'.self.all.rich H')) B J I E Q T}

variable (A l Z) in
def AreEventuallySlim : Prop := ∃ m : ℕ → ℝ≥0, ∀ k, ∀ η > 0, ∀ᶠ i in l, IsSlim A η (m (Z i).n) b k ((Z i).w / steps (Z i).n ^ 7) (Z i).Y

theorem eventually_simple (rounds : Line.HasRounds ι d d' M N G) (G0 : 0 ≤ G) (far : (Lift.numbers d').N < M ∧ M ≤ N) (big : 3 * (Fintype.card κ * Lift.huge d') ≤ top)
    (tame : ∀ n o, (T n).ρ.cross.degrees.IsTame (rings b A o)) (late : Tendsto (fun i => ((Z i).n, (Z i).w)) l (atTop.curry atTop)) (short : ∀ᶠ i in l, (Z i).Y.base.space.len ≤ size)
    (global : ∀ᶠ i in l, IsGlobal N M A κ fits a c (ε / 2 ^ (Z i).n) (Z i)) (slim : AreEventuallySlim b A l Z) (part k) {η : ℝ} (pos : 0 < η) : ∀ᶠ i in l,
      (∀ Y ∈ quotients (likes (Z i).Y), ((Z i).case.F.setup J b part).Simple (Z i).R η c top k Y) ∧
        ∀ x ∈ A ⊓ (Z i).L.ring, Line.IsGeneric ((Z i).Y.φ.comp C.toRingHom) ((Z i).Y.pair (Z i).case.F.isRing.tame) (Z i).Y.base.space.len η x := by
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos (max (Line.pencilLiftConstant κ d' M a * (8 * G + 2) * 30) 90)
  lift e to ℝ≥0 using e0.le
  rw [max_mul_of_nonneg _ _ e.coe_nonneg, max_lt_iff] at small
  obtain ⟨m, slim⟩ := slim
  have first : ∀ᶠ n in atTop, ∀ᶠ w in atTop, |ε| / 2 ^ n * size ≤ e ∧ 2 * (k + 1) ≤ steps n ∧
      ∃ δ : ℝ≥0, (δ ≤ 1 ∧ δ * m n ≤ e) ∧ ∀ o ∈ (Finset.range k).powerset.insertNone, ∃ c, Lat.Spans (T n).ρ.cross.degrees (rings b A o) δ c ∧ 2 * c * steps n ^ 7 ≤ w := by
    filter_upwards [(((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop |ε|).mul_const size).eventually_le_const ((zero_mul _).trans_lt e0),
      tendsto_steps.eventually_ge_atTop (2 * (k + 1))] with n x y
    have δ0 : 0 < min 1 (e / (m n + 1)) := lt_min one_pos (div_pos e0 (by positivity))
    exact ((eventually_all_finset _).2 fun o _ => (tame n o _ (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.coe_ne_zero.2 δ0.ne'))).elim fun c h =>
      (eventually_ge_atTop _).mono fun _ l => ⟨c, h, l⟩).mono fun _ h => ⟨x, y, _, ⟨inf_le_left, (mul_le_mul' inf_le_right le_self_add).trans (div_mul_cancel₀ e (by positivity : m n + 1 ≠ 0)).le⟩, h⟩
  filter_upwards [eventually_of_tendsto_curry late first, short, global, slim k e e0] with i ⟨error, many, δ, tiny, spans⟩ short global slim
  generalize Z i = x at *
  obtain ⟨n, w, L, arrow, R, Y, wild, keeps, comm, box, _, inside, bulk⟩ := x
  dsimp only [IsGlobal] at global
  obtain ⟨π, t, 𝓓, v, rfl, rfl, rfl, global, dead, narrow, wide⟩ := global
  dsimp only at error many spans short
  have each {W} (mem : W ∈ quotients (likes Y)) (o) (m : o ∈ (Finset.range k).powerset.insertNone) :
      Fills ((rings b π.low.ring o).map C.toRingHom) W (5 * e + 5 * e) ∧ W.Tight ((rings b π.top.ring o).map C.toRingHom) ↑(5 * e + 5 * e) := by
    obtain ⟨⟨W, like, _, z, rfl⟩, c, spans, le⟩ := And.intro mem (spans o m)
    have room : c + (k + 1) * v ≤ w / steps n ^ 7 := (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).2 <| by
      have : 2 * (k + 1) * steps n ^ 7 * v ≤ w := by grw [many, ← narrow, ← pow_succ']; gcongr <;> omega
      linarith only [this, le]
    exact ⟨(like.1 slim).fills m ((T n).twists w) spans tiny ⟨le_self_add.trans room, (Nat.div_le_self ..).trans w.le_succ⟩ z,
      (like.1 slim).tight m ((T n).twists w) spans tiny ⟨room, (Nat.div_le_self ..).trans w.le_succ⟩ wide
        (fun o => by rw [map_rings]; cases o; exacts [((T n).letters arrow w).letters.isRing.tame, ((((T n).letters arrow w).letters.setup J b part).rings _).tame]) z⟩
  refine ⟨fun W mem => (global.simple rounds G0 far ((T n).letters arrow w) t J b part ?_ (each mem) (fun z m => ⟨(dead z m).2.1, ?_⟩) big (by push_cast; linarith only [small.1])).1, fun x m => ?_⟩
  · have : 0 ≤ W.base.space.len := ENNReal.toReal_nonneg
    grw [le_abs_self ε, len_likes mem, short, error]; push_cast; linarith only [e0]
  · obtain ⟨W, like, _, y, rfl⟩ := mem
    exact (like.2.2 _ (central_map C (dead z m).2.1) (((T n).twists w).mem _ ⟨z, (dead z m).1, rfl⟩) (dead z m).2.2).trans (Submodule.comap_mono y.lo)
  obtain ⟨fills, tight⟩ := each mem_likes none (by simp)
  exact le_trans ((Line.isGood_of_tight (F := π.F') (s := {x}) (𝓒 := ∅) (𝓓 := ∅) ((T n).letters arrow w).letters.isRing.tame tight fills C.toRingHom
    C.rank_map (fun z m => ⟨z, π.top_eq.1.ge m, rfl⟩) (by rintro _ rfl; exact ⟨⟨_, m.2, rfl⟩, _, m.1, rfl⟩) nofun nofun).generic x rfl) (by push_cast; linarith only [small.2])

end FormsAsCovers.Summit.Far.End
