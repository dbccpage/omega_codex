import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.FractionsOnBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.KernelFlow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TameFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal
open Diagonal.Seeds (twice raise raise_mk twice_mk)
open Wild.Base (Fn ConstantUltraPower Pencils Receives)

variable {P₀ P P' ι I V E : Type} [Divisors P₀] [Divisors P] [Divisors P'] [AddCommGroup E] {e d d' : ℕ} {M : Summit.Model P₀ e} {X : Summit.Model P d} {X' : Summit.Model P' d'}

instance isHard_ultraPower {K α : Type} [Countable α] [OpField K] [RamanujanBound.IsHard (lin K)] (U : Ultrafilter α) : RamanujanBound.IsHard (lin (UltraPower K U)) :=
  .map (OpHom.toLin (UltraPower.diag (F := K) U)).toEmb

theorem isHard_over [RamanujanBound.IsHard (lin X.k)] (Y : X.Over) : RamanujanBound.IsHard (lin (ConstantUltraPower Y)) := .map (OpHom.toLin ((UltraPower.diag tripleUltrafilter).comp Y.change.j)).toEmb

variable (X E) in
structure Torus where
  x : AddChar E X.F
  ord : E →+ P → ℝ
  chart (φ : E) : ∃ n v, (X.chart n).x v = x φ ∧ (X.val n · v) = -ord φ

namespace Torus

variable (μ : Torus E X) (Y : X.Over) (φ : E)

def map {pull} (g : X.Hom X' pull) : Torus E X' where
  x := g.change.hom.toRingHom.toMonoidHom.compAddChar μ.x
  ord := g.isPull.linear.toAddMonoidHom.comp μ.ord
  chart φ := let ⟨n, v, a, b⟩ := μ.chart φ
    ⟨n, g.exp n v, ((g.maps n).x v).symm.trans (congrArg g.change.hom a), (g.val n v).trans ((congrArg pull b).trans (map_neg g.isPull.linear _))⟩

theorem fixed (g : 𝔖) : g • μ.x φ = μ.x φ := let ⟨n, v, a, _⟩ := μ.chart φ; a ▸ (X.chart n).smul_x g v

theorem unit : μ.ord φ ∈ units P := let ⟨n, v, _, b⟩ := μ.chart φ; neg_mem_iff.1 (b ▸ X.unit n v)

theorem isMonomial_ring : Lift.IsMonomial Y.all (μ.ord φ) (Transport.fixed Y (μ.x φ)) := by
  have central (φ) : Transport.fixed Y (μ.x φ) ∈ Subring.center Y.Ring := Subring.mem_center_iff.2 fun s => funext fun i =>
    (Apart.commute (.of_fixed fun g => by rw [← map_smul, ← map_smul, μ.fixed])).symm
  have mem (φ) : Transport.fixed Y (μ.x φ) ∈ Y.all.sec (-μ.ord φ) := let ⟨_, v, a, b⟩ := μ.chart φ; a ▸ b ▸ Transport.Twist.fixed_mem Y v
  exact ⟨central φ, mem φ, _, central (-φ), by simpa using mem (-φ), funext fun _ => by
    simp only [Pi.mul_apply, Transport.fixed, ← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, Pi.one_apply]⟩

def fn : AddChar E (Fn Y)ˣ :=
  AddChar.toMonoidHomEquiv.symm ((UltraPower.diag tripleUltrafilter).toRingHom.toMonoidHom.comp (Y.change.hom.toRingHom.toMonoidHom.comp μ.x.toMonoidHom)).toHomUnits

theorem val_fn : (μ.fn Y φ).1 = UltraPower.diag tripleUltrafilter (Y.change.hom (μ.x φ)) := rfl

theorem isMonomial : Wild.Base.IsMonomial Y (-μ.ord φ) (μ.fn Y φ) := by
  obtain ⟨n, v, a, b⟩ := μ.chart φ
  convert Wild.Base.isMonomial Y n v using 1
  exacts [b.symm, Units.ext congr(UltraPower.diag tripleUltrafilter (Y.change.hom $a)).symm]

end Torus

theorem exact_map {Ψ Φ J : Type} [OpField Ψ] [Ring Φ] [Fintype J] (j : Ψ →+* Φ) {A B : Matrix J J Ψ} {u : Ψ}
    (h : ∀ c : J → Ψ, (∀ i, ∑ k, A i k * c k = 0) → ∃ b : J → Ψ, ∀ i, ∑ k, B i k * b k = u * c i) (c : J → Φ) (z : ∀ i, ∑ k, j (A i k) * c k = 0) :
    ∃ b : J → Φ, ∀ i, ∑ k, j (B i k) * b k = j u * c i := by
  classical
  obtain ⟨R, e, -⟩ := Mx.regular A
  choose b k using fun l => h ((1 - R * A) · l) fun i => congrFun₂ (show A * (1 - R * A) = 0 by rw [mul_sub, mul_one, ← mul_assoc, e, sub_self]) i l
  have split : B * .of (fun i l => b l i) = Matrix.diagonal (fun _ => u) * (1 - R * A) := Matrix.ext fun i l => (k l i).trans (Matrix.diagonal_mul (fun _ => u) _ i l).symm
  replace split := congr((j.mapMatrix $split).mulVec c)
  simp only [map_mul, map_sub, map_one, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, show (j.mapMatrix A).mulVec c = 0 from funext z, Matrix.mulVec_zero,
    sub_zero] at split
  exact ⟨_, fun i => (congrFun split i).trans (by simp [Matrix.mulVec_diagonal])⟩

theorem isNearly_change (Y : M.Over) {ε D a} (h : M.self.IsNearly ε D (M.self.embed a)) : Y.IsNearly ε D (Y.embed (Y.change.hom a)) := by
  obtain ⟨τ, x, b, y, unit, small⟩ := h
  have fn (s) : Y.fn (PartialClassEmbedding.ground Y s) = twice Y.change.hom (M.self.fn s) := (UltraPower.map_mk ..).symm
  refine ⟨_, PartialClassEmbedding.ground_mem Y x, _, PartialClassEmbedding.ground_mem Y y, by rwa [fn, OpHom.rank_map], ?_⟩
  rwa [fn, fn, show Y.embed (Y.change.hom a) = twice Y.change.hom (M.self.embed a) from (twice_mk Y.change.hom fun _ => a).symm, ← map_mul, ← map_sub, OpHom.rank_map]

theorem receives_of_flow_over_base {L : Lin} [World L] [Arith L] {n} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {B : True.Fibred 𝓖 X ι} {Φ : B.Flows} {pull}
    {g : M.Hom X pull} (h : Φ.Footing g) : Receives (⟨X.k, X.F, g.change⟩ : M.Over) Φ.degrees (UltraPower.map tripleUltrafilter (emb B.Ω X.F)) := fun c => by
  let Y : M.Over := ⟨X.k, X.F, g.change⟩
  obtain ⟨j, m, e, eq, const, maps⟩ := h.maps
  have cube := Lower.isPolytope_cube B.box
  have convex := M.isConvex (n := m) (cube.comp e)
  refine ⟨c • ∑ i, (M.val m · (e (B.box i)))⁺, nsmul_mem (sum_mem fun i _ => AddSubmonoid.subset_closure ?_) c, fun s k => ?_⟩
  · exact ⟨_, ⟨_, Wild.Base.isMonomial Y m _⟩, rfl⟩
  obtain ⟨a, rfl, lim⟩ := True.Fibred.Flows.Reaches.exists_terms j convex (fun _ => Lower.cube_nonneg B.box _)
    (fun b => Halves.sections_systems (X := M) (m := m) (f := e) (A := B.chart) const maps (by simpa only [Rat.cast_natCast] using! cube.ratCast_smul b.cast_nonneg))
    (fun p => (h.flow p).imp fun φ => .imp_right fun k a => g.change.hom.injective (by rw [eq, Φ.emb_onSmall, ← k, eq])) k
  rw [UltraPower.map_mk]
  refine Wild.Base.sec_mono (Y := Y) (fun p => by simp [Lower.cube, Toric.seg, posPart_def]) <| (Wild.Base.mk_mem_sec (Y := Y) (Divisors.smul_mem c.cast_nonneg convex)).2 <|
    (Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε p => (Model.tendsto_systems.1 lim ε p).mono fun q k => ?_
  exact (congrArg (Y.IsNearly ε _ <| Y.embed ·) (eq (a q))).mp (isNearly_change Y (k.isNearly rfl))

variable [Module ℚ E] [Fintype I] [Fintype V] {B : Fibration X} {Λ : Degrees (UltraPower X.k tripleUltrafilter) (UltraPower B.Ω tripleUltrafilter)} {H : (Summit.convex P).Convex} {n : ℕ}

variable (B) in
def IsLinear (act : V → V → X.self.Fn →+ UltraPower B.Ω tripleUltrafilter) : Prop := ∀ x v w s, act v w (s * twice (emb B.Ω X.F) x) = act v w s * ev (raise x)

theorem Rows.IsTrue.isLinear {D : I → P → ℝ} {g : Deg H} {G : Rows B (Line.twists n D g)} {ρ} (h : G.IsTrue ρ) (k) :
    IsLinear B (Line.rayFrame (D := D) (Line.localFrame (Λ' := Λ) G k)).act := fun x v w s => by
  rw [Line.sumFrame_act, Line.sumFrame_act, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => h.mul_base ..

theorem IsLinear.flow {L : Lin} [World L] [Arith L] {n o} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {α : Type} [Fintype α] [Fintype ι] {turn : (α → _) → _} {c}
    {R : Seeded o ι 𝓖 X' X turn c} {t : ℚ} (p : 0 < t) {deg deg' : V → Deg H} {F : R.Φ₀.degrees.Frame fun v w => Line.sectionsOfDegree X H (deg' w - deg' v)}
    (h : IsLinear R.B₀.toFibration F.act) {Λ} (eq k) : IsLinear R.B₀.toFibration ((R.flow p).frame (Λ' := Λ) (deg := deg) F eq k).act := fun x v w s => by
  obtain ⟨y, a, b⟩ := R.exists_flowed p x
  rw [← b, ← map_ev]
  exact (R.flow p).mul_base F eq k (fun v w s => (congrArg (F.act v w <| s * ·) a).trans (h y v w s)) v w s

variable (B Λ) in
structure Upon (μ : Torus E M) (Ω : Submodule ℚ E) (pull : (P₀ → ℝ) → P → ℝ) extends M.Hom X pull where
  small : ∀ φ ∈ Ω, change.hom (μ.x φ) ∈ Set.range (emb B.Ω X.F)
  receives : Receives (⟨X.k, X.F, change⟩ : M.Over) Λ (UltraPower.map tripleUltrafilter (emb B.Ω X.F))

namespace Upon

variable {μ : Torus E M} {Ω : Submodule ℚ E} {pull : (P₀ → ℝ) → P → ℝ} (U : Upon B Λ μ Ω pull)

abbrev base : M.Over := ⟨X.k, X.F, U.change⟩

variable (π : Pencils U.base) {sec : V → V → AddSubgroup X.self.Fn} {F : Λ.Frame sec}

variable (F) in
def frame : π.degrees.Frame sec := π.frame U.receives F <| (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => ⟨.mk tripleUltrafilter a, by
  rw [emb_mk, emb_mk, UltraPower.map_mk]; exact congrArg _ (funext (B.tower <| a ·))⟩

@[simp] theorem frame_act (v w s) : (U.frame π F).act v w s = UltraPower.map tripleUltrafilter (emb B.Ω X.F) (F.act v w s) := rfl

theorem frame_ring : (U.frame π F).ring = F.ring.map (UltraPower.map tripleUltrafilter (emb B.Ω X.F)).toRingHom := rfl

def ray {deg : V → Deg H} {g} {F : Λ.Frame fun v w => Line.sectionsOfDegree X H (deg w - deg v)} (ρ : Line.Ray n deg g F) : Line.Ray n deg g (U.frame π F) := { ρ with
  left m u := let ⟨r, e⟩ := ρ.left m u; ⟨UltraPower.map tripleUltrafilter (emb B.Ω X.F) r, (map_mul ..).symm.trans (congrArg (UltraPower.map tripleUltrafilter (emb B.Ω X.F)) e)⟩
  lies _ _ s m := (UltraPower.map tripleUltrafilter (emb B.Ω X.F)).toNHom.lies (ρ.lies s m)
  exact l := exact_map (UltraPower.map tripleUltrafilter (emb B.Ω X.F)).toRingHom (ρ.exact l) }

variable (h : IsLinear B F.act)

include h in
theorem act_mul {φ} (m : φ ∈ Ω) (v w t) : (U.frame π F).act v w (t * X.self.embed (U.change.hom (μ.x φ))) = (U.frame π F).act v w t * (μ.fn U.base φ).1 := by
  obtain ⟨a, e⟩ := U.small φ m
  have := h (mk₂ fun _ => a) v w t
  rw [show twice (emb B.Ω X.F) (mk₂ fun _ => a) = X.self.embed (emb B.Ω X.F a) from twice_mk .., e, raise_mk] at this
  rw [frame_act, frame_act, this, map_mul, map_ev, UltraPower.map_mk]
  refine congrArg _ ((congrArg (ev <| UltraPower.diag tripleUltrafilter ·) e).trans (move_eq_self (S := ∅) _ ?_ nofun))
  exact ⟨∅, le_rfl, by simp, fun g _ => FormsAsCovers.Near.Lift.fixed_of_central (Subring.mem_center_iff.2 fun b => ((μ.isMonomial U.base φ).central b).symm) g⟩

variable [Nonempty P] [Fintype ι] [DecidableEq ι] (f : Line.Product ι X X')

omit [Nonempty P] in
theorem fixed_embed (φ) (g : 𝔖) : g • X.self.embed (U.change.hom (μ.x φ)) = X.self.embed (U.change.hom (μ.x φ)) := by rw [← map_smul, ← map_smul, μ.fixed]

theorem lower_x (φ) : f.lower (X'.self.fn (Transport.fixed X'.self (((μ.map U.toHom).map f.hom).x φ))) = X.self.embed (U.change.hom (μ.x φ)) :=
  .trans (congrArg f.lower ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))).symm) <|
    (f.lower_ultraPower_map_eq_ev (X.self.embed (U.change.hom (μ.x φ)))).trans (move_eq_self (S := ∅) _ ⟨∅, le_rfl, by simp, fun g _ => U.fixed_embed φ g⟩ nofun)

def scalarsOf {act : V → V → X.self.Fn →+ Fn U.base} (linear : ∀ φ ∈ Ω, ∀ v w t, act v w (t * X.self.embed (U.change.hom (μ.x φ))) = act v w t * (μ.fn U.base φ).1) :
    Line.Scalars f E act where
  χ := ⟨fun φ => ⟨μ.fn U.base φ, Submonoid.mem_center_iff.2 fun b => ((μ.isMonomial U.base φ).central b).symm⟩, Subtype.ext (by simp),
    fun _ _ => Subtype.ext (by simp [AddChar.map_add_eq_mul])⟩
  Ω := Ω
  ord := ((μ.map U.toHom).map f.hom).ord
  unit := Torus.unit _
  x φ := Transport.fixed X'.self (((μ.map U.toHom).map f.hom).x φ)
  one := funext fun _ => by simp [Transport.fixed]
  monomial φ := Torus.isMonomial_ring _ _ φ.1
  ratio φ v w t t' := by
    rw [U.lower_x f, mul_assoc, (Apart.commute (.of_fixed (U.fixed_embed φ))).eq, ← mul_assoc]
    exact (linear φ φ.2 ..).trans ((μ.isMonomial U.base φ).central _).symm

def scalars : Line.Scalars f E (U.frame π F).act := U.scalarsOf f fun _ => U.act_mul π h

@[simp] theorem scalars_χ (φ) : ((U.scalars π h f).χ φ).1 = μ.fn U.base φ := rfl
@[simp] theorem scalars_Ω : (U.scalars π h f).Ω = Ω := rfl
@[simp] theorem scalars_ord (φ) : (U.scalars π h f).ord φ = pull (μ.ord φ) ∘ f.fst := rfl

theorem hasOrders (φ) : IsConvex (-μ.ord φ) ∧ ((U.scalars π h f).χ φ).1 ∈ Wild.Base.sec U.base (-μ.ord φ) := ⟨(μ.isMonomial U.base φ).convex, (μ.isMonomial U.base φ).mem⟩

end Upon

end FormsAsCovers.Summit.Far
