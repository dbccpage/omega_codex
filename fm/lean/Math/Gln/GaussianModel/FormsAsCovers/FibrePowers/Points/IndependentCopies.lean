import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Density
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Shtuka Grand.Count
open GaussianFoundations.Laurent (Op Products)
open Grand.Volume (Exact)
open Grand.Variety (HasPoints)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {ι : Type} [Finite ι]

theorem exists_flatten {K F : Lin} [Tensor K] [Complete K] [Tensor F] {𝒰 : Ultrafilter ℕ} (σ : SitedFieldEmbedding F (FieldUltrapower 𝒰 K)) (𝒲 : Ultrafilter ℕ) :
    ∃ (𝒱 : Ultrafilter ℕ) (τ : SitedFieldEmbedding (FieldUltrapower 𝒲 F) (FieldUltrapower 𝒱 K)), ∀ {ι : Type} [Finite ι] {X : F.Sub ι} {Z}, σ X = udiag _ _ Z → τ (udiag _ _ X) = udiag _ _ Z := by
  have t : Tendsto Nat.unpair ((uiter 𝒲 fun _ => 𝒰).map fun p => p.1.pair p.2) (uiter 𝒲 fun _ => 𝒰) := by simpa [Function.comp_def] using! tendsto_id
  refine ⟨_, (FieldUltraproduct.reindex (fun _ => K) t).comp ((FieldUltraproduct.flatten 𝒲 (fun _ => 𝒰) fun _ _ => K).comp (σ.upow 𝒲)), fun {_ _ X Z} e => ?_⟩
  simp only [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.uprod_udiag, e]
  exact (congrArg _ (FieldUltraproduct.flatten_ultralimit fun _ _ => Z)).trans (FieldUltraproduct.reindex_ultralimit ..)

variable (L n) in
structure Ground where
  F : Lin
  [tensor : Tensor F]
  [complete : Complete F]
  const : SitedFieldEmbedding (Const L) F
  φ : Scaling const.range
  into : ∃ (𝒰 : Ultrafilter ℕ) (σ : SitedFieldEmbedding F (FieldUltrapower 𝒰 (Kbar L).lin)), ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), σ (const C) = udiag _ _ ((Kbar L).const C)
  one : SitedFieldEmbedding (Sht (matrices L) (base n)) F
  one_const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : one (Sht.const _ _ C) = const C
  one_flow {ι : Type} [Finite ι] (X : (Sht (matrices L) (base n)).Sub ι) (t : ℝ) : one ((Sht.scaling _ _).emb t X) = φ.emb t (one X)

attribute [instance] Ground.tensor Ground.complete

namespace Ground
variable (G : Ground L n)

abbrev consts : SubField G.F := G.const.range

instance exact : Exact G.consts := have ⟨𝒰, σ, e⟩ := G.into; Cover.exact_range _ (((Kbar L).incl.upow 𝒰).comp σ) (by simp [e])
instance : Products G.F := Exact.products G.consts
instance : HasPoints (Op G.consts.lin) (Op G.F) := have ⟨_, σ, e⟩ := G.into; (Kbar L).hasPoints_of_emb _ σ e

abbrev pow (𝒲 : Ultrafilter ℕ) : Ground L n where
  F := FieldUltrapower 𝒲 G.F
  const := (udiag 𝒲 G.F).comp G.const
  φ.emb t := (G.φ.emb t).upow 𝒲
  φ.emb_one X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp [G.φ.emb_one]
  φ.emb_mul p q X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp [G.φ.emb_mul p q]
  φ.emb_const := by rintro _ _ t _ ⟨C, -, rfl⟩; simp [G.φ.emb_const t (G.const.range_self C)]
  into := have ⟨_, σ, e⟩ := G.into; have ⟨𝒱, τ, h⟩ := exists_flatten σ 𝒲; ⟨𝒱, τ, fun C => h (e C)⟩
  one := (udiag 𝒲 G.F).comp G.one
  one_const := by simp [G.one_const]
  one_flow X t := by simp only [SitedFieldEmbedding.comp_apply, G.one_flow, SitedFieldEmbedding.uprod_udiag, ulim_const_eq_ultrapowerDiagonal]

variable [NeZero n]

structure Copy where
  emb : SitedFieldEmbedding (Sht (matrices L) n) G.F
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : emb (Sht.const _ _ C) = G.const C
  flow {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) (t : ℝ) : emb ((Sht.scaling _ _).emb t X) = G.φ.emb t (emb X)
  legs {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → emb (Sht.leg₁ L n Z) = G.one (Sht.leg₁ L (base n) Z) ∧ emb (Sht.leg₂ L n Z) = G.one (Sht.leg₂ L (base n) Z)

variable {G}

theorem Copy.mem (c : G.Copy) {X : Lin.Sub _ ι} : Sht.consts _ n X → G.consts (c.emb X) := by rintro ⟨C, -, rfl⟩; exact ⟨C, trivial, (c.const C).symm⟩

theorem Copy.onto (c : G.Copy) (C : Lin.Sub _ ι) : G.consts C → ∃ C₀, Sht.consts _ n C₀ ∧ c.emb C₀ = C := by rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, c.const C⟩

def Copy.lift (c : G.Copy) (𝒲) : (G.pow 𝒲).Copy := ⟨(udiag 𝒲 G.F).comp c.emb, by simp [c.const],
  fun X t => by simp only [SitedFieldEmbedding.comp_apply, c.flow, SitedFieldEmbedding.uprod_udiag, ulim_const_eq_ultrapowerDiagonal], fun z => by simp [c.legs z]⟩

variable (G) in
def generic (p : Dense L n) : (G.pow p.𝒲).Copy where
  emb := (G.one.upow p.𝒲).comp p.emb
  const := by simp [p.const, G.one_const]
  flow X t := by
    obtain ⟨Y, _, e⟩ := exists_ultralimit_eq (p.emb X)
    simp only [SitedFieldEmbedding.comp_apply, p.flow, ← e, ultrapower_ultralimit, G.one_flow]
  legs z := by simp [p.legs z]

def _root_.FormsAsCovers.Powers.Points.Dense.Above {B : Base} (p : Dense L n) (x : B.Point L n) : Prop :=
  ∀ Y : Lin.Sub _ Unit, ∃ Z, B.base L Z ∧ rk Z = rk Y ∧ ∀ X, rk (p.emb X ⊓ udiag p.𝒲 _ Y) ≤ rk (x.emb X ⊓ Z)

theorem above_le {B : Base} {x : B.Point L n} {p : Dense L n} (h : p.Above x)
    (X : Sys (Sht (matrices L) n)) (r : ℝ) : above (B.base L) (sysMap x.emb X) r ≤ above (udiag p.𝒲 G.F).range (sysMap (G.generic p).emb X) r := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  have := exc_nonneg N A
  gcongr ?_ / _ / _
  refine le_rawHull fun K mem => ?_
  obtain ⟨K, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 mem
  obtain ⟨⟨N', lim, en⟩, A', lim', ea⟩ := And.intro (exists_ultralimit_eq (p.emb N)) (exists_ultralimit_eq (p.emb A))
  obtain ⟨S, c, o, on, oa⟩ := Site.exists_large ((eventually_on K).and ((eventually_countable_forall.2 fun i => eventually_on (N' i)).and
    (eventually_countable_forall.2 fun i => eventually_on (A' i))))
  obtain ⟨Y, -, dom⟩ := Tuples.exists_dominates (W := Sᶜ) ((Sht.packings _ _).mono le_top) G.one o c
    (fun f => Set.not_countable_univ (Set.union_compl_self S ▸ c.union f.countable)) disjoint_compl_right
  obtain ⟨Y', base, rank, h⟩ := h Y
  have le {Z} {Z' : ℕ → _} (e : ulim p.𝒲 Z' = p.emb Z) (o : ∀ i, On S (Z' i)) :
      rk ((G.generic p).emb Z ⊓ udiag p.𝒲 G.F K) ≤ rk (x.emb Z ⊓ Y') := by
    refine le_trans ?_ (h Z)
    simp only [generic, SitedFieldEmbedding.comp_apply, ← e, ultrapower_ultralimit, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
    exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (tendsto_rk_ultralimit ..) fun i => by simpa only [inf_comm] using dom.le (C := Z' i) (by rw [compl_compl]; exact o i)
  refine (rawHull_le r.exp_nonneg base).trans ?_
  simp only [excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, rank, dom.rk_eq, inf_comm _ (x.emb A), inf_comm _ ((G.generic p).emb A)]
  linear_combination le en on + r.exp * le ea oa

variable (G) in
structure Power (u : ℕ) where
  top : Ground L n
  emb : SitedFieldEmbedding G.F top.F
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : emb (G.const C) = top.const C
  flow {ι : Type} [Finite ι] (X : G.F.Sub ι) (t : ℝ) : emb (G.φ.emb t X) = top.φ.emb t (emb X)
  one {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : emb (G.one X) = top.one X
  points : ∃ (𝒱 : Ultrafilter ℕ) (σ : SitedFieldEmbedding top.F (FieldUltrapower 𝒱 G.F)), ∀ {ι : Type} [Finite ι] (X : G.F.Sub ι), σ (emb X) = udiag _ _ X
  copy : Fin u → top.Copy

namespace Power
variable (P : G.Power u)

theorem onto (C : Lin.Sub _ ι) : P.top.consts C → ∃ C₀, G.consts C₀ ∧ P.emb C₀ = C := by rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, P.const C⟩

theorem consts_le : P.top.consts ≤ P.emb.range := fun _ _ C m => (SitedFieldEmbedding.range_apply _).2 ((P.onto C m).imp fun _ => And.right)

instance exact : Exact P.emb.range := ⟨Exact.packings.mono P.consts_le, Exact.exchanges.mono P.consts_le le_rfl⟩

instance : HasPoints (Op P.emb.range.lin) (Op P.top.F) := by
  obtain ⟨𝒱, σ, h⟩ := P.points
  let e := P.emb.codRestrict P.emb.range fun _ _ => P.emb.range_self
  refine Variety.hasPoints_of_emb ((e.upow 𝒱).comp σ) fun C => ?_
  obtain ⟨A, -, a⟩ := P.emb.range.incl_mem C
  obtain rfl : e A = C := P.emb.range.incl.isometry.injective ((SitedFieldEmbedding.incl_codRestrict ..).trans a)
  simp only [SitedFieldEmbedding.comp_apply, ← a, h, SitedFieldEmbedding.uprod_udiag, ulim_const_eq_ultrapowerDiagonal]

variable (G) in
abbrev zero : G.Power 0 := ⟨G, .id _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨hyperfilter ℕ, udiag _ _, fun _ => rfl⟩, Fin.elim0⟩

abbrev succ (p : Dense L n) : G.Power (u + 1) where
  top := P.top.pow p.𝒲
  emb := (udiag p.𝒲 P.top.F).comp P.emb
  const := by simp [P.const]
  flow := by simp [P.flow]
  one := by simp [P.one]
  points := have ⟨_, σ, e⟩ := P.points; have ⟨𝒱, τ, h⟩ := exists_flatten σ p.𝒲; ⟨𝒱, τ, fun X => h (e X)⟩
  copy := Fin.cons (P.top.generic p) (P.copy · |>.lift _)

def all (X : Sys (Sht (matrices L) n)) : Sys P.top.F := ∏ i, sysMap (P.copy i).emb X

theorem over_all {X} (o : X.Over (Sht.consts (matrices L) n) ⊤) : (P.all X).Over P.top.consts ⊤ := .prod fun i _ => over_emb (P.copy i).mem o

theorem all_succ (p X) : (P.succ p).all X = sysMap (udiag p.𝒲 P.top.F) (P.all X) * sysMap (P.top.generic p).emb X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [all, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_prod, sysMap_sys]; exact mul_comm ..

def Independent : Prop := ∃ V, Sht.IsTame V ∧ ∃ q > 1, letI X a := P.all ((Sht.scaling _ n).run V q a)
  Fast P.top.consts X ((2 + u * (2 * frank n - 2) - 1 / 2) * q.log) ∧ Fast P.emb.range X ((u * (2 * frank n - 2) - 1 / 2) * q.log)

end Power

variable (G)

def tower (p : Dense L n) : ∀ u, G.Power u
  | 0 => .zero G
  | u + 1 => (tower p u).succ p

theorem fast_tower {B : Base} {x : B.Point L n} {p : Dense L n} (h : p.Above x) {X : ℕ → Sys (Sht (matrices L) n)} {g e : ℝ} (o : ∀ a, (X a).Over (Sht.consts _ n) ⊤) (total : Fast (Sht.consts _ n) X g)
    (fibre : Fast (B.base L) (sysMap x.emb <| X ·) e) (u : ℕ) :
    letI P := G.tower p (u + 1); Fast P.top.consts (P.all <| X ·) (g + u * e) ∧ Fast P.emb.range (P.all <| X ·) (e + u * e) := by
  obtain ⟨η, z, b, big⟩ := fibre
  have fast (G : Ground L n) : Fast (udiag p.𝒲 G.F).range (sysMap (G.generic p).emb <| X ·) e := ⟨η, z, b, big.mono fun _ l => l.trans (above_le h ..)⟩
  induction u with
  | zero =>
    have eq a : ((Power.zero G).succ p).all (X a) = sysMap (G.generic p).emb (X a) := Fin.prod_univ_one _
    rw [tower, tower]
    simp only [eq, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨total.map (G.generic p).onto, fast G⟩
  | succ u ih =>
    rw [tower]
    generalize G.tower p (u + 1) = P at ih ⊢
    obtain ⟨a, b⟩ := ih
    have old a : (sysMap (udiag p.𝒲 P.top.F) (P.all (X a))).Over (P.succ p).top.consts ⊤ := over_emb (by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, rfl⟩) (P.over_all (o a))
    have new a := over_emb (P.top.generic p).mem (o a)
    have := (P.top.pow p.𝒲).exact
    have := (P.succ p).exact
    simp only [P.all_succ, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact ⟨Base.fast_mul (by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, rfl⟩) a (fast _) old new,
      Base.fast_mul (k := (P.succ p).emb.range) (by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, rfl⟩) b (fast _)
        (old · |>.mono (P.succ p).consts_le le_rfl) (new · |>.mono (P.succ p).consts_le le_rfl)⟩

theorem exists_point (𝓖 : Setting L n) (two : 2 ≤ frank n) (u : ℕ) : ∃ (B : Base) (x : B.Point L n), ∀ p : Dense L n, p.Above x → (G.tower p (u + 1)).Independent := by
  rify at two
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by norm_num) (u + 1)
  have := mul_nonneg u.cast_nonneg ε0.le
  obtain ⟨q, q1, V, v, h⟩ := ((eventually_gt_atTop 1).and (exists_run_ent 𝓖.isSharp (e := 2 * frank n - ε) (by simpa))).exists
  have ⟨e, lq⟩ := And.intro (Real.exp_log (one_pos.trans q1)) (Real.log_pos q1)
  obtain ⟨A, ne, tame, eq⟩ := id v
  obtain ⟨Y, -, gives⟩ := tame.1
  obtain ⟨B, -, x, fibre⟩ := Shtuka.exists_fast ne gives ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩ (Sht.finiteOnLegs tame)
    (e := (2 * frank n - 2 - 2 * ε) * q.log) (g := (2 * frank n - ε) * q.log) lq.le (mul_nonneg (by linarith) lq.le) (by linarith [mul_pos ε0 lq])
    fun a => by rw [e, eq]; linarith [h a]
  rw [e, eq] at fibre
  refine ⟨B, x, fun p above => ?_⟩
  obtain ⟨a, b⟩ := G.fast_tower above ((Sht.scaling _ _).over_run (Sht.IsTame.over v) q)
    (fast_of_ent (e' := 2 * frank n - 2 * ε) _ (Sht.IsTame.over v) q1 (by linarith) (by linarith) h) fibre u
  refine ⟨V, v, q, q1, a.mono ?_, b.mono ?_⟩ <;> push_cast <;> linarith only [mul_lt_mul_of_pos_right small lq]

theorem exists_independent (𝓖 : Setting L n) (two : 2 ≤ frank n) (u : ℕ) : ∃ P : G.Power (u + 1), P.Independent :=
  have ⟨_, x, h⟩ := G.exists_point 𝓖 two u
  have ⟨p, l⟩ := exists_dense x
  ⟨_, h p fun Y => ⟨_, base_rankOne Y, by simp, (l · Y)⟩⟩

end Ground
end FormsAsCovers.Powers.Points
