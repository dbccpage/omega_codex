import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.MatrixAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.JetDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂
open Lo (TriangularComponentFamily pull)
open Summands₂ (sm)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {n b : ℕ} {H H' : Subgroup (𝔾 p)}
  {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {α β B Λ : Type} [CommRing B] [CommRing Λ] [Algebra Λ B] (v : WildPrime D.K)

def tw (y : Mat n α) : Mat n α := if up v.1 then y else yᵀ
def opMul (g h : Dec v.1) : Dec v.1 := if up v.1 then g * h else h * g
def pl (g : Dec v.1) : Dec (base D v).1 := if up v.1 then pull v g else (pull v g)⁻¹
def nrm (P : Loc D.K n α) : TriangularComponentFamily D n α := fun v g => tw v (P.c v g).y
def Link (Y : TriangularComponentFamily D n α) : Prop := ∀ g, Y v g = Y _ (pl v g)

variable (Λ) in
structure Hom (t : Fin n → B) (Y : Dec v.1 → Mat n B) : Prop where
  one : Y 1 = 1
  mul : ∀ g h, Y (opMul v g h) = triangularAlgebraMul t (Y g) (Y h)
  cont : ∀ i k, IsCont Λ (Y · i k)

variable {v}
@[simp] theorem tw_tw (y : Mat n α) : tw v (tw v y) = y := by unfold tw; split <;> rfl
theorem tw_map (f : α → β) (y : Mat n α) : (tw v y).map f = tw v (y.map f) := by unfold tw; split <;> rfl
theorem placeTwist_subBlock {c k} (y : Mat n B) : tw v (sm c k y) = sm c k (tw v y) := by unfold tw; split <;> rfl

theorem hom_tw {t} {y : Dec v.1 → Mat n B} :
    Hom Λ v t (fun g => tw v (y g)) ↔ y 1 = 1 ∧ (∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)) ∧ ∀ i k, IsCont Λ (y · i k) := by
  refine Iff.trans ⟨fun h => And.intro h.1 (And.intro h.2 h.3), fun h => ⟨h.1, h.2.1, h.2.2⟩⟩ ?_
  by_cases u : up v.1
  · simp [tw, opMul, u]
  simp only [tw, opMul, if_neg u, ← orderMul_transpose, Matrix.transpose_inj]
  exact and_congr Matrix.transpose_eq_one (and_congr forall_comm forall_comm)

theorem Hom.pl {t} {Y : _ → Mat n B} (h : Hom Λ (base D v) t Y) : Hom Λ v t fun g => Y (pl v g) :=
  ⟨by simp [RealPair.pl, h.one], fun a b => by rw [← h.mul]; by_cases u : up v.1 <;> simp [RealPair.pl, opMul, u, Lo.up_base],
    fun i k => (h.cont i k).comp (Lo.pull_cont.if_const _ Lo.pull_cont.inv)⟩

theorem link_base (e : base D v = v) (Y : TriangularComponentFamily D n α) : Link v Y := fun g => by
  have u : up v.1 := by rw [← e]; exact Lo.up_base v
  rw [← Lo.par_base (y := Y) e g, Lo.par, pl, if_pos u, if_pos u]

variable {P : Loc D.K n B} {l : Empty → B}
theorem link_iff (h : Hom Λ _ P.t (nrm P (base D v))) (g) :
    (P.c v g).y = star D 0 P.t l (carry D v) (P.c _ (pull v g)).y ↔ nrm P v g = nrm P _ (pl v g) := by
  obtain ⟨one, mul, -⟩ := hom_tw.1 h
  by_cases u : up v.1
  · simp [star_of_mem ((Lo.carry_E v).2 u), nrm, tw, pl, u, Lo.up_base]
  rw [isAssociativeExponents_zero.star_eq (z := (P.c _ (pull v g)⁻¹).yᵀ) (mt (Lo.carry_E v).1 u) (by rw [dmul_zero_exp_eq_omul, ← orderMul_transpose, ← mul, inv_mul_cancel, one, Matrix.transpose_one]),
    ← Matrix.transpose_inj, Matrix.transpose_transpose]
  simp [nrm, tw, pl, u, Lo.up_base]

theorem hom_nrm (h : IsPlainLocalData 0 H Λ P l) (v) : Hom Λ v P.t (nrm P v) := hom_tw.2 ⟨h.c_one v, by simpa only [dmul_zero_exp_eq_omul] using h.c_mul v, h.c_cont v⟩
theorem link_nrm (h : IsPlainLocalData 0 H Λ P l) (m : carry D v ∈ H) : Link v (nrm P) := fun g => (link_iff (hom_nrm h _) g).1 (h.link v m g _ (Lo.pull_iff.1 rfl)).1

variable (b P) in
structure Tri : Prop where
  e : ∀ v g, (P.c v g).e = 0
  low : ∀ v g (i k : Fin (n + 1)), k ≤ i → (v ∈ DistinguishedWildPrimes D → k.1 < b ∨ b + 2 * D.b < i.1) → nrm P v g i k = if i = k then P.δ v g i else 0

theorem wt_none {i} (h : (RankInduction₂.blk D b).wt v i = none) (m : v ∈ DistinguishedWildPrimes D) : i < b ∨ b + 2 * D.b < i := by
  have : ¬ (v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + (2 * D.b + 1)) := fun a => by simp [RankInduction₂.blk, a] at h
  simp only [m, true_and] at this; omega

omit [Algebra Λ B] in
theorem Tri.eqn {P : Loc D.K n Λ} {f : Λ →+* B} (h : Tri b (P.map f)) {r} (e : BlockTri D b P r) : f r = 0 := by
  cases e with
  | tri v g i k o w =>
    have w (m) := w.imp (wt_none · m) (wt_none · m)
    by_cases u : up v.1 <;> simp [Out, u] at o
    · simpa [nrm, tw, u, o.ne'] using h.low v g i k o.le fun m => by have := w m; omega
    · simpa [nrm, tw, u, o.ne'] using h.low v g k i o.le fun m => by have := w m; omega
  | chr v g i w =>
    have := h.low v g i i le_rfl (wt_none w)
    rw [if_pos rfl, nrm, tw] at this
    rw [map_sub, sub_eq_zero]; split_ifs at this <;> exact this
  | tors v g j => exact congrFun (h.e v g) j

variable (C : Loc D.K n E.Λ)
variable (H) in
structure IsFlaggedDatum : Prop where
  pl : IsPlainLocalData 0 H E.Λ C Empty.elim
  w : C.w = 0
  low : ∀ v g i k, k ≤ i → nrm C v g i k = if i = k then C.δ v g i else 0

def unitParameter (j : Fin n) : E.κ := if C.t j = 0 then 1 else algebraMap _ _ (C.t j)
variable (R)
def sU : Fin n → R := fun j => algebraMap _ _ (unitParameter C j)
def sI : Fin n → R := fun j => algebraMap _ _ (unitParameter C j)⁻¹
variable {R}
theorem sU_mul_sI : sU R C * sI R C = 1 := funext fun j => by
  rw [Pi.mul_apply, sU, sI, ← map_mul, mul_inv_cancel₀ (by unfold unitParameter; split <;> simp [*]), map_one]; rfl
theorem toMat_sI_omul (t x y) : toMat (sI R C) (triangularAlgebraMul t x y) = triangularAlgebraMul (sU R C * t) (toMat (sI R C) x) (toMat (sI R C) y) := by
  rw [← toMat_mul, mul_left_comm, ← mul_assoc, sU_mul_sI, one_mul]

def near (w : R) (t : Fin n → R) (Y : TriangularComponentFamily D n R) : Loc D.K n R := ⟨⟨w, fun v g i => algebraMap _ _ (C.δ v g i)⟩, sU R C * t,
  fun v g => ⟨tw v (if v ∈ DistinguishedWildPrimes D then toMat (sI R C) (Y v g) else (nrm C v g).map (algebraMap _ _)), 0⟩⟩

variable {C} {w : R} {t : Fin n → R} {Y : TriangularComponentFamily D n R}
theorem nrm_near : nrm (near C w t Y) v = fun g => if v ∈ DistinguishedWildPrimes D then toMat (sI R C) (Y v g) else (nrm C v g).map (algebraMap _ _) := funext fun _ => tw_tw _

@[simp] theorem hom_const (f : R →ₐ[E.κ] R') (a : E.Λ) : f (algebraMap _ _ a) = algebraMap _ _ a := f.commutes _

theorem near_map (f : R →ₐ[E.κ] R') : (near C w t Y).map f = near C (f w) (f ∘ t) fun v g => (Y v g).map f := by
  refine Loc.ext rfl (funext₃ fun _ _ _ => hom_const f _) (funext fun j => by simp [near, sU]) (funext₂ fun v g =>
    El.ext ((tw_map _ _).trans (congrArg (tw v) ?_)) (funext fun _ => map_zero f))
  split
  exacts [(map_toMat _ f.toRingHom _).trans (congrArg (toMat · _) (funext fun _ => f.commutes _)), Matrix.ext fun _ _ => hom_const f _]

theorem block_c (P : Loc D.K n B) (v g) : (P.block D b).c v g = tw v.1 (toMat (blockParameter₂ b _ P.t) (sm b _ (nrm P v.1 g))) := by
  simp only [Loc.block, tw, nrm]; split <;> rfl

theorem block_near (le : b + 2 * D.b ≤ n) (h : blockParameter₂ b (2 * D.b) t = 1) :
    (near C w t Y).block D b = ⟨w, fun v g i => algebraMap _ _ (C.δ v g (sh b i)), fun v g => tw v.1 (sm b _ (Y v g))⟩ := by
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  simp only [block_c, nrm_near, if_pos v.2, Summands₂.toMat_sub le]
  rw [toMat_toMat, near, mul_right_comm, sU_mul_sI, one_mul, ← Summands₂.toMat_sub le, h, toMat_id]

namespace IsFlaggedDatum
variable (h : IsFlaggedDatum H C)
include h

theorem mono (le : H' ≤ H) : IsFlaggedDatum H' C := ⟨{ h.pl with link v m := h.pl.link v (le m) }, h.w, h.low⟩
theorem upper (f : E.Λ →+* B) (v g) : (nrm C v g).map f ∈ tri n B true := fun i k (o : k < i) => by simp [h.low v g i k o.le, o.ne']

theorem hom [Algebra E.Λ B] (v) (t : Fin n → B) : Hom E.Λ v t fun g => (nrm C v g).map (algebraMap _ _) :=
  have k := hom_nrm h.pl v
  have u (g) : nrm C v g ∈ tri n _ true := h.upper (.id _) v g
  ⟨by simp [k.one], fun a b => by rw [triangularAlgebraMul_eq_mul_of_triangular _ (h.upper _ v a) (h.upper _ v b), k.mul, triangularAlgebraMul_eq_mul_of_triangular _ (u a) (u b), Matrix.map_mul],
    fun i j => (k.cont i j).map (Algebra.linearMap E.Λ B)⟩

theorem isPlLoc (hom : ∀ v ∈ DistinguishedWildPrimes D, Hom E.Λ v t (Y v)) (link : ∀ v ∈ DistinguishedWildPrimes D, carry D v ∈ H → Link v Y) : IsPlainLocalData 0 H E.Λ (near C w t Y) Empty.elim := by
  have k (v) : Hom E.Λ v (near C w t Y).t (nrm (near C w t Y) v) := by
    by_cases m : v ∈ DistinguishedWildPrimes D <;> simp only [nrm_near, m, if_true, if_false]
    exacts [⟨by rw [(hom v m).one, toMat_one], fun _ _ => by rw [(hom v m).mul, toMat_sI_omul]; rfl, fun i j => ((hom v m).cont i j).map (.mulLeft _ _)⟩, h.hom v _]
  refine ⟨fun v a b i => by simp only [near, h.pl.δ_mul, map_mul], fun v i => (h.pl.δ_cont v i).map (Algebra.linearMap E.Λ R),
    fun v g i m => by simp only [near, h.pl.δ_tors v g i m, map_one], fun _ _ => rfl, fun v => (hom_tw.1 (k v)).1,
    fun v => by rw [dmul_zero_exp_eq_omul]; exact (hom_tw.1 (k v)).2.1, fun v => (hom_tw.1 (k v)).2.2, fun v m g a e => ⟨?_, by simp only [near, (h.pl.link v m g a e).2]⟩⟩
  obtain rfl := Lo.pull_iff.2 e
  rw [link_iff (k _)]; simp only [nrm_near, Lo.base_mem_VV_iff]
  split_ifs with u
  exacts [by rw [← link v u m], by rw [← link_nrm h.pl m]]

theorem const (ht : ∀ j, t j = if C.t j = 0 then 0 else 1) (hY : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, Y v g = (nrm C v g).map (algebraMap _ _)) :
    near C 0 t Y = C.map (algebraMap _ _) := by
  refine Loc.ext (by simp [near, h.w]) rfl (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ (by ext; simp [near, El.map, h.pl.c_e]))
  · by_cases z : C.t j = 0 <;> simp [near, ht, z, sU, unitParameter, ← IsScalarTower.algebraMap_apply]
  · simp only [near]; rw [ite_eq_right_iff.2 fun m => by rw [hY v m, toMat_upper _ (h.upper _ v g)], nrm, tw_map, tw_tw]; rfl

theorem tri (low : ∀ v ∈ DistinguishedWildPrimes D, ∀ g (i k : Fin (n + 1)), k ≤ i → k.1 < b ∨ b + 2 * D.b < i.1 → Y v g i k = algebraMap _ _ (nrm C v g i k)) : Tri b (near C w t Y) := by
  refine ⟨fun _ _ => rfl, fun v g i k l o => .trans (b := (nrm C v g).map (algebraMap _ _) i k) ?_ (by simp [h.low v g i k l, near, apply_ite (algebraMap E.Λ R)])⟩
  simp only [nrm_near]; split_ifs with m
  · rw [← toMat_upper (sI R C) (h.upper (algebraMap _ R) v g), toMat_apply, low v m g i k l (o m)]; rfl
  · rfl

theorem block (le : b + 2 * D.b ≤ n) (v g) : (C.block D b).c v g = tw v.1 (sm b _ (nrm C v.1 g)) := by
  rw [block_c, Summands₂.toMat_sub le, toMat_upper (y := nrm C v g) _ (h.upper (.id _) v g)]
end IsFlaggedDatum

end ArtinAllFields.EF.LocalAtP.RealPair
