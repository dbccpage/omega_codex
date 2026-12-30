import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NullVectorImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.BlockRanks
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameMatrix

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near GenericFibreTheory.Rational
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span)

theorem exists_off {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) {A : Set Site} (c : A.Countable) (o : A ⊆ range odd) :
    ∃ g : 𝔖, (∀ s ∈ A, g s = s) ∧ Lies (range fun s => even (even s))ᶜ (spare g • x) := by
  obtain ⟨T, k, l⟩ := exists_lies x
  obtain ⟨g, fix, into⟩ := Rate.exists_into odd c (k.preimage even.injective)
  refine ⟨g, fix, (l.image _).mono ?_⟩
  rintro _ ⟨t, m, rfl⟩ ⟨s, e⟩
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
  · rw [TestsBoundedBy.spare_even] at e
    refine disjoint_halves.notMem_of_mem_left ⟨s, even.injective e⟩ ?_
    by_cases a : t ∈ A
    exacts [(fix t a).symm ▸ o a, (into ⟨t, ⟨m, a⟩, rfl⟩).1]
  exact disjoint_halves.notMem_of_mem_left ⟨_, e⟩ ⟨t, (TestsBoundedBy.spare_odd ..).symm⟩

theorem spare_fix {α : Type} [MulAction 𝔖 α] {x : α} (l : Lies (range odd) x) (g) : spare g • x = x := l.fixed (forall_mem_range.2 (TestsBoundedBy.spare_odd g))

section
variable {K α ι : Type} [OpField K] [Fintype α] [Fintype ι]

def extent (v : ι → α → K) : ℝ := (Rk (span Kᵐᵒᵖ (range v)) ⊥).toReal

theorem extent_eq (v : ι → α → K) : extent v = Mx.rk (.of fun i j => v j i) := by rw [extent, span_columns]; rfl

theorem extent_copy (γ : 𝔖) (v : ι → α → K) : extent (γ • v ·) = extent v := by
  simp only [extent_eq]; exact Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 K γ) (by simp) (.of fun i j => v j i)

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} (R : Matrices Y.all 𝕋.base.C n)
  {a b u : Deg H} {s : Y.Ring} {η ρ r : ℝ} (J : Site ↪ Site) (γ : 𝔖) {D : P → ℝ} {m : ℕ}

def mv : Y.Ring →+* Y.Ring := (moveHom J).compLeft ℕ

theorem fn_mv : Y.fn (mv J s) = move J (Y.fn s) :=
  .trans (congrArg _ (funext fun n => (map_move J (fun s : Y.Ring => s n) (fun _ _ => rfl) s).symm)) (map_move J Y.fn (fun _ _ => (UltraPower.smul_mk ..).symm) s)

theorem mv_mem (m : s ∈ Y.all.sec D) : mv J s ∈ Y.all.sec D :=
  let ⟨g, e⟩ := exists_move_on J (countable_range s); mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)

theorem mv_central (x : Subring.center Y.Ring) : mv J x.1 = x := funext fun n => by
  obtain ⟨g, e⟩ := exists_move_eq J (x.1 n)
  obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x.1 n) countable_empty nofun
  exact e.trans (u.mul_left_injective ((k 0).symm.trans (congrFun (Subring.mem_center_iff.1 x.2 fun _ => θ) n)))

def moved : Matrices Y.all 𝕋.base.C n := Matrices.map ⟨fun a b s => R.act a b (mv J s), fun p q => by rw [map_add, R.add (mv_mem J p) (mv_mem J q)],
  fun p q => by rw [map_mul, R.mul (mv_mem J p) (mv_mem J q)]⟩ (MulSemiringAction.toRingHom 𝔖 _ γ).toNonUnitalRingHom

theorem moved_mulVec (v) : (moved R J γ).act a b s *ᵥ (γ • v) = γ • (R.act a b (mv J s) *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (MulSemiringAction.toRingHom 𝔖 _ γ) (R.act a b (mv J s)) v i).symm

theorem rk_moved (b) : Mx.rk ((moved R J γ).act b b 1) = Mx.rk (R.act b b 1) :=
  (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (by simp) (R.act b b (mv J 1))).trans (by rw [map_one])

structure Shows (S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) : Prop where
  rk {a b : Deg H} {s} : s ∈ Y.all.sec ↑(b - a) → Mx.rk (R.act a b s) = RamanujanBound.rank (S.act a b (Y.all.of (b - a) s))
  scalars {α β : Type} [Fintype α] [Fintype β] {a b : Deg H} {x : α → β → Subring.center Y.Ring} : (∀ i j, (x i j).1 ∈ Y.all.sec ↑(b - a)) →
    blockMatrixRank (fun i j => mx (R.act a b (x i j))) = blockMatrixRank fun i j => S.act a b (Y.all.of (b - a) (x i j))

theorem rk_copy_le (m : s ∈ Y.all.sec ↑(b - a)) : Mx.rk (R.act a b (γ • s)) ≤ Mx.rk (R.act a b s) := by
  obtain ⟨θ, p, θ', q, -, e⟩ := Y.hasSwaps γ s
  have z {θ} (m : θ ∈ Y.all.sec 0) (a : Deg H) : θ ∈ Y.all.sec ↑(a - a) := by rwa [sub_self]
  grw [← e, ← R.mul (z q a) (Y.all.mul_mem_sub m (z p b)), ← R.mul m (z p b), Mx.rk_mul_le_left, Mx.rk_mul_le_right]

structure FillsBy (v : Fin m → Fin (n a) → 𝕋.base.C) (b : Deg H) (ρ r : ℝ) : Prop where
  odd (j) : Commutes R (v j)
  le {ι : Type} [Fintype ι] (s : ι → Y.Ring) (c : ι → 𝕋.base.C) : (∀ i, s i ∈ Y.all.sec ↑(b - a)) → 1 - ρ ≤ ‖∑ i, 𝕋.change.hom (Y.fn (s i)) * emb _ _ (c i)‖ →
    Mx.rk (R.act b b 1) ≤ extent (fun j => ∑ i, op (ev (c i)) • (R.act a b (s i) *ᵥ v j)) + r

def FillsOdd (a b : Deg H) (r : ℝ) : Prop := ∃ (m : _) (v : Fin m → Fin (n a) → _), Lies (range odd) v ∧ FillsBy R v b 0 r

variable {R} {S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)}

theorem Shows.moved (k : Shows R S) : Shows (moved R J γ) S where
  rk {a b s} m := (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (by simp) (R.act a b (mv J s))).trans <| by
    obtain ⟨g, e⟩ := exists_move_on J (countable_range s)
    rw [← k.rk m, show mv J s = g • s from funext fun n => e _ ⟨n, rfl⟩]
    exact (rk_copy_le R g m).antisymm (by simpa using rk_copy_le R g⁻¹ (Y.hasSwaps.copy g m))
  scalars {α β _ _ a b x} m := by
    rw [← k.scalars m, blockMatrixRank_eq_rk, blockMatrixRank_eq_rk]
    refine .trans (congrArg _ ?_) (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (by simp) _)
    exact Matrix.ext fun j i => congrArg (γ • R.act a b · j.2 i.2) (mv_central J _)

section
variable {J γ} (e : ∀ c : 𝕋.base.C, γ • ev (move J c) = ev c)
include e

theorem Commutes.moved {ξ} (o : Commutes R (h := a) ξ) : Commutes (moved R J γ) (γ • ξ) := fun c => by
  have k : mv J (Y.const c) = Y.const (move J c) := (funext fun n => (map_move J (fun s : Y.Ring => s n) (fun _ _ => rfl) _).symm).trans
    (map_move J Y.const (fun g x => funext fun n => map_smul (emb _ _) g (x n)) c).symm
  rw [moved_mulVec, k, o, map_move J (UltraPower.mk late) (fun _ _ => (UltraPower.smul_mk ..).symm), map_move J 𝕋.change.j (map_smul _)]
  ext; simp [e]

theorem FillsBy.moved {v : Fin m → Fin (n a) → _} (f : FillsBy R v b ρ r) : FillsBy (moved R J γ) (γ • v) b ρ r := ⟨fun j => (f.1 j).moved e, fun s c m l => by
  refine le_of_eq_of_le ?_ ((f.2 _ (move J <| c ·) (mv_mem J <| m ·) (l.trans_eq ?n)).trans_eq (congrArg (· + r) (.symm ?_)))
  case n =>
    rw [← norm_hom (moveHom J), map_sum]
    simp only [fn_mv, map_move J _ (map_smul 𝕋.change.hom), map_move J _ (map_smul (emb 𝕋.base.C 𝕋.base.Fn)), map_mul]; rfl
  · exact rk_moved ..
  · refine .trans (congrArg _ (funext fun j => ?_)) (extent_copy γ _)
    simp only [Pi.smul_apply, moved_mulVec]; ext; simp [Finset.smul_sum, e]⟩

end

theorem spare_undo {K : Type} [OpField K] (g : 𝔖) (c : K) : spare g • ev (move g⁻¹.toEmbedding c) = ev c :=
  (congrArg _ (move_move' ..)).trans (smul_move (by simp) c)

theorem FillsOdd.moved (g : 𝔖) : FillsOdd R a b r → FillsOdd (moved R g⁻¹.toEmbedding (spare g)) a b r :=
  fun ⟨_, v, o, f⟩ => ⟨_, v, o, spare_fix o g ▸ f.moved (spare_undo g)⟩

theorem Shows.exists_odd (h : Shows R S) {ι : Type} [Finite ι] {a b : ι → Deg H} {r : ι → ℝ} (f : ∀ i, ∃ (m : _) (v : Fin m → Fin (n (a i)) → _), FillsBy R v (b i) 0 (r i)) :
    ∃ R : Matrices Y.all 𝕋.base.C n, Shows R S ∧ ∀ i, FillsOdd R (a i) (b i) (r i) := by
  choose m v f using f
  obtain ⟨g, -, l⟩ := exists_off (fun p : Σ i, Fin (m i) × Fin (n (a i)) => v p.1 p.2.1 p.2.2) countable_empty (empty_subset _)
  obtain ⟨γ, site, -, all⟩ := FormsAsCovers.Blur.ModuleRanks.Models.exists_regroup
  refine ⟨_, h.moved (even.trans g⁻¹.toEmbedding) (γ * spare g), fun i => ⟨_, _, ?_, (f i).moved fun c => ?_⟩⟩
  · refine lies_pi.2 fun j => lies_pi.2 fun k => ?_
    rw [mul_smul]
    refine ((l.apply ⟨i, j, k⟩).image γ).mono (forall_mem_image.2 fun t o => (TestsBoundedBy.even_or_odd _).resolve_left fun ⟨s, e⟩ => o ⟨s, γ.injective ?_⟩)
    exact (site s).trans e
  rw [← move_move', mul_smul, spare_undo]; exact (all c).1

theorem FillsBy.complete {v : Fin m → Fin (n a) → _} (f : FillsBy R v b 0 r) (o : Lies (range TestsBoundedBy.odd) v) (convex : IsConvex (b - a).1) :
    FillsBy R v b ρ (r + ρ * Mx.rk (R.act a a 1)) := ⟨f.1, fun {ι} _ s c m l => by
  obtain ⟨z, mz, uz⟩ := Y.exists_central convex
  obtain ⟨w, e⟩ := (uz.map Y.fn).map 𝕋.change.hom
  generalize hx : ∑ i, 𝕋.change.hom (Y.fn (s i)) * emb _ _ (c i) = x at l
  obtain ⟨t, (ht : 𝕋.base.fn t = _)⟩ := UltraPower.mk_surjective late (w⁻¹.1 * x)
  obtain ⟨k, small, unit⟩ := Free.exists_unit t
  replace unit := w.isUnit.mul (unit.map 𝕋.base.fn)
  rw [map_add, fn_const, ht, mul_add, w.mul_inv_cancel_left, add_comm, e] at unit
  rw [ht, rank_unit_mul w⁻¹.isUnit] at small
  generalize UltraPower.mk late k = k at *
  refine (f.2 (Option.elim · z.1 s) (Option.elim · k c) (Option.forall.2 ⟨mz, m⟩) (by simpa [hx] using (isUnit_iff_rank.1 unit).ge)).trans ?_
  let V : Matrix _ _ _ := .of fun i j => v j i
  have fix : R.act a a 1 * V = V := by ext i j; simpa using! congrFun (f.1 j 1) i
  have few : Mx.rk (R.act a b z * ev k • V) ≤ ρ * Mx.rk (R.act a a 1) := by
    grw [Mx.rk_mul_le_right, Mx.rk_smul (a := V) ((lies_ev k).apart (lies_pi.2 fun i => lies_pi.2 fun j => (o.apply j).apply i) disjoint_halves), rkOf_field, norm_hom ev]
    exact mul_le_mul (by linarith) (fix ▸ Mx.rk_mul_le_left ..) (Mx.rk_nonneg _) (by linarith [norm_nonneg k])
  grw [add_comm r, ← add_assoc, ← few, extent_eq, extent_eq, ← Mx.rk_add_le]
  refine le_of_eq (congrArg (Mx.rk · + r) (Matrix.ext fun i j => ?_))
  simp [V, add_comm, mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, fun i => ((lies_ev k).apart ((o.apply j).apply i) disjoint_halves).commute.eq]⟩

end FormsAsCovers.Summit.Far.Tame
