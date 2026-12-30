import Gln.GaussianModel.FiniteCovers.Square.ChangeOfWidth
import Gln.GaussianModel.FiniteCovers.Probes.Jets

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {ι : Type} [Fintype ι] {A X : L.Sub Unit} {φ : Z → ℝ}
  {b : Bool} {w W : ℕ} {s x c v : ℝ} {R : Set Site} {e : L.Sub Unit → L.Sub Unit}

def lift (b : Bool) (w : ℕ) (A : L.Sub Unit) : L.Sub Unit := bif b then P.Γ w A else A

structure Value (b : Bool) (s : ℝ) (A : L.Sub Unit) : Prop where
  rat : P.Rat A
  off : On P.sitesᶜ A
  bdl : Bdl A
  nonneg : 0 ≤ s
  h0_le : b → h0 ⊥ A s ≤ s * rk A - ht A

def obey (b : Bool) (w : ℕ) (χ : ι → Z → ℝ) (A : ι → L.Sub Unit) : L.Sub Unit := glue .univ (fun i => P.K w (χ i)) fun i => lift P b w (A i)

def HasPenalisedSubbundle (c x v : ℝ) (A : L.Sub Unit) : Prop := ∃ X, Bdl X ∧ ht X + x * cork X + c * exc X A ≤ v

omit [Sheaves L] [Places L] in
theorem jetCorank_unit_eq_one_sub_rk (X : L.Sub Unit) : cork X = 1 - rk X := by simp [cork]

variable {P}

theorem HasPenalisedSubbundle.exists_rat (h : HasPenalisedSubbundle c x v A) (p : 0 ≤ c) (r : P.Rat A) :
    ∃ X, P.Rat X ∧ (∀ S, On S A → On S X) ∧ Bdl X ∧ ht X + x * cork X + c * exc X A ≤ v := by
  obtain ⟨X, b, h⟩ := h
  refine ⟨smoothing c A x, P.c.reg_le_alg (P.c.square.reg_smoothing (P.c.reg_of_alg r) c x), fun S o => on_smoothing o .., subbundle_smoothing .., ?_⟩
  have := le_hp b c A x
  rw [hp_eq, abs_of_nonneg p] at this
  rw [jetCorank_unit_eq_one_sub_rk] at h ⊢; linarith

theorem HasPenalisedSubbundle.tr (h : HasPenalisedSubbundle c x v A) (p : 0 ≤ c) (r : P.Rat A) (u : Z) : HasPenalisedSubbundle (Z.exp u * c) (Z.exp u * x) (Z.exp u * v) (P.c.tr u A) := by
  obtain ⟨X, a, -, b, h⟩ := h.exists_rat p r
  obtain ⟨b, e⟩ : Bdl (P.c.tr u X) ∧ ht (P.c.tr u X) = Z.exp u * ht X := P.c.square.ht_tr a b u
  refine ⟨_, b, ?_⟩
  rw [jetCorank_unit_eq_one_sub_rk] at h ⊢
  rw [e, P.c.rk_tr, PartialRankEmbedding.exc_apply_apply _ a r]; linarith [mul_le_mul_of_nonneg_left h (Z.exp_pos u).le]

theorem rat_lift (a : P.Rat A) : P.Rat (lift P b w A) := by cases b; exacts [a, P.rat_of_const (P.const_Γ ..)]
theorem bundle_lift (a : Bdl A) : Bdl (lift P b w A) := by cases b; exacts [a, (P.neutral_of_const (P.const_Γ ..)).1]
theorem on_lift (a : On R A) : On ((P.F w).sites ∪ R) (lift P b w A) := by cases b; exacts [On.inr a, (P.F w).on_Γ subset_union_left (On.inr a)]

omit [Fintype ι] in
theorem on_glue {A : ι → L.Sub Unit} (a : ∀ i, On R (A i)) (t : Finset ι) (χ : ι → Z → ℝ) :
    On ((P.F w).sites ∪ R) (glue t (fun i => P.K w (χ i)) fun i => lift P b w (A i)) :=
  Class.finsetInf _ fun i _ => Class.sup _ (on_lift (a i)) (On.inl ((P.F w).on_K _))

theorem rat_obey {A : ι → L.Sub Unit} (a : ∀ i, P.Rat (A i)) (χ) : P.Rat (obey P b w χ A) :=
  Class.finsetInf _ fun i _ => Class.sup _ (rat_lift (a i)) (P.rat_K _ _)

theorem map_lift (r : P.IsWidthChange W w x R e) (a : P.Rat A) (o : On R A) : e (lift P b W A ⊓ P.T W x) = lift P b w A ⊓ P.T w x := by
  cases b; exacts [r.map_T o le_rfl, r.map_Γ a o]

namespace Value
variable (a : Value P b s A) (n : 0 < w) (p : IsProfile φ)
include a n p

theorem mul_exc_lift_inf_eq (m : mass φ + s ≤ x) (l : x ≤ w) : w * exc (lift P b w A ⊓ P.T w x) (P.K w φ) = mass φ * rk A := by
  have μ : 0 ≤ mass φ := integral_nonneg p.nonneg
  have := a.nonneg
  rw [excess_eq_rank_sub_rank_inf₂]
  cases b
  · have i {Y} (o : On P.sites Y) : rk (A ⊓ Y) = rk A * rk Y := by
      rw [inf_comm, mul_comm]; exact Indep.rk_inf ⟨_, o, a.off⟩
    change w * (rk (A ⊓ _) - rk (A ⊓ _ ⊓ _)) = _
    have t := P.rk_T n l; have k := P.rk_K_T n p l
    rw [max_eq_left (by linarith)] at t k
    rw [inf_right_comm, inf_assoc, i (P.on_T ..), i (Class.inf _ (P.on_K ..) (P.on_T ..))]
    linear_combination rk A * (t - k)
  · have h {y} (l : s ≤ y) : h0 ⊥ A y = y * rk A - ht A := by linarith [h0_le_add' A l, a.h0_le rfl, le_h0_bot a.bdl le_rfl y]
    have t := (P.F w).rk_Γ_T A (P.le_width n l) (P.off w a.rat a.off)
    have k := (P.F w).rk_Γ_K A p (P.le_width n l) (P.off w a.rat a.off)
    rw [P.width n, h (by linarith)] at t k
    change w * (rk (P.Γ w A ⊓ _) - rk (P.Γ w A ⊓ _ ⊓ (P.F w).K φ)) = _
    rw [inf_right_comm]; linarith

theorem mul_exc_lift_eq (m : mass φ + s ≤ w) : w * exc (lift P b w A) (P.K w φ) = mass φ * rk A := by
  simpa only [P.T_width n, inf_top_eq] using a.mul_exc_lift_inf_eq n p m le_rfl

theorem sup_inf (m : mass φ + s ≤ x) (l : x ≤ w) : (lift P b w A ⊔ P.K w φ) ⊓ P.T w x = lift P b w A ⊓ P.T w x ⊔ P.K w φ ⊓ P.T w x := by
  have e := mul_left_cancel₀ (Nat.cast_ne_zero.2 n.ne') ((a.mul_exc_lift_inf_eq n p m l).trans (a.mul_exc_lift_eq n p (m.trans l)).symm)
  rw [← sup_inf_assoc_of_le _ inf_le_right, eq_of_le_of_rk_le (sup_le_sup_right inf_le_left _) (sub_left_inj.1 e).ge]

end Value

theorem exists_narrow {χ : ι → Z → ℝ} {A : ι → L.Sub Unit} (n : 0 < w) (l : w ≤ W) (a : ∀ i, Value P b s (A i)) (p : ∀ i, IsProfile (χ i))
    (m : ∀ i, mass (χ i) + s ≤ w) (x : Bdl X) (le : X ≤ P.T W w) :
    ∃ Y, Bdl Y ∧ w * ht Y = W * ht X ∧ w * rk Y = W * rk X ∧ w * exc Y (obey P b w χ A) = W * exc X (obey P b W χ A) ∧
      w * dist Y (obey P b w χ A) = W * dist X (obey P b W χ A ⊓ P.T W w) := by
  have N := n.trans_le l
  have l := (Nat.cast_le (α := ℝ)).2 l
  obtain ⟨R, d, c, o⟩ := On.exists_countable_family fun i => (a i).off
  obtain ⟨T, t, d', o'⟩ := exists_on_union ((P.F W).sites ∪ R) X
  obtain ⟨g, fix, new⟩ := exists_copy ((P.F W).countable.union c) t P.countable_sites d'
  obtain ⟨e, r⟩ := P.exists_isWidthChange (R := R ∪ g '' T) N n l le_rfl (c.union (t.image g)) (union_subset d new.subset_compl_left)
  have low {Y} (h : On ((P.F W).sites ∪ R) Y) : P.Below W w (R ∪ g '' T) (Y ⊓ P.T W w) :=
    ⟨inf_le_right, Class.inf _ (union_assoc .. ▸ On.inl h) (On.inl ((P.F W).on_T _))⟩
  have map (t : Finset ι) : e (glue t (fun i => P.K W (χ i)) (fun i => lift P b W (A i)) ⊓ P.T W w) =
      glue t (fun i => P.K w (χ i)) fun i => lift P b w (A i) := by
    induction t using Finset.cons_induction with
    | empty => simpa [glue, P.T_width n] using r.map_T (Class.top _) le_rfl
    | cons i t _ ih =>
      have v := on_lift (P := P) (w := W) (b := b) (o i)
      have k : On ((P.F W).sites ∪ R) (P.K W (χ i)) := On.inl ((P.F W).on_K _)
      have q := low (on_glue (b := b) o t χ)
      simp only [glue, Finset.inf_cons] at ih q ⊢
      rw [inf_inf_distrib_right, r.map_inf (low (Class.sup _ v k)) q, ih, (a i).sup_inf N (p i) (m i) l, r.map_sup (low v) (low k), r.map_K,
        map_lift r (a i).rat (On.inl (o i)), P.T_width n, inf_top_eq, inf_top_eq]
  have ob : On _ (obey P b W χ A) := on_glue o ..
  have ft : perm g (P.T W w) = P.T W w := On.fixed (On.inl ((P.F W).on_T _)) fix
  have y : P.Below W w (R ∪ g '' T) (perm g X) := ⟨ft ▸ (perm g).mono le, union_assoc .. ▸ On.copy o' fix⟩
  have h := r.bdl y (Invariant.bdl_perm g x)
  have map : e (obey P b W χ A ⊓ P.T W w) = obey P b w χ A := map _
  have r₁ := r.rk_eq y; have r₂ := r.rk_eq (low ob)
  have r₃ := r.rk_eq ⟨inf_le_of_left_le y.le, Class.inf _ y.on (low ob).on⟩
  have eq : X ⊓ (obey P b W χ A ⊓ P.T W w) = X ⊓ obey P b W χ A := by rw [← inf_assoc, inf_right_comm, inf_eq_left.2 le]
  rw [r.map_inf y (low ob), map, show perm g X ⊓ (obey P b W χ A ⊓ P.T W w) = perm g (X ⊓ obey P b W χ A) by
    rw [← eq, Hom.map_inf, Hom.map_inf, ft, On.fixed ob fix], Emb.rk_eq] at r₃
  rw [Emb.rk_eq] at r₁; rw [map] at r₂
  refine ⟨_, h.1, by rw [h.2, Invariant.ht_perm g x], r₁, ?_, ?_⟩
  · simp only [excess_eq_rank_sub_rank_inf₂]; linarith
  · simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, eq]; linarith

end FiniteCoverTheory.Cost.Exchange
