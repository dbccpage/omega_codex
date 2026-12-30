import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Smoothing

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Real Isolation
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {b : ℕ} {y : GaussianFoundations.Flag α}

theorem exists_barFun (b : ℕ) (x) : ∃ k : ℕ, k ≤ 2 * b ^ 9 ∧ barFun b x = toleranceBound b * k - b :=
  ⟨_, (Finset.card_le_univ {i | threshold b i ≤ x}).trans_eq (by simp), by simp [barFun]⟩

theorem finite_barFun (b) : (range (barFun b)).Finite :=
  ((finite_Iic (2 * b ^ 9)).image fun k : ℕ => toleranceBound b * k - b).subset <| range_subset_iff.2 fun x => (exists_barFun b x).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem barFun_barFun (b x) : barFun b (barFun b x) = barFun b x := by
  obtain ⟨k, l, e⟩ := exists_barFun b x
  rcases b.eq_zero_or_pos with rfl | p
  · simp [barFun, toleranceBound]
  have : (b : ℝ) ^ 8 * (toleranceBound b * k) = k := by unfold toleranceBound; field_simp
  have l : (k : ℝ) ≤ 2 * b ^ 9 := mod_cast l
  rw [e, barFun_eq, sub_add_cancel, this]; norm_num [l]

theorem rounded_bar (b) (y : GaussianFoundations.Flag α) : (bar b y).LawSupportedIn (range (barFun b)) :=
  lawSupportedIn_comp _ _ (finite_barFun b).measurableSet mem_range_self

theorem few_of_lawSupportedIn_range_barFun (h : y.LawSupportedIn (range (barFun b))) : y.HasFiniteBoundedLaw b :=
  ⟨b.cast_nonneg, ⟨_, finite_barFun b, h⟩, h.mono (range_subset_iff.2 (barFun_mem b))⟩

theorem bar_few (b : ℕ) (y : GaussianFoundations.Flag α) : (bar b y).HasFiniteBoundedLaw b := few_of_lawSupportedIn_range_barFun (rounded_bar b y)

variable (α) in
theorem bar_smul_step (b) {ρ : ℝ} (p : 0 ≤ ρ) (t) :
    (∃ X ∈ ({⊥, ⊤} : Set α), ∀ y, bar b (ρ • y) t = X) ∨ ∃ s, ∀ y : GaussianFoundations.Flag α, bar b (ρ • y) t = y s := by
  rcases bar_step (α := α) b t with h | h | ⟨s, h⟩
  · exact .inl ⟨⊥, by simp, fun _ => h _⟩
  · exact .inl ⟨⊤, by simp, fun _ => h _⟩
  rcases p.eq_or_lt with rfl | p
  · exact .inl ⟨const 0 s, by rw [const_apply]; split <;> simp, fun _ => by rw [h, Flag.zero_smul]; rfl⟩
  · exact .inr ⟨_, fun _ => by rw [h, Flag.smul_apply _ p]⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {σ σ' H H' ε : ℝ} {A : L.SubspaceFlag} {X : L.Sub Unit} {u : Z}

theorem sloped_const (c : P.ConstW X) (p : 0 < σ) : P.Sloped σ X :=
  smooth_neutral p (P.neutral_of_const c.1) ▸ sloped_smooth p (P.rat_of_const c.1) c.2

theorem sloped_tr (h : P.Sloped σ X) (u) : P.Sloped (Z.exp u * σ) (P.c.tr u X) := by
  have b := P.c.bundle_translate_and_height h.rat h.bdl u
  refine ⟨P.c.alg_tr u h.rat, P.c.on_tr u h.off, b.1, ?_⟩
  have a : h0 ⊥ (P.c.tr u X) _ = _ := P.c.square.h0_tr h.rat u σ
  have := h0_sub_h1 ⊥ (P.c.tr u X) (Z.exp u * σ)
  rw [a, h0_sloped h le_rfl, b.2, P.c.rk_tr, rk_bot, ht_bot] at this; linarith

variable (P) in
def trFlag (u : Z) (A : L.SubspaceFlag) : L.SubspaceFlag := A.through (P.c.tr u ·)

theorem trFlag_apply {b} (f : A.HasFiniteBoundedLaw b) (r : A.In (P.Rat ·)) (t) : trFlag P u A t = P.c.tr u (A t) :=
  f.through_apply (f := (P.c.tr u ·)) (fun s t l => (P.c.tr u).mono (r t) (r s) (A.antitone l)) (by simp) (by simp) t

theorem Fitted.tr {S b F} (h : Fitted P S b ε u A F) (u') : Fitted P S b ε (u * u') (trFlag P u' A) F :=
  have e := trFlag_apply (u := u') h.fewHypothesis fun t => (h.agrees t).rat
  ⟨h.fewHypothesis.of_steps (P.c.tr u' ·) e, h.few', fun t => e t ▸ P.c.on_tr u' (h.inW t), fun t => e t ▸ (h.agrees t).tr u'⟩

structure Tidy (P : Plane L Z) (b : ℕ) (σ H : ℝ) (A : L.SubspaceFlag) : Prop where
  rounded : A.LawSupportedIn (range (barFun b))
  sloped : A.In (P.Sloped σ)
  ht_le (t) : ht (A t) ≤ H

theorem constW_zero (t) : P.ConstW ((0 : L.SubspaceFlag) t) := ⟨(isLat_class _).const 0 t, (isLat_class _).const 0 t⟩

namespace Tidy

theorem zero (p : 0 < σ) (q : 0 ≤ H) : Tidy P b σ H 0 :=
  ⟨by simpa using rounded_bar b (0 : L.SubspaceFlag), fun t => sloped_const (constW_zero t) p, fun t => (P.neutral_of_const (constW_zero t).1).2.trans_le q⟩

variable (h : Tidy P b σ H A)
include h

theorem hasFiniteBoundedLaw_rounded : A.HasFiniteBoundedLaw b := few_of_lawSupportedIn_range_barFun h.rounded

theorem rat : A.In (P.Rat ·) := fun t => (h.sloped t).rat

theorem inW : A.In P.IsSubspaceOfW := fun t => (h.sloped t).off

theorem bar_eq : bar b A = A := dist_eq_zero.1 <| (dist_comp ..).trans <| integral_eq_zero_of_ae <|
  Filter.Eventually.mono h.rounded <| by rintro _ ⟨x, rfl⟩; simp [barFun_barFun]

theorem mono (l : σ ≤ σ') (k : H ≤ H') : Tidy P b σ' H' A := ⟨h.1, fun t => sloped_mono (h.2 t) l, fun t => (h.3 t).trans k⟩

theorem light (l : σ ≤ 1) : Light P b H A := ⟨h.hasFiniteBoundedLaw_rounded, (h.mono l le_rfl).2, h.3⟩

theorem tr (u) : Tidy P b (Z.exp u * σ) (Z.exp u * H) (trFlag P u A) := by
  have e := trFlag_apply (u := u) h.hasFiniteBoundedLaw_rounded h.rat
  refine ⟨h.1.of_steps (finite_barFun b).isClosed fun s t k => by rw [e, e, k], fun t => e t ▸ sloped_tr (h.2 t) u, fun t => ?_⟩
  rw [e, (P.c.bundle_translate_and_height (h.rat t) (h.2 t).bdl u).2]
  exact mul_le_mul_of_nonneg_left (h.3 t) (exp_pos _).le

end Tidy

@[simp] theorem trFlag_zero : trFlag P u 0 = 0 :=
  have h : Tidy P 0 1 0 0 := .zero one_pos le_rfl
  GaussianFoundations.Flag.ext fun t => (trFlag_apply h.hasFiniteBoundedLaw_rounded h.rat t).trans (P.c.tr_const (constW_zero t).1)

end FiniteCoverTheory.Generic
