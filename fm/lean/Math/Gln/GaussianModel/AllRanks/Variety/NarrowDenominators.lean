import Gln.GaussianModel.AllRanks.Variety.StructureModule
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd halves)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {D D' : Val E → ℝ} {t t' ε ε' δ Λ : ℝ}

def Ray.weaken {e μ} (R : Ray K F e μ ε) (l : ε ≤ δ) : Ray K F e μ δ := { R with rich := fun h => le_trans (by gcongr) (R.rich h) }

theorem excess_tens_ev {N : Set F} (f : N.Finite) (A B : Set F) : excess K Λ (tens (ev '' N) A) (od '' B) = excess K Λ (tens N A) (od '' B) := by
  obtain ⟨g, e⟩ := exists_move_on even f.countable
  rw [show ev '' N = _ from image_congr e, excess_tens_copy]

theorem excess_le_of_denominator {N A : Set F} (f : N.Finite) {σ y : F} (u : IsUnit σ) {g : 𝔖} (k : ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' A) ⊔ ideal K y)
    (V : Set F) : excess K Λ (tens N V) ∅ ≤ ‖y‖ + excess K Λ (tens A V) ∅ := by
  obtain ⟨σ, rfl⟩ := u
  have a : excess K Λ (tens (tens N {σ.1}) V) (tens ((g • ·) '' A) V) ≤ ‖ev y‖ := excess_le_norm <| by
    rintro _ ⟨_, ⟨_, ⟨_, ⟨s, m, rfl⟩, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, _, ⟨v, n, rfl⟩, rfl⟩
    obtain ⟨a, i, b, j, e⟩ := Submodule.mem_sup.1 (k s m)
    simp only [← e, map_add, add_mul]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m n)) i) (mem_ideal.2 ((map_dvd ev j).mul_right _))
  have b := excess_lmul (K := K) (Λ := Λ) (ev (od σ⁻¹.1)) (tens (tens N {σ.1}) V) ∅
  rw [show _ '' tens _ _ = tens (ev '' N) V by
    simp only [tens_eq, image2_singleton_right, image2_image_left, image_image2, ← mul_assoc, ← map_mul, (commute_evenEmbedding_oddEmbedding _ σ.1).eq]; simp] at b
  have c := excess_tens_ev (K := K) (Λ := Λ) f V ∅
  have d := excess_tens_copy (K := K) (Λ := Λ) g A V ∅
  rw [image_empty] at b c d
  grw [← c, b, excess_triangle _ (tens ((g • ·) '' A) V), a, d, norm_hom]

namespace Pads

variable (X : Pads K E)

def Moves (D : Val E → ℝ) (t ε : ℝ) (N : Set X.F) : Prop := ∃ σ ∈ X.𝒜 (t • X.H), IsUnit σ ∧ ∃ y : X.Lim, ‖y‖ ≤ ε ∧
  ∀ s ∈ N, ∃ β ∈ X.𝒜 (D + t • X.H), y ∣ ev (UltraPower.diag late s) * od σ - β

namespace Axioms

variable {X} (h : X.Axioms) {N N' : Set X.F} {U : Set (Set X.F)}
include h

theorem eventually_denominator (D) (p : 0 < t) (q : 0 < ε) : ∀ᶠ N in X.sections D, ∀ᶠ i in late, ∃ σ ∈ span Kᵐᵒᵖ (X.pad (t • X.H) i ∪ 1), IsUnit σ ∧
    ∃ (g : 𝔖) (y : X.F), ‖y‖ ≤ ε ∧ ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad (D + t • X.H) i) ⊔ ideal K y := by
  obtain ⟨s, z, l⟩ := exists_rat_btwn (half_pos p)
  obtain ⟨v, v0, st⟩ := h.stable s (by simpa using z)
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (div_pos q three_pos)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (div_pos q three_pos) (m + 1 + 1)
  have u := lt_min one_pos v0
  filter_upwards [X.eventually_finite D, (X.tendsto_sections.1 tendsto_id).2 s z (min 1 v * (θ / 2)) (by positivity)] with N f e
  filter_upwards [e, (st _ u).eventually_const_le (u := 1 - ε / 3) (by rw [min_eq_left ((one_le_div u).2 (by simp))]; simpa)] with i e big
  obtain ⟨σ, mem, unit, g, y, n, k⟩ := exists_unit_denominator (K := K) (Λ := X.κ i * min 1 v) (θ := θ) f (X.finite_pad ((s : ℝ) • X.H) i)
    (X.finite_pad (D + t • X.H) i) (mul_pos (by simpa using X.κ_pos i) u) (by
      refine lt_of_le_of_lt ?_ (half_lt_self θ0)
      grw [excess_le_mul ((one_le_inv₀ u).2 (by simp)), mul_inv_cancel_right₀ u.ne', inv_mul_le_iff₀ u, ← e]
      exact excess_mono le_rfl subset_rfl (image_mono (X.pad_mono fun G => by dsimp; nlinarith [X.H_nonneg G]))) m.succ_pos
  exact ⟨σ, Submodule.span_mono (union_subset_union_left _ (X.pad_mono fun G => by dsimp; nlinarith [X.H_nonneg G])) mem, unit, g, y,
    by simp only [one_div, Nat.cast_succ] at n small; linarith, k⟩

theorem eventually_move (D) (p : 0 < t) (q : 0 < ε) : ∀ᶠ N in X.sections D, X.Moves D t ε N := by
  filter_upwards [h.eventually_denominator D p q] with N e
  obtain ⟨σ, e⟩ := e.choice
  simp only [eventually_and] at e
  obtain ⟨g, k⟩ := e.2.2.choice
  obtain ⟨y, k⟩ := k.choice
  refine ⟨.mk late σ, X.mk_mem fun U u => ?_, isUnit_iff_rank.2 (tendsto_nhds_unique_of_eventuallyEq (UltraPower.tendsto_rank late σ) tendsto_const_nhds
    (e.2.1.mono fun _ => isUnit_iff_rank.1)), .mk late y, le_of_tendsto (UltraPower.tendsto_rank late y) (k.mono fun _ => And.left), fun s m => ?_⟩
  · have one : Tendsto (fun _ : ℕ => 1) late (X.sections (t • X.H)) :=
      .mono_right (fun _ m => mem_map.2 (univ_mem' fun _ => X.one_mem_sections m)) (X.sections_mono fun G => mul_nonneg p.le (X.H_nonneg G))
    refine mem_map.2 ?_
    filter_upwards [(X.tendsto_union.comp ((h.tendsto_pad _).prodMk one)).eventually (X.eventually_span u), e.1] with i a b
    exact a 1 _ (by simp) (by simpa using b)
  obtain ⟨β, k⟩ := (k.mono fun _ k => Submodule.mem_sup.1 (k.2 s m)).choice
  obtain ⟨c, e⟩ := Eventually.choice (r := fun i c => ev s * od (σ i) - β i = y i * c) (k.mono fun _ ⟨_, _, ⟨c, d⟩, e⟩ => ⟨c, by simp [← e, d]⟩)
  refine ⟨.mk late β, X.mk_mem fun U u => mem_map.2 ?_, .mk late c, ?_⟩
  · filter_upwards [(h.tendsto_pad _).eventually (X.eventually_span u), k] with i a b
    exact a (g i)⁻¹ _ (by simp) (by simpa [-image_smul, image_image] using copy_mem_span (g i)⁻¹ b.1)
  · simp only [← UltraPower.mk_const, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]; exact UltraPower.mk_congr _ e

theorem exists_ray (D) (u : U ∈ X.sections 0) (p : 0 < δ) : ∃ e C, ∀ᶠ N in X.sections D, ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ,
    R.prod ∈ U ∧ excess K (C * μ) (tens N R.prod) ∅ ≤ δ := by
  obtain ⟨n, -, sub⟩ := X.exists_pad_subset (D + (1 : ℝ) • X.H)
  obtain ⟨e, C, k⟩ := h.growth u n _ (half_pos p)
  refine ⟨e, C, ?_⟩
  filter_upwards [X.eventually_finite D, h.eventually_denominator D one_pos (half_pos p)] with N f d
  obtain ⟨i, ⟨μ, l, R, u, few⟩, _, -, ⟨σ, rfl⟩, g, y, small, k⟩ := (k.and d).exists
  refine ⟨μ, l, R.weaken (half_le_self p.le), u, ?_⟩
  exact (excess_le_of_denominator f σ.isUnit k R.prod).trans (by grw [sub, few, small]; simp)

theorem moves_tens (a : X.Moves D t ε N) (b : X.Moves D' t' ε' N') : X.Moves (D + D') (t + t') (ε + ε') (tens N N') := by
  obtain ⟨σ, m, u, y, n, a⟩ := a
  obtain ⟨σ', m', u', y', n', b⟩ := b
  obtain ⟨g, e⟩ := exists_middle X.Lim
  obtain ⟨w, i, j, l⟩ := exists_gcd (ev y) (od y')
  refine ⟨ev σ * od σ', add_smul t t' X.H ▸ X.mul_mem (h.move_mem _ m) (h.move_mem _ m'), (u.map _).mul (u'.map _), g • w,
    by simp at l ⊢; linarith, tens_subset.2 fun s m s' m' => ?_⟩
  obtain ⟨β, m, a⟩ := a s m
  obtain ⟨β', m', b⟩ := b s' m'
  refine ⟨g • (ev β * od β'), h.copy_mem g (X.𝒜_mono (fun G => by dsimp; linarith) (X.mul_mem (h.move_mem even m) (h.move_mem odd m'))), ?_⟩
  rw [map_mul (UltraPower.diag late), map_ev, map_oddEmbedding, ← e, ← smul_sub]
  refine map_dvd (MulSemiringAction.toRingHom 𝔖 X.Lim g) ?_
  generalize ev (UltraPower.diag late s) * od σ = x at a
  generalize ev (UltraPower.diag late s') * od σ' = x' at b
  convert dvd_add (((Dvd.intro _ i).trans (map_dvd ev a)).mul_right (od x')) (((Dvd.intro _ j).trans (map_dvd od b)).mul_right (ev β)) using 1
  simp [sub_mul, (commute_evenEmbedding_oddEmbedding ..).eq]

theorem exists_of_moves (u : U ∈ X.sections D) : ∃ t > 0, ∃ ε > 0, ∀ N : Set X.F, N.Finite → X.Moves D t ε N → N ∈ U := by
  obtain ⟨s, p, ε, q, basis⟩ := X.exists_basis u
  replace q := div_pos q three_pos
  let B := D + (3 * s / 2) • X.H
  obtain ⟨t, ⟨z, l⟩, small⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos p)) ((h.tendsto_Rk B).eventually_lt_const (ENNReal.ofReal_pos.2 q))).exists
  refine ⟨t, z, _, half_pos q, ?_⟩
  rintro N f ⟨σ, m, u, y, n, k⟩
  obtain ⟨τ, inv⟩ := (u.map od).exists_left_inv
  obtain ⟨τ, rfl⟩ := UltraPower.mk_surjective late τ
  obtain ⟨w, e⟩ := UltraPower.mk_surjective late (.mk late τ * y)
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt q (f.toFinset.card * 2)
  have a := h.eventually_excess (s := τ) (D := B) (D' := D + (2 * s) • X.H) <| lt_of_le_of_lt (by
    refine le_trans ((Rk.map_left ..).trans_le (Rk.mono (X.space_le_Γ _) ?_)) (h.Rk_map_le (u.map od) (h.move_mem odd m) _)
    rintro _ ⟨ξ, i, rfl⟩
    exact X.Γ_le_space (D := B) (half_pos p) (fun G => by dsimp [B]; linarith) (by simpa [← mul_smul, inv])) small
  have b x (m : x ∈ N) : ∀ᶠ n in late, ∀ᶠ i in late,
      excess K (X.κ i) (tens {ev x} (X.pad (s • X.H) i)) (tens {τ n} (X.pad B i) ∪ ideal K (ev (w n))) ≤ δ + δ := by
    obtain ⟨β, m, c, k⟩ := k x m
    obtain ⟨β, rfl⟩ := UltraPower.mk_surjective late β
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    have : UltraPower.mk late (fun _ => ev x) = .mk late (τ * β + w * c) := by
      rw [map_add, map_mul, map_mul, e, mul_assoc, ← k, ← mul_add, add_sub_cancel, (commute_evenEmbedding_oddEmbedding ..).eq, ← mul_assoc, inv]; simp
    filter_upwards [((UltraPower.mk_eq_mk _).1 this).eventually_le_const d,
      (h.mk_mem_iff.1 m).eventually (X.eventually_excess _ (s • X.H) (sub_pos.2 l) d)] with n near k
    refine k.mono fun i k => (excess_triangle _ ((ev (τ n) * ·) '' tens {β n} (X.pad (s • X.H) i) ∪ ideal K (ev (w n))) _).trans (add_le_add ?_ ?_)
    · refine (excess_le_norm (tens_subset.2 ?_)).trans ((norm_hom ev _).trans_le near)
      rintro _ rfl z m
      exact Submodule.mem_sup.2 ⟨_, add_mem (subset_span (.inl ⟨_, mul_mem_tens rfl m, rfl⟩)) (subset_span (.inr ⟨ev (c n) * od z, rfl⟩)), _, ⟨od z, rfl⟩,
        by simp [sub_mul, add_mul, mul_assoc]⟩
    grw [excess_union, excess_eq_zero (S := (ideal K (ev (w n)) : Set X.F)) (subset_union_right.trans subset_span), add_zero, ← k, ← excess_lmul (ev (τ n)) (tens {β n} _)]
    refine excess_mono le_rfl subset_rfl ?_
    rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact .inl (mul_mem_tens rfl (X.pad_mono (fun G => by dsimp [B]; linarith) m))
  obtain ⟨n, a, b, c⟩ := (a.and ((f.eventually_all.2 b).and
    ((UltraPower.tendsto_rank late w).eventually_le_const (u := ε / 3) (by grw [e, rank_mul_le_right, n]; exact half_lt_self q)))).exists
  refine basis N f ((a.and (f.eventually_all.2 b)).mono fun i ⟨a, b⟩ => ?_)
  replace b := (excess_biUnion ..).trans (Finset.sum_le_card_nsmul f.toFinset _ _ fun x m => b x (by simpa using m))
  rw [show ⋃ x ∈ f.toFinset, tens {ev x} _ = tens (ev '' N) (X.pad (s • X.H) i) by ext; simp [mem_tens]] at b
  grw [defect, ← excess_tens_ev f, excess_triangle _ (tens {τ n} (X.pad B i) ∪ ideal K (ev (w n))), b, excess_union, a,
    excess_le_norm (y := ev (w n)) fun _ m => Submodule.mem_sup_right m, norm_hom, c, nsmul_eq_mul]
  linarith

theorem tendsto_tens : Tendsto (fun p => tens p.1 p.2) (X.sections D ×ˢ X.sections D') (X.sections (D + D')) := fun U u => by
  obtain ⟨t, p, ε, q, k⟩ := h.exists_of_moves u
  have e D := (X.eventually_finite D).and (h.eventually_move D (half_pos p) (half_pos q))
  exact ((e D).prod_mk (e D')).mono fun _ ⟨a, b⟩ => k _ (finite_tens a.1 b.1) (by simpa using h.moves_tens a.2 b.2)

end Axioms

end Pads

end Grand.Variety
