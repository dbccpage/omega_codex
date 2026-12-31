import Gln.GaussianModel.FiniteCovers.Probes.AverageLaw
import Gln.GaussianModel.FiniteCovers.Probes.Flags

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {ι : Type*} {w : ℕ} {β : Z → ℝ}

namespace Marking
variable (M : Marking P)

theorem law_avg : ∀ᶠ y in P.c.generic, (M.avg y).law = M.law :=
  M.eventually_good.mono fun _ g => g.law

theorem avg_in : ∀ᶠ y in P.c.generic, (M.avg y).In fun X => P.Rat X ∧ P.IsSubspaceOfW X ∧ Bdl X :=
  M.eventually_good.mono fun _ g t => ⟨g.rat t, g.inW t, g.avg_eq ▸ g.lat.isShadow.mem t⟩

instance : IsProbabilityMeasure M.law := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  exact g.law ▸ isProbabilityMeasure_iff_real.2 (by simp)

theorem ae_law : ∀ᵐ x ∂M.law, x ∈ Icc (-mass M.ψ) 0 := let ⟨_, g⟩ := M.eventually_good.exists; g.law ▸ g.lawSupportedIn_avg_Icc_neg_mass

theorem integrable_law {f : ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f M.law :=
  let ⟨_, g⟩ := M.eventually_good.exists; g.law ▸ g.lawSupportedIn_avg_Icc_neg_mass.integrable c

theorem law_Ici_low {t} (l : t ≤ -mass M.ψ) : M.law.real (Ici t) = 1 := by
  obtain ⟨y, g⟩ := M.eventually_good.exists; simp [← g.law, g.avg_eq_top l]

theorem integral_law : ∫ x, x ∂M.law = M.mean := let ⟨_, g⟩ := M.eventually_good.exists; g.law ▸ g.mean

theorem integral_sq (a : ℝ) : ∫ x, (x + a) ^ 2 ∂M.law = M.var + (M.mean + a) ^ 2 := by
  have e (x : ℝ) : (x + a) ^ 2 = (x - M.mean) ^ 2 + (2 * (M.mean + a) * x + (a ^ 2 - M.mean ^ 2)) := by ring
  rw [integral_congr_ae (.of_forall e), integral_add M.integrable_law M.integrable_law, integral_add M.integrable_law M.integrable_law,
    integral_const_mul, M.integral_law, var]
  simp; ring

theorem mean_eq (m : mass M.ψ < w) : M.mean = -(w * cork (M.poly w)) := by
  rw [poly, (P.fibred M.profile m).corank_cellwise M.stepwise M.inW, ← integral_neg, mean]; congr 1 with z; ring

theorem mean_avg : ∀ᶠ y in P.c.generic, (M.avg y).mean = M.mean := M.eventually_good.mono fun _ g => g.mean

theorem var_avg : ∀ᶠ y in P.c.generic, ‖(M.avg y).shift (-M.mean)‖ ^ 2 = M.var := M.eventually_good.mono fun _ g => by
  rw [norm_shift_sq, g.mean, Flag.norm_sq, g.law, show ∫ x, x ^ 2 ∂M.law = M.var + M.mean ^ 2 by simpa using M.integral_sq 0]; simp; ring

theorem var_nonneg : 0 ≤ M.var := integral_nonneg fun _ => sq_nonneg _

theorem var_eq_zero (h : ∀ z, ¬M.Marked z) : M.var = 0 := by
  have e : M.mean = 0 := integral_eq_zero_of_ae (.of_forall fun z => by obtain e | e := not_and_or.1 (h z) <;> simp [not_not.1 e])
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (f := fun x => -x) (M.ae_law.mono fun _ h => neg_nonneg.2 h.2) M.integrable_law).1
    (by rw [integral_neg, M.integral_law, e, neg_zero])] with x h
  simpa [e] using h

theorem rk_multiples (f : M.Free w β) {s : Nat.Primes →₀ ℝ} (p : 0 ≤ s) :
    w * rk (M.multiples w s ⊓ P.K w β) = ∫ x, max (w - (s.sum fun _ a => a) - mass β + x) 0 ∂M.law := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  have := g.rk_part_eq f p (-mass M.ψ)
  rw [← g.rk_V f p, M.V_eq_top le_rfl, top_inf_eq, g.avg_eq_top le_rfl, g.lat.h0_top, ← g.avg_eq, g.law] at this
  simp only [add_comm _ (_ - mass β)] at this
  exact this

theorem rk_poly_mult (m : mass M.ψ < w) (p) {s : ℝ} (z : 0 ≤ s) : w * rk (M.poly w ⊓ P.mult w p s) = ∫ x, max (x + w - s) 0 ∂M.law := by
  have := M.rk_multiples (M.free_zero m) (Finsupp.single_nonneg (i := p).2 z)
  rw [multiples, ← Plane.primeSum, P.van_single p z] at this
  simpa [add_comm, add_sub_assoc'] using this

theorem le_pair_avg {x : L.SubspaceFlag} (c : x.In P.ConstW) : ∀ᶠ y in P.c.generic, ∫ z, M.ψ z * (x.meanOn (M.N z) - x.mean) ≤ pair (M.avg y) x := by
  filter_upwards [M.eventually_good, P.eventually_dom_flag fun t => P.rat_of_const (c t).1] with y g d
  rw [← M.sum_cell (F := fun X => x.meanOn X - x.mean) (by simp)]
  refine (Integrates.sum _ fun X : M.values => ((x.integrates_meanOn X).sub x.integrates_mean).mul _).le (integrates_pair _ x) fun t => ?_
  have n := P.neutral_of_const (c t).1
  have a : ∑ X : M.values, mass (M.cell X) * (rk (x t ⊓ X.1) - rk (x t)) ≤ (M.avg y).meanOn (x t) := by
    refine le_trans ?_ (g.avg_eq ▸ g.lat.isShadow.le n.1)
    rw [Plane.Lat.deg, n.2, neg_zero, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    have := Graphs.excMod_le_exc_mul_integral (g.lat.regular X).integrable (g.lat.regular X).nonneg (x t) (g.lat.N X)
    have e : exc (x t) (g.lat.N X) = exc (x t) X.1 := by rw [← y.emb.exc_apply_apply (d t) (g.dom X), y.map_const (c t).1]; rfl
    rw [g.integral_J, e, excess_eq_rank_sub_rank_inf₂] at this; linarith
  rw [g.mean, Marking.mean, ← M.sum_cell (F := (rk · - 1)) (by simp)]
  grw [← a]
  split_ifs
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun X _ => by simp only [rk_top, Nat.card_unique, Nat.cast_one]; linarith
  · simp

theorem le_sqrt_var {x : L.SubspaceFlag} (c : x.In P.ConstW) (m : x.mean = 0) : ∫ z, M.ψ z * x.meanOn (M.N z) ≤ √M.var * ‖x‖ := by
  obtain ⟨y, a, b⟩ := ((M.le_pair_avg c).and M.var_avg).exists
  have := pair_le ((M.avg y).shift (-M.mean)) x
  simp only [pair_shift_left, m, mul_zero, add_zero, sub_zero] at this a
  rw [← b, sqrt_sq (Flag.norm_nonneg _)]; exact a.trans this

theorem isShadow_avg {s : Finset ι} {U : ι → Set Z} (u : IsPartition M.ψ s U) {X : ι → L.Sub Unit} (e : ∀ i ∈ s, ∀ z ∈ U i, M.ψ z ≠ 0 → M.N z = X i) :
    ∀ᶠ y : P.c.Point in P.c.generic,
      Nullstellensatz.IsShadow (Bdl ·) (fun B => -ht B - ∑ i ∈ s, Graphs.excMod (y.graph ((U i).indicator M.ψ)) B (y (X i))) (M.avg y) := by
  filter_upwards [M.eventually_good] with y g
  rw [g.avg_eq]
  convert g.lat.isShadow using 2 with B
  rw [Plane.Lat.deg, g.sum_excMod u e B, ← g.sum_excMod (M.stepwise.isPartition M.ψ) (X := id) (fun _ _ _ m _ => eq_of_mem_cellOf m) B, ← Finset.sum_coe_sort]
  refine congrArg _ (Finset.sum_congr rfl fun X _ => ?_)
  have z (v a) : Graphs.excessAtDepth B ⊤ v a = 0 := ((Graphs.excessAt_le_excess ..).trans_eq (excess_eq_zero₂.2 le_top)).antisymm (Graphs.excAt_nonneg ..)
  by_cases n : X.1 = ⊤ <;> simp [Marking.lat, cell, n, Graphs.excMod, Graphs.excessUpToDepth, z]

section
variable (m : mass M.ψ < w) {t : ℝ}
include m

theorem rat_V (t) : P.Rat (M.V w t) := let ⟨y, g⟩ := M.eventually_good.exists; y.alg (g.dom_V m t)

theorem V_le_poly (l : -mass M.ψ < t) : M.V w t ≤ M.poly w := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  rw [← y.emb.le_iff (g.dom_V m t) (g.dom_poly m), g.apply_V m l, g.apply_poly m]; exact inf_le_left

theorem rk_V (l : -mass M.ψ < t) : w * rk (M.V w t) = ∫ x in Ici t, (w + x) ∂M.law := by
  have := (M.free_zero m).rk_V (t := t) le_rfl (by simp; linarith)
  simp only [inf_eq_left.2 (M.V_le_poly m l), P.primeSum_zero, P.van_zero, P.K_zero, inf_top_eq, map_zero, mass_zero, sub_zero] at this
  rw [this, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici t) fun x h => max_eq_right (sub_nonpos.2 (not_le.1 h).le), mul_comm, ← smul_eq_mul,
    ← setIntegral_const, ← integral_add M.integrable_law.integrableOn M.integrable_law.integrableOn]
  exact setIntegral_congr_fun measurableSet_Ici fun x h => by rw [max_eq_left (sub_nonneg.2 h)]; ring

theorem rk_V_inf_le (t) {X : L.Sub Unit} (r : P.Rat X) (o : On P.sites X) : rk (M.V w t ⊓ X) ≤ M.law.real (Ici t) * rk X := by
  obtain ⟨y, g, d⟩ := (M.eventually_good.and (P.c.eventually_dom r)).exists
  rw [← y.emb.rk_eq (Class.inf _ (g.dom_V m t) d), y.emb.map_inf (g.dom_V m t) d, ← y.emb.rk_eq d, ← g.law, law_Ici]
  exact (rk_mono (inf_le_inf_right _ (g.V_le m t))).trans (P.rk_Γ_inf_le (M.width_pos m) (g.rat t) (g.inW t) (y.const X) (y.on o))

end

variable {M}

theorem Free.hasShare (f : M.Free w β) (t : ℝ) : HasShare (P.K w) β (M.V w t) (M.law.real (Ici t)) := fun U o => by
  have f := f.restrict o
  obtain l | l := le_or_gt t (-mass M.ψ)
  · rw [M.V_eq_top l, M.law_Ici_low l, excess_top_left₂, one_mul]
  simpa [inf_eq_left.2 (M.V_le_poly f.mass_lt l)] using f.exc_eq_law_mul_jetCorank (t := t) le_rfl (by rw [map_zero]; linarith [f.width])

theorem Free.rk_on (f : M.Free w β) (p : 0 < mass β) (t) : rk (M.on w β t) = M.law.real (Ici t) := by
  have := f.hasShare t isOpen_univ
  rw [indicator_univ] at this
  rw [Flag.map_apply, rk_jet, sh, this, mul_div_cancel_right₀ _ (f.fibred.jetCorank_eq_mass_div₂ ▸ div_pos p f.fibred.pos).ne']

theorem le_V (M : Marking P) (n : 0 < w) (p : Nat.Primes) {s t : ℝ} (l : t ≤ s - w) : M.poly w ⊓ P.mult w p s ≤ M.V w t := by
  refine le_trans ?_ (le_reg _ t)
  split_ifs with a b
  · exact le_top
  · refine inf_le_right.trans ((P.mult_anti w p (a := w) (by linarith)).trans ?_)
    simpa [n.ne'] using P.rk_mult n p (s := w) (by simp)
  · rw [show P.mult w p s = P.mult w p (max s 0) by simp [Plane.mult, Plane.prime], ← P.van_single p (le_max_right ..)]
    exact M.multiples_le_span (by simp) (by simp only [Finsupp.degree_single]; linarith [le_max_left s 0])

theorem Free.V_le (f : M.Free w β) (p : Nat.Primes) {s t : ℝ} (l : s - w + mass β ≤ t) : M.V w t ≤ M.poly w ⊓ P.mult w p s ⊔ P.K w β := by
  have a := f.exc_eq_law_mul_jetCorank (t := max t (-mass M.ψ)) (s := .single p (max s 0)) (by simp) (by
    rw [Finsupp.degree_single, ← le_sub_iff_add_le]; apply max_le <;> linarith [le_max_left t (-mass M.ψ), le_max_right t (-mass M.ψ), f.width])
  have b := f.hasShare (max t (-mass M.ψ)) isOpen_univ
  have e : M.V w (max t (-mass M.ψ)) = M.V w t := by obtain l | l := le_total t (-mass M.ψ) <;> simp [l, M.V_eq_top]
  rw [indicator_univ] at b
  rw [← b, e, P.van_single p (le_max_right ..), show P.mult w p (max s 0) = P.mult w p s by simp [Plane.mult, Plane.prime], exc, exc, sub_left_inj, inf_assoc] at a
  exact le_sup_left.trans ((eq_of_le_of_rk_le (sup_le_sup_right inf_le_left _) a.ge).ge.trans (sup_le_sup_right inf_le_right _))

theorem Free.law_on (f : M.Free w β) (p : 0 < mass β) : (M.on w β).law = M.law := law_eq _ fun t => (f.rk_on p t).symm

theorem Free.mean_on (f : M.Free w β) (p : 0 < mass β) : (M.on w β).mean = M.mean := by rw [Flag.mean, f.law_on p, M.integral_law]

theorem V_lawSupportedIn_Icc (M : Marking P) (w) : (M.V w).LawSupportedIn (Icc (-mass M.ψ) 0) := lawSupportedIn_Icc_iff.2 ⟨M.V_eq_top le_rfl, fun _ => M.V_eq_bot⟩

theorem on_lawSupportedIn_Icc (M : Marking P) (w β) : (M.on w β).LawSupportedIn (Icc (-mass M.ψ) 0) := (M.V_lawSupportedIn_Icc w).map _

theorem norm_on_le (M : Marking P) (w β) : ‖M.on w β‖ ≤ mass M.ψ := by
  refine le_of_sq_le_sq ?_ (mass_nonneg M.profile.profile)
  rw [Flag.norm_sq]
  refine (integral_mono_ae (Flag.integrable_sq _) (integrable_const (mass M.ψ ^ 2)) (Eventually.mono (M.on_lawSupportedIn_Icc w β) fun x h => ?_)).trans ?_
  · nlinarith [h.1, h.2]
  · rw [integral_const, law_univ]; exact mul_le_of_le_one_left (sq_nonneg _) (Jets.rk_le_one _)

theorem Free.pair_eq_sum (f : M.Free w β) {τ : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW τ) {s : Finset ι} {U : ι → Set Z} (u : IsPartition β s U) {y : ι → L.SubspaceFlag}
    (e : ∀ i ∈ s, ∀ z ∈ U i, β z ≠ 0 → τ z = y i) : mass β * pair (M.on w β) (cellFlag (P.K w) β τ) =
      ∑ i ∈ s, mass ((U i).indicator β) * pair (M.on w ((U i).indicator β)) ((y i).map (jet _)) :=
  f.fibred.pair_eq_sum (fun t => ⟨_, f.hasShare t⟩) c u e

theorem _root_.FiniteCoverTheory.Plane.smul_eq_self {γ : Aut L} (o : γ ∈ Aut.on P.sitesᶜ) {X : L.Sub Unit} (x : On P.sites X) : γ • X = X :=
  Aut.smul_eq_self o (by rwa [compl_compl])

section
variable {M' : Marking P} {γ : Aut L} (o : γ ∈ Aut.on P.sitesᶜ) (e : M'.ψ = M.ψ) (n : ∀ z, M.ψ z ≠ 0 → γ • M.N z = M'.N z)
include o e n

theorem smul_poly (m : mass M.ψ < w) : γ • M.poly w = M'.poly w := by
  have f := P.fibred M.profile m
  have k : (fun φ => Aut.toMap γ (P.K w φ)) = P.K w := funext fun _ => Plane.smul_eq_self o (P.on_K ..)
  have i (z) : P.IsSubspaceOfW (γ • M.N z) := Aut.on_smul o (M.inW z)
  have := f.map_cellwise M.stepwise M.inW (f := Aut.toMap γ) ⟨Aut.rk_smul γ⟩ (k.symm ▸ f) i
  rw [k] at this
  rw [poly, poly, e]
  exact this.trans (f.cellwise_congr (M.stepwise.comp _) i M'.stepwise M'.inW (.of_forall n))

theorem smul_V (m : mass M.ψ < w) : γ • M.V w = M'.V w := by
  have a (s) : γ • M.multiples w s = M'.multiples w s := by rw [multiples, Aut.smul_inf, smul_poly o e n m, Plane.smul_eq_self o (P.on_van ..)]; rfl
  have b (x) : γ • M.span w x = M'.span w x := eq_of_forall_ge_iff fun X => by
    have l {ι : Type} (Y : ι → L.Sub Unit) (X) : lub Y ≤ X ↔ ∀ i, Y i ≤ X := ⟨fun h i => (le_lub Y i).trans h, lub_le⟩
    rw [← smul_inv_smul γ X]; simp only [span, Aut.smul_le_smul, l, ← a]
  refine ext_ae ?_
  filter_upwards [reg_ae (M.tame_span w), reg_ae (M'.tame_span w)] with t c d
  rw [Aut.smul_apply, V, V, c, d, e]; split_ifs <;> simp [b]

theorem law_smul : M'.law = M.law := Measure.ext_of_Ici _ _ fun t => by
  obtain ⟨w, m, l⟩ := M.exists_width t
  rw [← measureReal_eq_measureReal_iff, M.law_Ici_eq m l, M'.law_Ici_eq (e ▸ m) l, ← smul_V o e n m, ← smul_poly o e n m, Aut.smul_apply, ← Aut.smul_inf]
  nth_rw 1 [← Plane.smul_eq_self o (P.on_mult ..)]
  rw [← Aut.smul_inf, Aut.rk_smul, Aut.rk_smul]

theorem var_smul : M'.var = M.var := by rw [var, var, ← M.integral_law, ← M'.integral_law, law_smul o e n]

end

theorem Free.pair_smul (f : M.Free w β) {τ : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW τ) {γ : Z → Aut L} (s : Stepwise γ) (o : ∀ z, γ z ∈ Aut.on P.sitesᶜ)
    (fix : ∀ z z', M.ψ z' ≠ 0 → γ z • M.N z' = M.N z') :
    pair (M.on w β) (cellFlag (P.K w) β fun z => γ z • τ z) = pair (M.on w β) (cellFlag (P.K w) β τ) := by
  have n := s.prod c.stepwise
  have key (φ z) (y : L.SubspaceFlag) : pair (M.on w φ) ((γ z • y).map (jet _)) = pair (M.on w φ) (y.map (jet _)) := by
    rw [pair, pair, joint_eq (M.on w φ) ((γ z • y).map _) (J := joint (M.on w φ) (y.map (jet _))) fun s t => ?_]
    conv_rhs => rw [Marking.on, ← smul_V (o z) rfl (fix z) f.mass_lt]
    have k (X) : γ z • X ⊔ P.K w φ = γ z • (X ⊔ P.K w φ) := by rw [Aut.smul_sup, Plane.smul_eq_self (o z) (P.on_K ..)]
    simp only [joint_quadrant, Jets.rk_def, Jets.val_inf, Flag.map_apply, val_jet, Aut.smul_apply, sh, exc, k, ← Aut.smul_inf, Aut.rk_smul]
  obtain p | p := (mass_nonneg f.profile.profile).eq_or_lt
  · have t : P.K w β = ⊤ := by by_contra h; simpa [f.fibred.jetCorank_eq_mass_div₂, ← p] using corank_pos_iff_ne_top.2 h
    congr 1; ext; rw [top_unique (t.ge.trans (Jets.ge _)), top_unique (t.ge.trans (Jets.ge _))]
  refine mul_left_cancel₀ p.ne' ?_
  rw [f.pair_eq_sum c (n.isPartition β) (y := Prod.snd) fun _ _ _ m _ => by rw [← eq_of_mem_cellOf m],
    f.pair_eq_sum ⟨s.map₂ c.stepwise (· • ·), fun z t => Aut.on_smul (o z) (c.isIn z t)⟩ (n.isPartition β) (y := fun i => i.1 • i.2)
      fun _ _ _ m _ => by rw [← eq_of_mem_cellOf m]]
  refine Finset.sum_congr rfl fun i m => ?_
  obtain ⟨z, rfl⟩ := n.finite.mem_toFinset.1 m
  rw [key]

theorem var_update {M' : Marking P} {U : Set Z} (o : IsOpen U) (e : M'.ψ = M.ψ) (f : M.Free w (U.indicator M.ψ))
    (same : ∀ z ∉ U, M.ψ z ≠ 0 → M'.N z = M.N z) :
    letI φ := U.indicator M.ψ
    letI N' := jet (P.K w φ) (cellwise (P.K w) φ M'.N)
    |M'.var - M.var - 2 * mass φ * ((M.on w φ).meanOn N' - M.mean * rk N')| ≤ mass φ ^ 2 := by
  set φ := U.indicator M.ψ
  set Y := cellwise (P.K w) φ M'.N
  have m := f.mass_lt
  have m' : mass M'.ψ < w := e ▸ m
  have F := P.fibred M.profile m
  have z := mass_nonneg f.profile.profile
  have top (z) (u : z ∈ U) (n : M.ψ z ≠ 0) : M.N z = ⊤ := by_contra fun h => n (by simpa [φ, u] using f.eq_zero ⟨n, h⟩)
  have co : w * cork (M'.poly w) = w * cork (M.poly w) + w * cork Y := by
    rw [poly, e, poly, F.corank_cellwise M'.stepwise M'.inW, F.corank_cellwise M.stepwise M.inW, f.fibred.corank_cellwise M'.stepwise M'.inW,
      ← integral_add ((M.stepwise.comp (1 - rk ·)).integrable M.profile.profile.integrable) ((M'.stepwise.comp (1 - rk ·)).integrable f.profile.profile.integrable)]
    congr 1 with z
    by_cases n : M.ψ z = 0 <;> by_cases u : z ∈ U <;> simp [φ, n, u, top, same]
  have pol : M'.poly w = M.poly w ⊓ Y := by
    refine eq_of_le_of_rk_le (le_inf ?_ ?_) ?_
    · rw [poly, e]; exact F.cellwise_mono M'.stepwise M'.inW M.stepwise M.inW (.of_forall fun z n => by by_cases u : z ∈ U <;> simp [n, u, top, same])
    · rw [poly, e]; exact le_sup_left.trans (F.cellwise_restrict M'.stepwise M'.inW o).ge
    have t : M.poly w ⊔ P.K w φ = ⊤ := by
      rw [poly, ← F.cellwise_restrict M.stepwise M.inW o, f.fibred.cellwise_congr M.stepwise M.inW (.const ⊤) (fun _ => Class.top _)
        (.of_forall fun z n => top z (indicator_apply_ne_zero.1 n).1 (indicator_apply_ne_zero.1 n).2), f.fibred.cellwise_const, top_sup_eq]
    have a := corank_inf_add_sup (M.poly w) Y
    rw [top_unique (t.ge.trans (sup_le_sup_left (le_cellwise _ _ M'.N) _)), jetCorank_top, ← mul_left_cancel₀ F.pos.ne' (co.trans (mul_add ..).symm), cork, cork] at a
    linarith
  have mφ : mass φ = w * cork (P.K w φ) := by rw [f.fibred.jetCorank_eq_mass_div₂, mul_div_cancel₀ _ F.pos.ne']
  have ex (t) : mass φ * exc (M.on w φ t) (jet _ Y) = w * exc (M.V w t) Y := by rw [mφ, mul_assoc, Flag.map_apply, corank_mul_excess_jet (le_cellwise ..)]
  have D (s) (p : s ∈ Ioi (0 : ℝ)) : (∫ x, max (x + w - s) 0 ∂M.law) - ∫ x, max (x + w - s) 0 ∂M'.law = w * exc (M.poly w ⊓ P.mult w default s) Y := by
    rw [← M.rk_poly_mult m default p.le, ← M'.rk_poly_mult m' default p.le, pol, excess_eq_rank_sub_rank_inf₂, inf_right_comm, mul_sub]
  have I (M : Marking P) (m : mass M.ψ < w) : IntegrableOn (fun s => ∫ x, max (x + w - s) 0 ∂M.law) (Ioi 0) ∧
      ∫ s in Ioi 0, ∫ x, max (x + w - s) 0 ∂M.law = (M.var + (M.mean + w) ^ 2) / 2 := by
    refine (integral_posPart_sq (X := (· + (w : ℝ))) (by fun_prop) ((memLp_two_iff_integrable_sq (by fun_prop)).2 M.integrable_law)).imp_right (·.trans ?_)
    rw [← M.integral_sq]; congr 1
    exact integral_congr_ae (M.ae_law.mono fun x h => congrArg (· ^ 2) (max_eq_left (by linarith [h.1])))
  have J {a} (l : a ≤ -mass M.ψ) := integral_excess_step ((M.on_lawSupportedIn_Icc w φ).mono (T := Ici a) fun _ h => l.trans h.1) (jet _ Y)
  have a := J (a := -w) (by linarith)
  have b := J (a := mass φ - w) (by linarith [f.width])
  have up := setIntegral_mono_on ((I M m).1.sub' (I M' m').1) (a.1.const_mul (mass φ)) measurableSet_Ioi fun s p => by
    rw [D s p, ex]; gcongr; exact M.le_V (M.width_pos m) _ (by linarith)
  have down := setIntegral_mono_on (b.1.const_mul (mass φ)) ((I M m).1.sub' (I M' m').1) measurableSet_Ioi fun s p => by
    rw [D s p, ex]
    refine mul_le_mul_of_nonneg_left ((excess_mono₃ (f.V_le default (s := s) (by linarith)) le_rfl).trans ((excess_sup_le₂ ..).trans ?_)) F.pos.le
    rw [excess_eq_zero₂.2 (le_cellwise ..), add_zero]
  rw [integral_sub (I M m).1 (I M' m').1, (I M m).2, (I M' m').2, integral_const_mul] at up down
  rw [a.2] at up; rw [b.2] at down
  have c : w * cork Y = mass φ * (1 - rk (jet (P.K w φ) Y)) := by
    rw [mφ, mul_assoc, mul_one_sub, rk_jet, corank_mul_share, excess_eq_corank_sub, sup_eq_left.2 (le_cellwise ..)]; ring
  have d : M'.mean = M.mean - mass φ * (1 - rk (jet (P.K w φ) Y)) := by rw [M.mean_eq m, M'.mean_eq m', co, c]; ring
  rw [d] at up down
  obtain p | p := z.eq_or_lt
  · simp only [← p] at up down ⊢; rw [abs_le]; constructor <;> linarith
  rw [f.mean_on p, cork, f.fibred.rk_jets_top p] at up down
  have r := rk_nonneg (jet (P.K w φ) Y)
  have r' := sub_nonneg.2 (Jets.rk_le_one (jet (P.K w φ) Y))
  have q := sq_nonneg (mass φ)
  exact abs_le.2 ⟨by linarith [mul_nonneg q (mul_nonneg r r'), mul_nonneg q r], by linarith [mul_nonneg q (mul_nonneg r r)]⟩

end Marking
end FiniteCoverTheory
