import Gln.GaussianModel.AllRanks.Zeros.DivisorSplitting
import Gln.GaussianModel.AllRanks.Zeros.SeriesTransform
import Gln.GaussianModel.AllRanks.Zeros.BoundedLabels
import Gln.GaussianModel.AllRanks.Zeros.BoundedDensityLattice

noncomputable section
namespace Grand.Zero
open Limit Tube Label Zeta 𝔸 Filter Topology
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open scoped SchwartzMap
variable {n M o : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {s : ℂ} {ℓ : Fin 2 → ℕ} {ξ η : Class P} {𝒜 : GA (frank n) (Fld n) → Class P}

theorem total_eq_cutTime {U : Chart n N} {c j} (h : U.IsSharp c) (A : U.Adapted j) : c.total N (exactCut N j 0) = U.cutTime j c := by
  simpa [hodge, AtomicBall.zeroMass, -exactCut_zero] using h.hodge_eq A 0 1

theorem hasLabel_of_real {h : 3 ≤ N.size} {W} (k : ∀ (i) (D : P → ℝ), (Chart.of h i).Supports D → ∀ x : P → ℝ, Tame x →
    (∀ p, chain p ∈ (Chart.of h i).patch → x p = (chain p).total N (exactCut N 0 0)) →
      cls D * ξ = cls (z (P := P)) * cls (fun p => value (.of h i) (W i) p * D p) * cls x ^ (frank n - 1)) : HasLabel h ξ W := fun i D x s t e => by
  obtain ⟨y, ty, q⟩ := exists_time P (.of h i)
  have l := isLabel_value (P := P) (.of h i) (W i)
  rw [mul_pow_congr ((livesOn_z.mul_cls _).congr t ty fun p m => have ne := right_ne_zero_of_mul m.2; (e p m.1 ne).trans (q p (Chart.isSharp_of_ne s ne m.1).1).symm),
    cls_congr (u := fun p => value _ _ p * D p) (v := fun p => value (.of h i) (W i) p * (D p).re + Complex.I * (value (.of h i) (W i) p * (D p).im))
      fun p => by linear_combination -value (.of h i) (W i) p * (D p).re_add_im,
    cls_add (l.mul s.re.ofReal).tame ((l.mul s.im.ofReal).tame.mul _), cls_const_mul, s.tame.cls_parts]
  simp only [Algebra.smul_def, RCLike.re_to_complex, RCLike.im_to_complex]
  linear_combination k i _ s.re y ty q + algebraMap ℂ _ Complex.I * k i _ s.im y ty q

theorem eq_of_steps {X : Type} {r : ℤ → X} {j} (h : ∀ l ∈ Set.uIcc 0 j, l + 1 ∈ Set.uIcc 0 j → r (l + 1) = r l) : r j = r 0 := by
  simp only [Set.mem_uIcc] at h
  induction j with
  | zero => rfl
  | succ j ih => exact (h j (by omega) (by omega)).trans (ih fun l _ _ => h l (by omega) (by omega))
  | pred j ih => exact (h _ (by omega) (by omega)).symm.trans ((congrArg r (by omega)).trans (ih fun l _ _ => h l (by omega) (by omega)))

namespace Generates
variable [NeZero n] [NeZero M] {h : 3 ≤ (Window.sym M).size} {Ψ : Test (Fin n × Fin (frank n)) ℂ} {f : Root n s o}

theorem exists_res (g : Generates h Ψ 𝒜) (f : Root n s o) : ∃ ξ η, HasRes f 𝒜 ξ ∧ HasRes f (fun γ => (Real.log (detNorm γ) : ℂ) • 𝒜 γ) η ∧
    AllOrders (frank n - 1) fun B => ∃ F : _ → B, f.Entire F ∧ (∀ γ, B.incl (F γ) = 𝒜 γ) ∧ B.incl (f.res F) = ξ ∧ B.incl (f.lead F) = η := by
  obtain ⟨B, F, Z, c, e⟩ := g.orders.exists
  have a := (hasRes (c.entire f 0) B.incl).congr e
  have b := (hasRes_log (c.entire f 0) B.incl).congr fun γ => congrArg _ (e γ)
  exact ⟨_, _, a, b, g.orders.mono fun B ⟨F, Z, c, e⟩ => ⟨_, c.entire f 0, e, ((hasRes (c.entire f 0) B.incl).congr e).unique a,
    ((hasRes_log (c.entire f 0) B.incl).congr fun γ => congrArg _ (e γ)).unique b⟩⟩

theorem hasLabel {d : Zeta.Datum n s o M ℓ} (g : Generates h d.test 𝒜) (r : HasRes d.toRoot 𝒜 ξ) : HasLabel h ξ fun i => farLabel d (.of h i) := by
  obtain ⟨B, F, Z, y, loc, c, e⟩ := g.terms
  refine hasLabel_of_real fun i D sup x t q => ?_
  obtain ⟨j, A, -, L⟩ := exists_adapted P (.of h i)
  let T : B →L[ℂ] Class P := cls D • B.incl
  have R (l) := hasRes (c.entire d.toRoot l) T
  have move : T (d.res (upTo F Z j)) = T (d.res (upTo F Z 0)) := eq_of_steps (r := fun j => T (d.res (upTo F Z j))) fun l a b => by
    refine ((R _).unique (((R l).add (hasRes_zero (c.main.vanishes d.toRoot l) T)).congr fun γ => ?_)).trans (add_zero _)
    suffices T (layer Z l γ) = 0 by simp [c.upTo_succ, this]
    refine (T.hasSum (c.log.hasSum_layer l γ)).unique (hasSum_zero.congr_fun fun i' => ?_)
    obtain ⟨w, Y, e⟩ := loc.log i' l γ
    have := (L.mul_cls D).mul_eq_zero (u := fun p => w p * jump (.of h i') l p) fun p ⟨⟨s, k⟩, ne⟩ => by
      have k := k (Chart.isSharp_of_ne sup ne s).1
      rw [jump, Chart.E_congr (F' := fun _ => 0) _ fun t x m _ => by rw [← m.ball, k _ a t m.time, k _ b t m.time, sub_self]]
      simp
    exact (congrArg (cls D * ·) e).trans (by linear_combination Y * this)
  obtain ⟨B', G, k⟩ := loc.restrict i j D A sup
  have := (R j).unique (((hasRes_zero (d.vanishes_theta G) B'.incl).sub
    (hasRes_log (d.vanishes_theta (chartTest (.of h i) d.test)).entire ((cls (z (P := P)) * cls (y i j) ^ (frank n - 1)) • labelMap sup.ofReal) |>.smul (fdeg n : ℂ)⁻¹)).congr
      fun γ => .symm ((k γ).trans (by rw [mul_right_comm, div_eq_inv_mul, mul_smul]; rfl)))
  rw [r.unique ((hasRes (c.entire d.toRoot 0) B.incl).congr e), mul_pow_congr ((L.mul_cls _).congr t (loc.cut i j A).1 ?_)]
  · refine (move.symm.trans this).trans ?_
    rw [zero_sub, ← neg_smul, ← map_smul, mul_right_comm]; rfl
  rintro p ⟨⟨s, k⟩, ne⟩
  have m := Chart.isSharp_of_ne sup.ofReal (right_ne_zero_of_mul ne) s
  rw [q p m.1, (loc.cut i j A).2 p m, ← total_eq_cutTime m A]
  exact .symm (total_congr (by simp only [exactCut_origin (NeZero.ne n)]) (k m.1 j Set.right_mem_uIcc))

theorem fibre (g : Generates h Ψ 𝒜) (r : HasRes f 𝒜 ξ) (i : Bool) : cls (if i then z' else z : P → ℝ) * ξ = 0 := by
  let b : ContDiffBump (0 : Euc (Fin n)) := default
  obtain ⟨B, F, Z, u, c, a, a', -, e⟩ := g.hodge i (b.hasCompactSupport.toSchwartzMap b.contDiff)
  exact (smul_eq_zero_iff_right (inv_ne_zero (NeZero.ne (fdeg n : ℂ)))).1 <|
    ((r.map (cls (if i then z' else z : P → ℝ) • .id ℂ _)).smul (fdeg n : ℂ)⁻¹).eq_zero B.incl (fun γ => (e γ).1.trans (by simp [b.one_of_mem_closedBall, b.rIn_pos.le]))
    fun L => (c.res_faces f a a' i L).2

theorem hodge_limit (g : Generates h Ψ 𝒜) (r : HasRes f (fun γ => (Real.log (detNorm γ) : ℂ) • 𝒜 γ) η)
    (k : AllOrders (frank n - 1) fun B => ∃ F : _ → B, f.Entire F ∧ (∀ γ, B.incl (F γ) = 𝒜 γ) ∧ B.incl (f.res F) = ξ ∧ B.incl (f.lead F) = η) (i : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) :
    ∃ (u : ℝ → P → ℝ) (τ : ℕ → ℝ), StandsIn (.sym M) u (fun p => if i then -hodge' (.sym M) 0 φ (chain p) else Tube.hodge (exactCut (.sym M) 0 0) φ (chain p)) ∧
      (∀ m : ℕ, big m ≤ τ m) ∧ Tendsto (fun m => cls (u (τ m)) * ξ) atTop (𝓝 ((φ 0 : ℂ) • (cls (if i then z' else z : P → ℝ) * -((fdeg n : ℂ)⁻¹ • η)))) := by
  obtain ⟨B', F, Z, u, c, a, a', st, e⟩ := g.hodge i φ
  obtain ⟨B, ⟨A, ent, v, rfl, -⟩, τ, T, l, t⟩ := k.multiplier _ st.tame st.eq
  have top := tendsto_atTop_mono (fun m => (le_big _).trans (l m)) tendsto_natCast_atTop_atTop
  have := ((hasRes ent T).add ((r.map (cls (if i then z' else z : P → ℝ) • .id ℂ _)).smul (φ 0 / fdeg n))).eq_zero B'.incl (F' := faces i F) (fun γ => by
    rw [tendsto_nhds_unique ((t (A γ)).congr fun _ => congrArg _ (v γ)) ((e γ).2.comp top), map_sub, ← Complex.coe_smul, map_smul, (e γ).1, map_smul, smul_comm]
    exact (sub_add_cancel (B'.incl (faces i F γ)) _).symm) fun L => (c.res_faces f a a' i L).1
  exact ⟨u, τ, st, l, by rw [mul_neg, smul_neg, mul_smul_comm, smul_smul, ← div_eq_mul_inv]; exact eq_neg_of_add_eq_zero_left this ▸ t _⟩

end Grand.Zero.Generates
