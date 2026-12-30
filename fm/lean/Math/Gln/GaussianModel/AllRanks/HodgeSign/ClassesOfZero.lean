import Gln.GaussianModel.AllRanks.Chart.Hodge
import Gln.GaussianModel.AllRanks.HodgeSign.ExactClass
import Gln.GaussianModel.AllRanks.Zeros.Defs

namespace Grand.HodgeSignConclusion

open Limit Tube Filter Grand.HodgeSignConclusion.Frame

open scoped SchwartzMap

variable {n M : ℕ} [HasField n] [NeZero M] {P ι : Type} [Setting n P] {R r : ι → ℝ} {ξ : Class P} {φ : ι → 𝓢(Euc (Fin n), ℝ)}

theorem hodge_of_far {three : 3 ≤ (Window.sym M).size} (h : Zero.IsFar three ξ) : ∃ η, Explicit (frank n - 1) η ∧ Hodge M ξ η := by
  obtain ⟨η, e, first, second⟩ := h.hodge
  refine ⟨η, e, fun {ι R u} m t => ?_, fun {ι R φ} S b => ?_, fun {ι R φ} S b => ?_⟩
  · obtain ⟨J, bJ, J1, t⟩ := t.excess' fun _ => z_nonneg
    have h0 (i) (p : P) := mul_nonneg (zero_le_one.trans (J1 i)) (z_nonneg p)
    have c : Mild R _ := BoundedTame.clip (tame_z.bounded.mul bJ) m
    refine ((h.vertical c bJ fun i p _ => abs_clip_le (h0 i p)).add (h.explicit.negligible_mul (.sym M) (m.sub c)
      (thin_zero_iff.1 ((t.mono (by simp)).le fun i p _ => (abs_sub_clamp (h0 i p)).le)))).congr fun i => ?_
    rw [cl_sub (m.tame i) (c.tame i)]; ring
  · have m := (basic_basicCut (n := n) (N := fun _ => .sym M) (k := fun _ => 0) (a := fun _ => 0) (.const _) ((Bounded.self.big.pow S).max Bounded.self.big)
      (.const _) (.const _)).bounded_hodge P b
    exact ⟨_, m, fun i p o => inReach_zero.hodge_eq (Omega_mono (le_sup_left.trans le_reach) o) _,
      first b m (.of_eq_zero fun i p o => sub_eq_zero.2 (inReach_zero.hodge_eq (Omega_mono (le_sup_right.trans le_reach) o) _))⟩
  · replace b : ∀ l, Bounded R fun i => Schwartz.size l (twistS (φ i)) := by simpa using b
    obtain ⟨u, m, e⟩ := multiplier_hodge' P (M := fun _ => M) (k := fun _ => 0) (.const _) (.const _) ((Bounded.self.big.pow S).max Bounded.self.big) b
    exact ⟨u, m, fun i p o => by rw [e i p (Omega_mono le_sup_left o), firstClass, chain_mirror, hodge_fmirror]; rfl,
      by simpa using second b m (.of_eq_zero fun i p o => sub_eq_zero.2 (e i p (Omega_mono le_sup_right o)))⟩

theorem lives_fibre {D : ι → P → ℝ} {U : ι → Set P} (m : Mild R D) (h : Thin R (fun i => (U i)ᶜ) 0 D) :
    Lives R (fun i => {p | z p = 0} ∩ U i) fun i => cls (z : P → ℝ) * cls (D i) := fun u mu t => by
  refine (negligible_smul (.const (Real.log (2 : ℕ) : ℂ)⁻¹) (lives_mul (mild_const (isConvex_fibreWeight 2).tame) m
    (.of_eq_zero fun _ p h => (mul_eq_zero.1 ((chain p).z_mul_fibreWeight 2)).resolve_left h) h mu t)).congr fun i => ?_
  beta_reduce
  rw [class_fibreWeight two_ne_zero, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by norm_num))]

theorem Base.local_of_label (B : Base P) {k : ℕ} {W : Index n (.sym B.M) → Jet 2 (Zero.Mat n)} (bW : Bounded (fun a => (Chart.of B.three a).height) W)
    (label : ∀ (a) (D : P → ℂ) (x : P → ℝ), (Chart.of B.three a).Supports D → Tame x → (∀ p, z p = 0 → D p ≠ 0 → x p = (chain p).total (.sym B.M) (exactCut _ 0 0)) →
      cls D * ξ = cls (z : P → ℝ) * cls (fun p => Zero.value (.of B.three a) (W a) p * D p) * cls x ^ k) : B.frame.Local R k ξ := fun T => by
  obtain ⟨r, br, cover⟩ : ∃ r : ι → ℝ, Bounded R r ∧ ∀ i p, B.frame.reach T R i p ≤ ∑ a ∈ indices n _ (r i), (Chart.of B.three a).time (chain p) :=
    ⟨_, (Bounded.const 2).mul (Bounded.self.big.pow T), fun i p => stay_le_sum B.three _ _⟩
  obtain ⟨T', l⟩ := ((Bounded.const 2).mul br).exists_le
  have bh : Bounded (fun a : Σ i, indices n (.sym B.M) (r i) => R a.1) fun a => ((atlas n).box a.2.1.1).height :=
    (br.comp Sigma.fst).of_nonneg (fun a => zero_le_one.trans (Box.one_le _)) fun a => mem_indices.1 a.2.2
  have bU := (Chart.isBounded_of B.three).reindex (fun a : Σ i, indices n (.sym B.M) (r i) => a.2.1) bh
  replace bW := (bW.comp fun a : Σ i, indices n (.sym B.M) (r i) => a.2.1).trans bh
  let E (f : ℂ → ℝ) (i : ι) (p : P) := ∑ a ∈ indices n _ (r i), (Chart.of B.three a).time (chain p) * f (Zero.value (.of B.three a) (W a) p)
  have near {f : ℂ → ℝ} (s : Smooth (fun a : Σ i, indices n (.sym B.M) (r i) => R a.1) (fun a => (atlas n).box a.2.1.1) fun a x => f (W a.2.1 (Matrix.of.symm x.g))) :
      Near (B.frame.standard 1 R) (E f) := by
    refine (near_fibre (B.near_weight 1 (bU.exceptional s)).1 (by simpa using bounded_indices (N := fun _ => .sym B.M) (.const _) br)).congr fun i p => ?_
    refine (Finset.sum_coe_sort ..).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    simpa [Zero.value, Chart.E_comp_g _ fun g => f (W a (Matrix.of.symm g))] using
      ((Chart.of B.three a.1).total_weight_mul (fun x => f (W a (Matrix.of.symm x.g))) 1 (chain p)).symm
  obtain ⟨C, hC⟩ := bW
  have le {f : ℂ → ℝ} (h : ∀ x, |f x| ≤ ‖x‖) (i p) : |E f i p| ≤ big (R i) ^ C * E 1 i p := by
    grw [Finset.mul_sum, Finset.abs_sum_le_sum_abs]
    refine Finset.sum_le_sum fun a m => ?_
    grw [abs_mul, h, Zero.value, Jet.norm_apply_le, hC ⟨i, a, m⟩, abs_of_nonneg (Chart.time_nonneg _ _)]
    simp [mul_comm]
  have lE (i p) : B.frame.reach T R i p ≤ E 1 i p := by simpa [E] using cover i p
  have E0 (i p) := (B.frame.reach_nonneg ..).trans (lE i p)
  have tE : Thin R all (B.frame.reach T' R) (E 1) := .of_nonneg E0 fun i p => le_trans (by simp [E]) ((sum_le_stay B.three _ _).trans (stay_mono (l i)))
  have nE := near (f := 1) (.const (.const 1))
  have n₁ := near (Zero.smooth_jet _ (.intro C hC) Complex.reCLM)
  have n₂ := near (Zero.smooth_jet _ (.intro C hC) Complex.imCLM)
  refine ⟨T', _, _, _, _, nE, n₁, n₂, Bounded.self.big.pow C, tE, lE, le Complex.abs_re_le_norm, le Complex.abs_im_le_norm, fun D y J mD my bJ lD ey => ?_⟩
  obtain ⟨x, mx, ex⟩ : ∃ x : ι → P → ℝ, Mild R x ∧ ∀ i, ∀ p ∈ B.frame.tube T' R i, x i p = B.frame.x p :=
    (B.hodge.first (φ := fun _ => Entry.round _ 1) T' fun _ => .const _).imp fun _ h => ⟨h.1, h.2.1⟩
  have zero {i p} (h : E 1 i p = 0) : D i p = 0 := by simpa [h] using lD i p
  have out {i p} (h : p ∉ B.frame.tube T' R i) : D i p = 0 :=
    zero ((E0 i p).antisymm' (le_trans (by simp [E]) (((sum_le_stay B.three _ _).trans (stay_mono (l i))).trans (stay_eq_zero h).le)))
  have swap {f : ℂ → ℝ} (m : Mild R (E f)) (h : ∀ x, |f x| ≤ ‖x‖) :=
    (lives_fibre (U := B.frame.tube T' R) (BoundedTame.mul_div mD m nE.1 E0 bJ (Bounded.self.big.pow C) lD (le h)) (.of_eq_zero fun i p h => by simp [out h])).prod
      (k := k) (fun _ => mx) (fun _ => my) fun _ => Thin.congr_on (Thin.neg ey) fun i p h => by rw [ex i p h.2, neg_sub]
  refine ((swap n₁.1 Complex.abs_re_le_norm).add (negligible_smul (.const Complex.I) (swap n₂.1 Complex.abs_im_le_norm))).congr fun i => ?_
  have part (a) (m : a ∈ indices n _ (r i)) : (Chart.of B.three a).Supports fun p : P => D i p * (Chart.of B.three a).time (chain p) / E 1 i p := by
    refine ⟨Tame.mul_div (E := E 1 i) (M' := 1) (mD.tame i) (Chart.tame_time P _) (nE.1.tame i) (E0 i) (lD i) fun p => ?_, |J i|, fun p => ?_⟩
    · simpa [E, abs_of_nonneg (Chart.time_nonneg _ _)] using Finset.single_le_sum (fun a _ => (Chart.of B.three a).time_nonneg (chain p)) m
    · rw [mul_div_right_comm, norm_mul, Real.norm_of_nonneg (Chart.time_nonneg _ _), norm_div, Real.norm_of_nonneg (E0 i p)]
      exact mul_le_mul_of_nonneg_right (div_le_of_le_mul₀ (E0 i p) (abs_nonneg _) ((lD i p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (E0 i p)))) (Chart.time_nonneg _ _)
  have sum := Finset.sum_congr rfl fun a m => label a _ (x i) (part a m).ofReal (mx.tame i) fun p s ne =>
    (ex i p (by_contra fun h => ne (by simp [out h]))).trans (B.x_of_sharp s)
  have tame (a m) := ((Zero.isLabel_value (.of B.three a) (W a)).mul (part a m).ofReal).tame
  simp only [← Finset.sum_mul, ← Finset.mul_sum, cls_ofReal] at sum
  rw [← cls_sum fun a m => (part a m).tame, ← cls_sum tame, (Tame.sum tame).cls_parts, cls_congr (v := D i) fun p => ?_] at sum
  · rw [sum]
    simp only [Fin.prod_const, map_sum, RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Algebra.smul_def]
    have e (f : ℂ → ℝ) (p) : ∑ a ∈ indices n _ (r i), f (Zero.value (.of B.three a) (W a) p) * (D i p * (Chart.of B.three a).time (chain p) / E 1 i p) = D i p * E f i p / E 1 i p := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e, RCLike.ofReal_real_eq_id, id, show ⇑Complex.reCLM = Complex.re from rfl, show ⇑Complex.imCLM = Complex.im from rfl]
    ring
  · simpa [E, ← Finset.sum_div, ← Finset.mul_sum] using mul_div_cancel_of_imp (zero (i := i) (p := p))

theorem Base.local_of_labelled (B : Base P) : Zero.Labelled B.three ξ → B.frame.Local R (frank n - 1) ξ := fun ⟨_, a, b⟩ => B.local_of_label a b

end Grand.HodgeSignConclusion
