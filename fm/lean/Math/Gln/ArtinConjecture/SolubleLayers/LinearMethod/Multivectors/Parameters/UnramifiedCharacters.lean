import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
variable {p : ℕ} [hp : Fact p.Prime] (K : PField p) [FiniteDimensional ℚ_[p] K] {M : Type} [CommGroup M]

irreducible_def unif : ArtinSoluble.C.Rec.Unif p K := Classical.arbitrary _

def ϖ : Kˣ := .mk0 _ (unif K).ne

variable {K} {u : Kˣ}

def ord (u : Kˣ) : ℤ := ((unif K).exists_zpow u.ne_zero).choose

theorem norm_eq (u : Kˣ) : ‖u.1‖ = ‖(unif K).π‖ ^ ord u := ((unif K).exists_zpow u.ne_zero).choose_spec

theorem ord_eq_iff {n} : ord u = n ↔ ‖u.1‖ = ‖(unif K).π‖ ^ n := by
  rw [norm_eq, zpow_right_inj₀ (norm_pos_iff.2 (unif K).ne) (unif K).lt.ne]

theorem ord_mul (u v : Kˣ) : ord (u * v) = ord u + ord v := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq, zpow_add₀ (norm_ne_zero_iff.2 (unif K).ne)]

theorem ord_unif (lt : ‖u.1‖ < 1) (mx : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖u.1‖) : ord u = 1 := by
  rw [ord_eq_iff, zpow_one]; exact ((unif K).max _ lt).antisymm (mx _ (unif K).lt)

@[simp] theorem ord_ϖ : ord (ϖ K) = 1 := ord_unif (unif K).lt (unif K).max

theorem valuation_norm (u : Kˣ) : (Algebra.norm ℚ_[p] u.1).valuation = (unif K).f * ord u := by
  have := ClassFieldTheory₃.norm_norm u.1
  rw [Padic.norm_eq_zpow_neg_valuation (by simp), norm_eq, ← zpow_natCast, zpow_comm, zpow_natCast, eq_inv_of_mul_eq_one_left (unif K).norm_pow,
    inv_zpow', ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ (by exact_mod_cast hp.out.pos) (by exact_mod_cast hp.out.ne_one)] at this
  linarith

variable (K) in
def unr (α : M) : Kˣ →* M := .mk' (α ^ ord ·) fun _ _ => by rw [ord_mul, zpow_add]

@[simp] theorem unr_apply (α : M) : unr K α u = α ^ ord u := rfl

theorem unram_unr (α : M) : Unram (unr K α) := fun u h => by rw [unr_apply, ord_eq_iff.2 (h.trans (zpow_zero _).symm), zpow_zero]

theorem eq_zpow {η : Kˣ →* M} (h : Unram η) (u) : η u = η (ϖ K) ^ ord u := by
  rw [← map_zpow, ← div_eq_one, ← _root_.map_div]
  refine h _ ?_
  rw [Units.val_div_eq_div_val, norm_div, Units.val_zpow_eq_zpow_val, norm_zpow, ϖ, Units.val_mk0, ← norm_eq, div_self (norm_ne_zero_iff.2 u.ne_zero)]

theorem smooth_of_one {η : Kˣ →* M} (h : ∀ᶠ u in 𝓝 1, η u = 1) : IsLocallyConstant η :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    rw [← map_mul_left_nhds_one x, eventually_map]; exact h.mono fun u e => by simp [e]

theorem smooth_of_unram {η : Kˣ →* M} (h : Unram η) : IsLocallyConstant η := smooth_of_one ((LocalCharacterWeights.eventually_norm p K).mono h)

theorem smooth_of_fin {η : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsOfFinOrder η) : IsLocallyConstant η :=
  smooth_of_one (η := η.toMonoidHom) ((wt_eq_zero_iff (p := p) η).1 (wt_of_finOrder η h))

section
variable {k ι : Type} [Field k]

theorem lin {a : k} (h : a ≠ 0) : (1 - C a * X).natDegree = 1 ∧ (1 - C a * X).leadingCoeff = -a := by
  rw [show 1 - C a * X = C (-a) * X + C 1 by simp; ring]
  exact ⟨natDegree_linear (neg_ne_zero.2 h), leadingCoeff_linear (neg_ne_zero.2 h)⟩

theorem top {d} (α : Fin d → kˣ) : (∏ j, (1 - C (α j).1 * X)).natDegree = d ∧ (∏ j, (1 - C (α j).1 * X)).coeff d = (-1) ^ d * ∏ j, (α j).1 := by
  have l (j) := lin (α j).ne_zero
  have e : (∏ j, (1 - C (α j).1 * X)).natDegree = d := by
    rw [natDegree_prod _ _ fun j _ => ne_zero_of_natDegree_gt (n := 0) (l j).1.ge]; simp [l]
  have := leadingCoeff_prod .univ fun j => 1 - C (α j).1 * X
  rw [leadingCoeff, e] at this
  exact ⟨e, by simp [this, l, Finset.prod_neg]⟩

theorem root_iff (s : Finset ι) (α : ι → kˣ) (β : kˣ) : (∏ j ∈ s, (1 - C (α j).1 * X)).eval β.1⁻¹ = 0 ↔ ∃ j ∈ s, β = α j := by
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, eq_mul_inv_iff_mul_eq₀, Units.val_inj]
end

variable {l : Filter ℕ} [l.NeBot] {H : ℕ → ℂ_[p][X]} {d : ℕ} {α : Fin d → ℂ_[p]ˣ} (deg : ∀ᶠ m in l, (H m).natDegree = d)
  (lim : ∀ i, Tendsto (fun m => (H m).coeff i) l (𝓝 ((∏ j, (1 - C (α j).1 * X)).coeff i)))
include deg lim

theorem tendsto_eval {x : ℕ → ℂ_[p]} {y} (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun m => (H m).eval (x m)) l (𝓝 ((∏ j, (1 - C (α j).1 * X)).eval y)) := by
  rw [eval_eq_sum_range, (top α).1]
  exact (tendsto_finset_sum _ fun i _ => (lim i).mul (h.pow i)).congr' (deg.mono fun m e => by simp only [eval_eq_sum_range, e])

theorem exists_root (j) : ∃ x : ℕ → ℂ_[p], Tendsto x l (𝓝 (α j).1⁻¹) ∧ ∀ᶠ m in l, (H m).eval (x m) = 0 := by
  have : ∀ᶠ m in l, ∃ x, (H m).eval x = 0 ∧ ‖(α j).1⁻¹ - x‖₊ ^ d ≤ ‖(H m).eval (α j).1⁻¹ / (H m).coeff d‖₊ := deg.mono fun m e => by
    have s := IsAlgClosed.splits (H m)
    have c := s.natDegree_eq_card_roots.symm.trans e
    obtain ⟨x, r, mn⟩ := Multiset.exists_min_image (‖(α j).1⁻¹ - ·‖₊) (Multiset.card_pos.1 (j.pos.trans_eq c.symm))
    refine ⟨x, isRoot_of_mem_roots r, ?_⟩
    rw [s.eval_eq_prod_roots, show (H m).coeff d = (H m).leadingCoeff by rw [leadingCoeff, e], mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.2 (ne_zero_of_mem_roots r))]
    refine le_trans ?_ (map_multiset_prod (nnnormHom (α := ℂ_[p])) _).ge
    simpa [c] using Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 mn)
  obtain ⟨x, h⟩ := this.choice
  have z := (tendsto_eval deg lim (tendsto_const_nhds (x := (α j).1⁻¹))).div (lim d) (by simp [(top α).2, Finset.prod_eq_zero_iff])
  rw [(root_iff ..).2 ⟨j, by simp⟩, zero_div] at z
  refine ⟨x, Metric.tendsto_nhds.2 fun ε ε0 => ?_, h.mono fun _ => And.left⟩
  filter_upwards [h, Metric.tendsto_nhds.1 z _ (pow_pos ε0 d)] with m a b
  rw [dist_zero_right] at b
  rw [dist_eq_norm']
  exact lt_of_pow_lt_pow_left₀ d ε0.le (lt_of_le_of_lt a.2 b)

theorem exists_roots (inj : α.Injective) (one : ∀ᶠ m in l, (H m).coeff 0 = 1) : ∃ β : ℕ → Fin d → ℂ_[p]ˣ,
    (∀ j, Tendsto (β · j) l (𝓝 (α j))) ∧ ∀ᶠ m in l, H m = ∏ j, (1 - C (β m j).1 * X) := by
  have this (j) : ∃ β : ℕ → ℂ_[p]ˣ, Tendsto β l (𝓝 (α j)) ∧ ∀ᶠ m in l, (H m).eval (β m).1⁻¹ = 0 := by
    obtain ⟨x, t, r⟩ := exists_root deg lim j
    replace t := t.inv₀ (by simp)
    rw [inv_inv] at t
    obtain ⟨β, e⟩ := ((t.eventually_ne (α j).ne_zero).mono fun _ => Ne.isUnit).choice
    exact ⟨β, Units.isEmbedding_val₀.tendsto_nhds_iff.2 (t.congr' (e.mono fun _ => Eq.symm)), (e.and r).mono fun m h => by rw [h.1, inv_inv, h.2]⟩
  choose β t r using this
  have ne (i j) (n : i ≠ j) : ∀ᶠ m in l, β i m / β j m ≠ 1 := ((t i).div' (t j)).eventually_ne (div_ne_one.2 (inj.ne n))
  simp only [← eventually_all] at ne r
  refine ⟨fun m j => β j m, t, ?_⟩
  filter_upwards [ne, r, deg, one] with m ne r deg one
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := Fin.cons 0 fun j => (β j m).1⁻¹) (Fin.cons_injective_iff.2 ⟨by simp, fun i j e => ?_⟩)
    (Fin.cases ?_ fun j => (r j).trans ((root_iff _ (β · m) (β j m)).2 ⟨j, by simp⟩).symm) (by simp [deg, (top _).1])
  · exact by_contra fun n => ne i j n (div_eq_one.2 (Units.ext (inv_injective e)))
  · simpa [eval_prod, coeff_zero_eq_eval_zero] using one

end ArtinSoluble.L.Multivectors.Par
