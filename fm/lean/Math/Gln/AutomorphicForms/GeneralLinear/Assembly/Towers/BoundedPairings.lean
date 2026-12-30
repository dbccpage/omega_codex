import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans

namespace Pair
variable {k : Type} [Field k] [NumberField k] {φ φ' ψ ψ' : Pl k → ℂ} {c d : ℂ}

omit [NumberField k] in
theorem bd_const (a : ℂ) : Bd fun _ : Pl k => a := ⟨‖a‖, fun _ => le_rfl⟩
omit [NumberField k] in
theorem bd_add : Bd φ → Bd ψ → Bd (φ + ψ) := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun v => (norm_add_le _ _).trans (add_le_add (h v) (h' v))⟩
omit [NumberField k] in
theorem bd_smul (a : ℂ) : Bd φ → Bd (a • φ) := fun ⟨C, h⟩ => ⟨‖a‖ * C, fun v => by
  rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)⟩
omit [NumberField k] in
theorem bd_sub : Bd φ → Bd ψ → Bd (φ - ψ) := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun v => (norm_sub_le _ _).trans (add_le_add (h v) (h' v))⟩
omit [NumberField k] in
theorem bounded_mul_conj : Bd φ → Bd ψ → Bd fun v => φ v * conj (ψ v) := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C * D, fun v => by
  rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (h v) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h v))⟩
omit [NumberField k] in
theorem bd_sum {ι : Type} (s : Finset ι) (f : ι → Pl k → ℂ) (h : ∀ i ∈ s, Bd (f i)) : Bd (∑ i ∈ s, f i) :=
  Finset.sum_induction f Bd (fun _ _ => bd_add) (bd_const 0) h

theorem unique (h : HasMeanInnerProduct φ ψ c) (h' : HasMeanInnerProduct φ ψ d) : c = d := tendsto_nhds_unique h h'

variable (M : PlaceMeanRules k)
include M

theorem symm (h : HasMeanInnerProduct φ ψ c) : HasMeanInnerProduct ψ φ (conj c) := by
  have := M.star _ _ h
  simpa [HasMeanInnerProduct, mul_comm] using this
theorem add_l (b : Bd φ) (b' : Bd φ') (bψ : Bd ψ) (h : HasMeanInnerProduct φ ψ c) (h' : HasMeanInnerProduct φ' ψ d) : HasMeanInnerProduct (φ + φ') ψ (c + d) := by
  have := M.add _ _ _ _ (bounded_mul_conj b bψ) (bounded_mul_conj b' bψ) h h'
  unfold HasMeanInnerProduct
  convert this using 1
  ext v; simp [add_mul]
theorem add_r (b : Bd φ) (bψ : Bd ψ) (bψ' : Bd ψ') (h : HasMeanInnerProduct φ ψ c) (h' : HasMeanInnerProduct φ ψ' d) : HasMeanInnerProduct φ (ψ + ψ') (c + d) := by
  simpa using symm M (add_l M bψ bψ' b (symm M h) (symm M h'))
theorem smul_l (a : ℂ) (h : HasMeanInnerProduct φ ψ c) : HasMeanInnerProduct (a • φ) ψ (a * c) := by
  have := M.mul _ _ a h
  simpa [HasMeanInnerProduct, mul_assoc] using this
theorem smul_r (a : ℂ) (h : HasMeanInnerProduct φ ψ c) : HasMeanInnerProduct φ (a • ψ) (conj a * c) := by
  simpa using symm M (smul_l M a (symm M h))
theorem sub_l (b : Bd φ) (b' : Bd φ') (bψ : Bd ψ) (h : HasMeanInnerProduct φ ψ c) (h' : HasMeanInnerProduct φ' ψ d) : HasMeanInnerProduct (φ - φ') ψ (c - d) := by
  simpa [sub_eq_add_neg] using add_l M b (bd_smul (-1) b') bψ h (smul_l M (-1) h')
theorem sub_r (b : Bd φ) (bψ : Bd ψ) (bψ' : Bd ψ') (h : HasMeanInnerProduct φ ψ c) (h' : HasMeanInnerProduct φ ψ' d) : HasMeanInnerProduct φ (ψ - ψ') (c - d) := by
  simpa using symm M (sub_l M bψ bψ' b (symm M h) (symm M h'))
theorem sum_l {ι : Type} (s : Finset ι) (f : ι → Pl k → ℂ) (a : ι → ℂ) (bψ : Bd ψ) (h : ∀ i ∈ s, Bd (f i) ∧ HasMeanInnerProduct (f i) ψ (a i)) :
    HasMeanInnerProduct (∑ i ∈ s, f i) ψ (∑ i ∈ s, a i) := by
  have := M.sum ι s (fun i v => f i v * conj (ψ v)) a fun i hi => ⟨bounded_mul_conj (h i hi).1 bψ, (h i hi).2⟩
  unfold HasMeanInnerProduct
  convert this using 1
  ext v; simp [Finset.sum_mul]
theorem sum_r {ι : Type} (s : Finset ι) (f : ι → Pl k → ℂ) (a : ι → ℂ) (b : Bd φ) (h : ∀ i ∈ s, Bd (f i) ∧ HasMeanInnerProduct φ (f i) (a i)) :
    HasMeanInnerProduct φ (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  simpa using symm M (sum_l M s f (fun i => conj (a i)) b fun i hi => ⟨(h i hi).1, symm M (h i hi).2⟩)
theorem congr (b : Bd φ) (bψ : Bd ψ) (e : φ =ᶠ[cofinite] φ') (e' : ψ =ᶠ[cofinite] ψ') (h : HasMeanInnerProduct φ ψ c) : HasMeanInnerProduct φ' ψ' c :=
  M.ae _ _ _ (bounded_mul_conj b bψ) (by filter_upwards [e, e'] with v h1 h2; rw [h1, h2]) h
theorem sq_le {C : ℝ} (hC : ∀ᶠ v in cofinite, ‖φ v‖ ≤ C) (h : HasMeanInnerProduct φ φ c) : c.re ≤ C ^ 2 := by
  have b := M.bd φ C hC
  have := M.le _ (fun _ => ((C ^ 2 : ℝ) : ℂ) * 1) c _ (bounded_mul_conj b b) (bd_const _) ?_ h (M.mul _ _ _ M.one)
  · rwa [mul_one, ofReal_re] at this
  filter_upwards [hC] with v hv
  rw [mul_one, ofReal_re, mul_conj, ofReal_re, normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem major {ρ x y : Pl k → ℂ} {Y N : ℂ} (bρ : Bd ρ) (bx : Bd x) (bY : Bd y) (hρ : HasMeanInnerProduct ρ ρ 1) (hx : HasMeanInnerProduct x x 1) (hxy : HasMeanInnerProduct x y 0) (hy : HasMeanInnerProduct y y Y)
    (hN : HasMeanInnerProduct ρ (x + y) N) (h1 : 1 ≤ N.re) :
    ∃ ψ d, Bd ψ ∧ (∀ v, ‖(ρ - x) v * conj ((ρ - x) v)‖ ≤ (ψ v).re) ∧ HasDirichletMean₂ ψ d ∧ d.re ≤ 4 * Y.re := by
  have bz := bd_add bx bY
  have bw := bd_sub bρ bz
  have hz := add_l M bx bY bz (add_r M bx bx bY hx hxy) (add_r M bY bx bY (symm M hxy) hy)
  have hw := sub_l M bρ bz bw (sub_r M bρ bρ bz hρ hN) (sub_r M bz bρ bz (symm M hN) hz)
  refine ⟨_, _, bd_smul 2 (bd_add (bounded_mul_conj bw bw) (bounded_mul_conj bY bY)), fun v => ?_, M.mul _ _ 2 (M.add _ _ _ _ (bounded_mul_conj bw bw) (bounded_mul_conj bY bY) hw hy), ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, mul_conj, smul_eq_mul, norm_real, Real.norm_of_nonneg (normSq_nonneg _)]
    have : (2 * ((normSq (ρ v - (x v + y v)) : ℂ) + (normSq (y v) : ℂ))).re = 2 * (normSq (ρ v - (x v + y v)) + normSq (y v)) := by simp
    rw [this]
    simp only [normSq_apply, sub_re, add_re, sub_im, add_im]
    nlinarith [sq_nonneg ((ρ v).re - (x v).re - 2 * (y v).re), sq_nonneg ((ρ v).im - (x v).im - 2 * (y v).im)]
  · simp
    linarith
end Pair

end GeneralLinearForms.LanglandsGroupStatements
