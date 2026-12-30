import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.CompactGroupCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField Filter Topology Matrix MeasureTheory Complex RamanujanSelberg
open scoped ComplexConjugate

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.Pair GeneralLinearForms.Descent
open Automorphic (IsChar isChar_iff)
namespace Rank
variable {K : Type} [Field K] [NumberField K] {φ ψ x : Pl K → ℂ} {N : ℝ}

theorem single (bφ : Bd φ) (bψ : Bd ψ) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ N) (h1 : HasMeanInnerProduct φ φ 1) (h2 : HasMeanInnerProduct ψ ψ 1) {a b c : ℕ} (ha : HasMeanInnerProduct φ ψ a) (hb : HasMeanInnerProduct x ψ b)
    (hc : HasMeanInnerProduct x φ c) (c0 : c ≠ 0) : a ≤ b := by
  have M := auxiliary_assembly_step_holds K
  have bx := M.bd x N hx
  have bw := bd_sub bφ bψ
  have hw := sub_l M bφ bψ bw (sub_r M bφ bφ bψ h1 ha) (sub_r M bψ bφ bψ (symm M ha) h2)
  have p := M.le _ _ _ _ (bd_const _) (bounded_mul_conj bw bw) (.of_forall fun v => by rw [zero_mul, mul_conj]; exact normSq_nonneg _) (M.mul _ _ 0 M.one) hw
  have b' := bd_smul (N ^ 2 : ℝ) (bounded_mul_conj bw bw)
  have l := M.le _ _ _ _ (bd_smul 2 (bounded_mul_conj bx bw)) (bd_add (bd_const 1) b') (hx.mono fun v hv => by
    have e := re_le_norm (x v * conj ((φ - ψ) v))
    rw [norm_mul, norm_conj] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_conj, add_re, one_re, ← ofReal_mul, ofReal_re, normSq_eq_norm_sq, two_mul]
    nlinarith [sq_nonneg (1 - N * ‖(φ - ψ) v‖), mul_le_mul_of_nonneg_right hv (norm_nonneg ((φ - ψ) v))])
    (M.mul _ _ 2 (sub_r M bx bφ bψ hc hb)) (M.add _ _ _ _ (bd_const 1) b' M.one (M.mul _ _ _ hw))
  have a1 : a ≤ 1 := by
    have : (a : ℝ) ≤ 1 := by simp at p; linarith
    exact_mod_cast this
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact b.zero_le
  · have : (2 * c : ℝ) ≤ 1 + 2 * b := by simp at l; linarith
    have : 2 * c ≤ 1 + 2 * b := by exact_mod_cast this
    omega

variable {R : Sys K → Prop} (L : Level K R) (nat : ∀ α β, R α → R β → ∃ n : ℕ, HasMeanInnerProduct (tr α) (tr β) n)
include L nat

theorem le_pair {ρ α : Sys K} (hρ : R ρ) (h1 : HasMeanInnerProduct (tr ρ) (tr ρ) 1) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ N) (xn : ∀ α, R α → ∃ n : ℕ, HasMeanInnerProduct x (tr α) n)
    (x0 : ¬HasMeanInnerProduct x (tr ρ) 0) (hα : R α) : ∃ a b : ℂ, HasMeanInnerProduct (tr ρ) (tr α) a ∧ HasMeanInnerProduct x (tr α) b ∧ a.re ≤ b.re := by
  have M := auxiliary_assembly_step_holds K
  have bd := fun β h => M.tm β (spl K R L β h).1
  obtain ⟨r, σ, hσ, e⟩ := (spl K R L α hα).2
  choose a ha using fun t => nat ρ _ hρ (hσ t).1
  choose b hb using fun t => xn _ (hσ t).1
  obtain ⟨c, hc⟩ := xn ρ hρ
  have bs := bd_sum Finset.univ (fun t => tr (σ t)) fun t _ => bd _ (hσ t).1
  refine ⟨_, _, congr M (bd ρ hρ) bs .rfl e.symm (sum_r M _ _ _ (bd ρ hρ) fun t _ => ⟨bd _ (hσ t).1, ha t⟩),
    congr M (M.bd x N hx) bs .rfl e.symm (sum_r M _ _ _ (M.bd x N hx) fun t _ => ⟨bd _ (hσ t).1, hb t⟩), ?_⟩
  simp only [re_sum, natCast_re]
  exact Finset.sum_le_sum fun t _ => Nat.cast_le.2 (single (bd ρ hρ) (bd _ (hσ t).1) hx h1 (hσ t).2 (ha t) (hb t) hc fun z => x0 (by simpa [z] using hc))

variable {G : Type} [Group G] [TopologicalSpace G] (π : L.H →ₜ* G) {u : Pl K → L.H} (hu : ∀ᶠ v in cofinite, L.IsFrob v (u v))
include hu

omit nat in
theorem rep {d : ℕ} {f : G → ℂ} (hf : IsChar d f) : ∃ α, R α ∧ tr α =ᶠ[cofinite] fun v => f (π (u v)) := by
  obtain ⟨σ, c, e⟩ := isChar_iff.1 hf
  obtain ⟨α, hα, h⟩ := L.param d ((⟨σ, c⟩ : Param G d).comp π)
  exact ⟨α, hα, (hu.and h).mono fun v ⟨a, b⟩ => (b _ a).symm.trans (e _)⟩

theorem mean_nat {d : ℕ} {f : G → ℂ} (hf : IsChar d f) : Bd (fun v => f (π (u v))) ∧ ∃ n : ℕ, HasDirichletMean₂ (fun v => f (π (u v))) n := by
  have M := auxiliary_assembly_step_holds K
  have bd := fun β h => M.tm β (spl K R L β h).1
  obtain ⟨α, hα, e⟩ := rep L π hu hf
  obtain ⟨β, hβ, e'⟩ := rep L π hu (d := 1) (f := 1) (isChar_iff.2 ⟨1, continuous_const, fun _ => by simp⟩)
  obtain ⟨n, h⟩ := nat α β hα hβ
  exact ⟨bounded_congr_cofinite (bd α hα) e, n, by simpa [HasMeanInnerProduct] using congr M (bd α hα) (bd β hβ) e e' h⟩

theorem integral_le [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {d : ℕ} {f : G → ℂ} (hf : IsChar d f) {c : ℂ} (hc : HasDirichletMean₂ (fun v => f (π (u v))) c) : (∫ g, f g ∂μ).re ≤ c.re := by
  have M := auxiliary_assembly_step_holds K
  obtain ⟨σ, cσ, e⟩ := isChar_iff.1 hf
  obtain ⟨r, k, τ, t, s⟩ := s_dec.2 G d ⟨σ, cσ⟩
  obtain rfl : f = fun g => ∑ i, (τ i g).val.trace := funext fun g => (e g).symm.trans (t g)
  choose b n hn using fun i => mean_nat L nat π hu (f := fun g => (τ i g).val.trace) (isChar_iff.2 ⟨(τ i).toMonoidHom, (τ i).continuous, fun _ => rfl⟩)
  have := M.sum _ Finset.univ _ _ fun i _ => ⟨b i, hn i⟩
  rw [Finset.sum_fn] at this
  rw [tendsto_nhds_unique hc this, integral_finsetSum (f := fun i g => (τ i g).val.trace) _ fun i _ =>
    integrable μ (continuous_subtype_val.comp (τ i).continuous).matrix_trace, re_sum, re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain z | z := schur μ (τ i) (s i).1
  · simp [z]
  · have h := hn i
    simp only [z] at h ⊢
    rw [tendsto_nhds_unique h (by simpa only [mul_one, HasDirichletMean₂] using M.mul _ _ (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ).trace M.one)]
    simp

end Rank
open Rank

theorem s_rank : St_rank := by
  intro K _ _ R L ρ x m N nat hρ h1 h xn x0
  have M := auxiliary_assembly_step_holds K
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have hx := h.mono fun _ h => h.2
  obtain ⟨d, π, hπ⟩ := L.absolute ρ hρ
  obtain ⟨u, hu⟩ := L.ex.choice
  obtain ⟨v, h2, h3, h4, h5⟩ := (hu.and (hπ.and h)).exists
  rw [← h3 _ h2, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin] at h4
  subst h4
  have N0 := (norm_nonneg _).trans h5
  let G : Type := unitaryGroup (Fin d) ℂ
  have : CompactSpace G := ArtinRepresentations₂.compactSpace
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let t : G → ℂ := fun g => g.val.trace
  let y : G → ℝ := fun g => ‖t g‖ ^ 2
  have ht : IsChar d t := isChar_iff.2 ⟨.id _, continuous_id, fun _ => rfl⟩
  have ty (g) : t g * conj (t g) = y g := by rw [mul_conj, normSq_eq_norm_sq]
  have hy (j : ℕ) : ∃ e, IsChar e fun g => ((y g ^ j : ℝ) : ℂ) := by
    induction j with
    | zero => exact ⟨1, isChar_iff.2 ⟨1, continuous_const, fun _ => by simp⟩⟩
    | succ j ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨_, (congrArg _ (funext fun g => ?_)).mp (he.mul (ht.mul ht.star))⟩
      rw [pow_succ, ofReal_mul, ← ty]; rfl
  choose e he using hy
  choose b n hn using fun j => mean_nat L nat π hu (he j)
  have tρ : tr ρ =ᶠ[cofinite] fun v => t (π (u v)) := (hu.and hπ).mono fun v ⟨a, b⟩ => by rw [tr, ← b _ a, ← trace_eq_sum_roots_charpoly]
  have bd := fun β h => M.tm β (spl K R L β h).1
  have step (j : ℕ) : (n (j + 1) : ℝ) ≤ N ^ 2 * n j := by
    obtain ⟨α, hα, eα⟩ := rep L π hu (ht.mul (he j))
    obtain ⟨a, c, ha, hc, le⟩ := le_pair L nat hρ h1 hx xn x0 hα
    have e1 : a = n (j + 1) := tendsto_nhds_unique (M.ae _ _ _ (bounded_mul_conj (bd ρ hρ) (bd α hα)) ((tρ.and eα).mono fun v ⟨p, p'⟩ => by
      simp only [p, p', Pi.mul_apply, map_mul, conj_ofReal, ← mul_assoc, ty, pow_succ', ofReal_mul]) ha) (hn (j + 1))
    have b' := bd_smul (N ^ 2 : ℝ) (b j)
    have l := M.le _ _ _ _ (bd_smul 2 (bounded_mul_conj (M.bd x N hx) (bd α hα))) (bd_add b' (b (j + 1))) ((hx.and eα).mono fun v ⟨hv, p⟩ => by
      have e := re_le_norm (x v * conj (tr α v))
      have Y : 0 ≤ y (π (u v)) ^ j := by positivity
      rw [norm_mul, norm_conj, show ‖tr α v‖ = ‖t (π (u v))‖ * y (π (u v)) ^ j by simp only [p, Pi.mul_apply, norm_mul, Complex.norm_of_nonneg Y]] at e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_re, ← ofReal_mul, ofReal_re, two_mul, pow_succ' (y _)]
      have := mul_le_mul_of_nonneg_right hv (mul_nonneg (norm_nonneg (t (π (u v)))) Y)
      have := mul_nonneg (sq_nonneg (N - ‖t (π (u v))‖)) Y
      generalize y (π (u v)) ^ j = Y at *
      simp only [y]
      linarith) (M.mul _ _ 2 hc) (M.add _ _ _ _ b' (b (j + 1)) (M.mul _ _ _ (hn j)) (hn (j + 1)))
    rw [e1, natCast_re] at le
    rw [two_mul, add_re, add_re, re_ofReal_mul, natCast_re, natCast_re] at l
    linarith
  have bound (j : ℕ) : (n j : ℝ) ≤ (N ^ 2) ^ j := by
    induction j with
    | zero =>
      have : (n 0 : ℂ) = 1 := tendsto_nhds_unique (hn 0) (by simpa only [pow_zero, ofReal_one, HasDirichletMean₂] using M.one)
      exact le_of_eq (by rw [pow_zero]; exact_mod_cast this)
    | succ j ih => rw [pow_succ']; exact (step j).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg N))
  have := le_of_moments μ (y := y) (continuous_subtype_val.matrix_trace.norm.pow 2) (fun g => sq_nonneg _) (sq_nonneg N) (fun j => by
    have := integral_le L nat π hu μ (he j) (hn j)
    rw [integral_complex_ofReal, natCast_re] at this
    exact this.trans (bound j)) 1
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg d) N0 two_ne_zero).1 (by simpa [y, t] using this)

end GeneralLinearForms.NoTransfers
