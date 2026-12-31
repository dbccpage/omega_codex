import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.Truncation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.CommutingOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound

theorem ord_uniq {c : ℤ → ℂ} {a b : ℤ} (ha : Ord c a) (hb : Ord c b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (ha.2 (-b) (by omega)) hb.1
  · exact h
  · exact absurd (hb.2 (-a) (by omega)) ha.1

section tw
variable {H : Type} [Group H]
def tw (a b : H) (ν : H →₀ ℂ) : H →₀ ℂ := ν.mapDomain fun y => a * y * b

theorem act_tw (a b : H) (ν : H →₀ ℂ) (φ : H → ℂ) (g : H) : act (tw a b ν) φ g = act ν (fun x => φ (x * b)) (g * a) := by
  unfold act tw
  rw [Finsupp.sum_mapDomain_index (by intro y; rw [zero_mul]) (by intro y c c'; rw [add_mul])]
  simp only [mul_assoc]

theorem tw_supp {P : H → Prop} (hP : ∀ x y, P x → P y → P (x * y)) {a b : H} (ha : P a) (hb : P b) {ν : H →₀ ℂ} (h : ∀ y ∈ ν.support, P y) :
    ∀ y ∈ (tw a b ν).support, P y := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact hP _ _ (hP _ _ ha (h z hz)) hb

theorem act_sub (μ μ' : H →₀ ℂ) (θ : H → ℂ) (g : H) : act (μ - μ') θ g = act μ θ g - act μ' θ g := by
  simp only [GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.act_lc, map_sub]

theorem act_zero (θ : H → ℂ) : act (0 : H →₀ ℂ) θ = 0 := by funext g; simp [act]
end tw

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem act_mem_translateSpan₂ {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (hψ : ψ ∈ spn S φ) {ν : G k n →₀ ℂ} (h : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) : act ν ψ ∈ spn S φ := by
  have e : act ν ψ = ∑ y ∈ ν.support, ν y • GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.RightTranslationMap₂ y ψ := by
    funext g; simp [act, Finsupp.sum, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.rightTranslation_mem_span_translates hψ (h y hy))

theorem diagonal_conj₂ (hb : St_bas) (hc : St_cmp) (v : Pl k) {t t' : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t')
    (g : GL (Fin n) (v.adicCompletion k)) (s s' : Fin n → v.adicCompletion k) (hg : g.val = diagonal s) (hg' : (g⁻¹).val = diagonal s') {B : ℝ}
    (hB : ∀ a b, ‖s a‖ * ‖s' b‖ ≤ B) (hBt : B * ‖t'‖ ≤ ‖t‖) (ht : ‖t‖ ≤ 1) : g * κ * g⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have key : ∀ z ∈ PrincipalCongruenceSubgroup₉ v n t', ∀ a b, ‖((g * z * g⁻¹).val - 1) a b‖ ≤ ‖t‖ := by
    intro z hz a b
    have e : (g * z * g⁻¹).val - 1 = g.val * (z.val - 1) * (g⁻¹).val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [e, hg, hg', mul_diagonal, diagonal_mul, norm_mul, norm_mul]
    calc ‖s a‖ * ‖(z.val - 1) a b‖ * ‖s' b‖ = (‖s a‖ * ‖s' b‖) * ‖(z.val - 1) a b‖ := by ring
      _ ≤ B * ‖t'‖ := mul_le_mul (hB a b) (hz.2 a b) (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hB a b))
      _ ≤ ‖t‖ := hBt
  have e : (g * κ * g⁻¹).inv = (g * κ⁻¹ * g⁻¹).val := by
    have : (g * κ * g⁻¹)⁻¹ = g * κ⁻¹ * g⁻¹ := by group
    rw [← this]; rfl
  refine ⟨((hc k n).ko v _).2 fun a b => ⟨GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.le1 hb v _ (fun a b => (key κ h a b).trans ht) a b, ?_⟩, key κ h⟩
  rw [e]
  exact GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.le1 hb v _ (fun a b => (key _ (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.Kl_inv hb hc v h) a b).trans ht) a b

theorem chr (hb : St_bas) (hd : St_dif) (hq : NumberFieldPlaces.St_q1) (hch : LocalZetaFunction.St_chr) {v : Pl k} {c₀ : k} (hU : IsUnramifiedCharacterOff c₀ {v}ᶜ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    ∃ d : ℕ, Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖(ϖ.val ^ d)⁻¹‖ ∧ ‖pv v (algebraMap k (Ad k) c₀)‖ = ‖(ϖ.val ^ d)⁻¹‖ := by
  obtain ⟨D, hD⟩ := hd k
  have hn : ‖pv v (algebraMap k (Ad k) c₀)‖ = ‖pv v D.val‖ := hU.2 D hD v (by simp)
  have hD0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  set C := pv v (algebraMap k (Ad k) c₀) with hC
  have C0 : C ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hD0
  have C1 : 1 ≤ ‖C‖ := by
    have h1 : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    have h2 := hD.2.1 v
    rw [hn]
    nlinarith [norm_nonneg (pv v D.val), norm_nonneg (pv v (D⁻¹).val)]
  have q2 : (2 : ℝ) ≤ q v := (hq k).1 v
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, ‖C‖ = q v ^ d := by
    have hv : Valued.v C ≠ 0 := (Valuation.ne_zero_iff _).2 C0
    have h1 : ‖C‖ = q v ^ (-(-(WithZero.log (Valued.v C)))) := (((hb k).nrm v C).2.1 _).1 (by rw [neg_neg, WithZero.exp_log hv])
    rw [neg_neg] at h1
    have h2 : 0 ≤ WithZero.log (Valued.v C) := by
      by_contra h
      have := zpow_lt_one_of_neg₀ (by linarith : (1 : ℝ) < q v) (not_le.1 h)
      linarith
    refine ⟨(WithZero.log (Valued.v C)).toNat, ?_⟩
    rw [h1, ← zpow_natCast, Int.toNat_of_nonneg h2]
  have e : ‖(ϖ.val ^ d)⁻¹‖ = ‖C‖ := by
    rw [norm_inv, norm_pow, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ, inv_pow, inv_inv, hd']
  refine ⟨d, ?_, e.symm⟩
  rw [e]
  obtain ⟨ρ, hρ⟩ := hch k v
  have key : ∀ z, algebraMap k (Ad k) c₀ * ev v z = ev v (C * z) := by
    intro z
    refine (hb k).ext _ _ ?_ fun w => ?_
    · rw [map_mul, ((hb k).ev v _).1, ((hb k).ev v _).1, mul_zero]
    · rw [map_mul]
      by_cases hw : w = v
      · subst hw; rw [((hb k).ev w _).2.1, ((hb k).ev w _).2.1]
      · rw [((hb k).ev v _).2.2 w hw, ((hb k).ev v _).2.2 w hw, mul_zero]
  have df := fun s => GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.dif_iff hb hd hU s
  simp only [key] at df
  refine ⟨by linarith, hρ.add, fun x hx => ?_, fun x hx => ?_⟩
  · have := (df (C⁻¹ * x)).2 (by rw [norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith)]; linarith) 1 (by rw [norm_one])
    rwa [mul_one, mul_inv_cancel_left₀ C0] at this
  · have h : ¬ ‖C⁻¹ * x‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith)]; linarith
    rw [← df] at h
    push Not at h
    obtain ⟨y, y1, y2⟩ := h
    refine ⟨y, y1, ?_⟩
    rwa [← mul_assoc, mul_inv_cancel_left₀ C0] at y2

end GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
