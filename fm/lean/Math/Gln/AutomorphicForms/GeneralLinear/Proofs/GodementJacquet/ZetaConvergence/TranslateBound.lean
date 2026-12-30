import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem meas2 {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (F : X → GL (Fin n) K → ℂ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun p : X × Mx n K => ex0 (F p.1) p.2) := by
  set U : Set (X × Mx n K) := {p | IsUnit (of p.2)} with hUdef
  have hU : IsOpen U := by
    have : U = (fun p : X × Mx n K => (of p.2).det) ⁻¹' {0}ᶜ := by
      ext p; simp [U, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage (ZetaIntegrability.cont_det.comp continuous_snd)
  apply measurable_of_restrict_of_restrict_compl hU.measurableSet
  · have hc : Continuous (fun p : U => (⟨p.1.2, p.2⟩ : {x : Mx n K | IsUnit (of x)})) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have : U.domRestrict (fun p : X × Mx n K => ex0 (F p.1) p.2) =
        (Function.uncurry F) ∘ (fun p : U => (p.1.1, ((⟨p.1.2, p.2⟩ : {x : Mx n K | IsUnit (of x)}).2 : IsUnit (of p.1.2)).unit)) := by
      funext p
      show ex0 (F p.1.1) p.1.2 = F p.1.1 _
      unfold ex0
      rw [dif_pos (show IsUnit (of p.1.2) from p.2)]
    rw [this]
    exact (hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk (ZetaIntegrability.cont_unit.comp hc))).measurable
  · have : Uᶜ.domRestrict (fun p : X × Mx n K => ex0 (F p.1) p.2) = fun _ => 0 := by
      funext p
      show ex0 (F p.1.1) p.1.2 = 0
      unfold ex0
      rw [dif_neg (show ¬ IsUnit (of p.1.2) from p.2)]
    rw [this]; exact measurable_const

theorem sz_nn (u : GL (Fin n) K) : 0 ≤ sz u := le_trans zero_le_one (ZetaCutoffLimit.one_le_sz u)

theorem pt (f : GL (Fin n) K → ℂ) (A : ℝ) (p : ℕ) (hf : ∀ u, ‖f u‖ ≤ A * sz u ^ p) (φ : Mx n K → ℂ) (x : Mx n K) :
    ‖ex0 f x * φ x‖ ≤ A * ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x‖ := by
  unfold ex0
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sz_nn _)]
    calc ‖f h.unit‖ * ‖φ x‖ ≤ (A * sz h.unit ^ p) * ‖φ x‖ := mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
      _ = _ := by ring
  · simp

end

section
variable {k : Type} [Field k] [NumberField k]

theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

variable {K : Type} [NormedField K] [MeasurableSpace K] {m n : ℕ}

theorem bd (ht : AdelicHeightRules k n) {j : GL (Fin m) K →* G k n} {C1 : ℝ} {c : ℕ}
    (hc : ∀ x (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D x → hh (j x) ≤ C1 * D ^ c) {r : ℕ} {Φ : G k n → ℂ} (hΦ : HasModerateGrowthOfOrder r Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g u (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D u → ‖Φ (g * j u)‖ ≤ B * hh g ^ r * D ^ (c * r) := by
  obtain ⟨-, C0, hC0⟩ := hΦ
  have hh1 : ∀ g : G k n, 0 ≤ hh g := fun g => le_trans zero_le_one (ht.one g).1
  have hC0' : 0 ≤ C0 := by
    have h := hC0 1
    have h1 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le zero_lt_one (ht.one 1).1) r
    by_contra hn
    have hn := lt_of_not_ge hn
    have := mul_neg_of_neg_of_pos hn h1
    linarith [norm_nonneg (Φ 1)]
  have hC1 : 0 ≤ C1 := by
    have h := hc 1 (sz (1 : GL (Fin m) K)) (ZetaCutoffLimit.one_le_sz _) (ZetaCutoffLimit.bounded_by_size _)
    have h1 : 0 < sz (1 : GL (Fin m) K) ^ c := pow_pos (lt_of_lt_of_le zero_lt_one (ZetaCutoffLimit.one_le_sz _)) c
    by_contra hn
    have hn := lt_of_not_ge hn
    have := mul_neg_of_neg_of_pos hn h1
    linarith [(ht.one (j 1)).1]
  refine ⟨C0 * C1 ^ r, mul_nonneg hC0' (pow_nonneg hC1 r), fun g u D hD hB => ?_⟩
  have e1 : hh (g * j u) ≤ hh g * (C1 * D ^ c) :=
    le_trans ((ht.one g).2.2.2 (j u)) (mul_le_mul_of_nonneg_left (hc u D hD hB) (hh1 g))
  calc ‖Φ (g * j u)‖ ≤ C0 * hh (g * j u) ^ r := hC0 _
    _ ≤ C0 * (hh g * (C1 * D ^ c)) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh1 _) e1 r) hC0'
    _ = C0 * C1 ^ r * hh g ^ r * D ^ (c * r) := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end

end GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
