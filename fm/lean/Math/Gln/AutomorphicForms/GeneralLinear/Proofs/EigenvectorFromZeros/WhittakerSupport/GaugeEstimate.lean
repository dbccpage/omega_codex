import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.ProductBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem gauge (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (hp : St_psi) (hd : St_dif) (hC : EisensteinSums.MirabolicCoefficientProperties) (hm : St_mat) (ht : AdelicHeightRules k (m + 1))
    (hht : GammaMultiplicativity.DiagonalElementHeightBound) {c : k} (c0 : c ≠ 0) (h1 : CoefficientOperatorProperties k (m + 1) c) {F Θ : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F)
    (cen : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (m + 1) z * g) = w * F g) {M₁ : (Ad k)ˣ} (l : Lev Set.univ M₁ F) {S : Finset (Pl k)} {aw : G k m → ℂ}
    (hw : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 F (uh h * y) = aw h * co c 0 Θ y)
    (cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x)
    (cΘ : Continuous Θ) (iΘ : IsInvariantRationalUnipotentFromRow (m + 1) Θ) {r : ℕ} {Cθ : ℝ} (hΘ : ∀ g, ‖co c 0 Θ g‖ ≤ Cθ * hh g ^ r) {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) :
    IsGaugeDominated (TranslatedWhittakerRestriction c F g) := by
  have M := hm (Ad k) (m + 1)
  have M' := hm (Ad k) m
  obtain ⟨e, e', hh'⟩ := hht k (m + 1)
  obtain ⟨M₀, iM, hs⟩ := exists_denominator_roots_of_whittaker_ne_zero A hc hp hd hC M M' c0 h1 cF iF l g
  obtain ⟨w, h₁, y₀, a1, a2, a3, hf⟩ := fact A hc hc' hp hC M M' h1 cF iF cen hg
  obtain ⟨K, K0, hK⟩ := awK hp hC M M' cF iF hw cpt
  obtain ⟨Ch, hCh⟩ := hh' M₀
  refine ⟨continuous_translatedWhittakerRestriction hC c cF iF g, (e' * r : ℝ), fun C₀ N => ?_⟩
  obtain ⟨R, R0, hR⟩ := inf_bd A hm cpt h₁ C₀
  have p : ∀ g : G k (m + 1), 0 ≤ hh g := fun g => zero_le_one.trans (ht.one g).1
  have py := p y₀
  set c₂ : ℝ := (1 + ‖pinf ((1 : (Ad k)ˣ)).val‖) ^ e * Real.exp (-e' * ln (1 : (Ad k)ˣ)) with hc2
  have c20 : 0 ≤ c₂ := by positivity
  refine ⟨M₀, ‖w‖ * (K * (|Cθ| * (9 * hh y₀) ^ r * ((|Ch| * c₂) ^ r * ((1 + R) ^ (e * r + N)) ^ m))), fun y t o hy ho => ?_⟩
  have G0 : 0 ≤ ∏ i, gz N M₀ (rt t i).val * Real.exp (-(e' * r : ℝ) * ln (rt t i)) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (decayFunction_nonneg _ _ _) (Real.exp_pos _).le
  by_cases ne : TranslatedWhittakerRestriction c F g (y * dg t * o) = 0
  · rw [ne, norm_zero]
    exact mul_nonneg (by positivity) G0
  obtain ⟨hS, hO, s1, s2, s3, es⟩ := split hc' S (y * dg t * o)
  have io := io_of_mem_Om ho
  have I := hs y o t hy io ne
  have op : IsPartAwayFromPlaces S (y * dg t * o) hO := es ▸ op_split s1 s2 s3
  have n1 := hf hS hO s1 s2 s3
  rw [← es] at n1
  have on : OnI S (hS * h₁) := fun u hu => by rw [map_mul, s1 u hu, a1 u hu, one_mul]
  have o2 : Ofs S (uh hO * y₀) := fun u hu => by rw [map_mul, localComponent_adelicBlockEmbed₂, s2 u hu, a2 u hu]; simp
  have o3 : glInfiniteComponent (uh hO * y₀) = 1 := by rw [map_mul, archComponent_adelicBlockEmbed, s3, a3]; simp
  rw [hw _ _ on o2 o3] at n1
  have awne : aw (hS * h₁) ≠ 0 := fun z => ne (norm_eq_zero.1 (by rw [n1, z]; simp))
  have X := hR y o hS t hy (fun i j => ⟨(ho i j).1.1, (ho i j).2.1⟩) (by rw [es, map_mul, s3, mul_one]) on awne
  have T := th_bd A hc hc' hp hC ht M M' cΘ iΘ hΘ S y₀ y o hO t hy io op
  have H := hCh (ex1 t) (Fin.lastCases (by rw [root_extendByOne_last]; simpa using iM) (fun i => by rw [rt_ex1_castSucc]; exact I i))
  rw [Fin.prod_univ_castSucc] at H
  simp only [rt_ex1_castSucc, root_extendByOne_last] at H
  have E := prod_one_add_pow_mul_exp_pow_le (e := e) (r := r) (N := N) (e' := e') (R := R) (fun i => ‖pinf (rt t i).val‖) (fun i => ln (rt t i))
    (fun i => gz N M₀ (rt t i).val) (fun i => norm_nonneg _) X (fun i => by rw [gz, if_pos (I i)])
  have P0 : 0 ≤ ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i))) := Finset.prod_nonneg fun i _ => by positivity
  have H2 : hh (dg (ex1 t) : G k (m + 1)) ^ r ≤ (|Ch| * c₂) ^ r * (((1 + R) ^ (e * r + N)) ^ m *
      ∏ i, gz N M₀ (rt t i).val * Real.exp (-(e' * r : ℝ) * ln (rt t i))) :=
    calc _ ≤ (|Ch| * c₂ * ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i)))) ^ r :=
          pow_le_pow_left₀ (p _) (H.trans ((mul_le_mul_of_nonneg_right (le_abs_self Ch) (mul_nonneg P0 c20)).trans_eq (by ring))) r
      _ = (|Ch| * c₂) ^ r * (∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i)))) ^ r := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left E (by positivity)
  rw [n1]
  calc _ ≤ ‖w‖ * (K * (|Cθ| * (9 * hh y₀) ^ r * ((|Ch| * c₂) ^ r * (((1 + R) ^ (e * r + N)) ^ m *
      ∏ i, gz N M₀ (rt t i).val * Real.exp (-(e' * r : ℝ) * ln (rt t i)))))) :=
        mul_le_mul_of_nonneg_left ((hK _ _ on o2 o3).trans (mul_le_mul_of_nonneg_left
          (T.trans (mul_le_mul_of_nonneg_left H2 (by positivity))) K0)) (norm_nonneg _)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
