import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.ColumnCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem act_single_sub_one {H : Type} [Group H] (a : H) (φ : H → ℂ) :
    act (Finsupp.single a 1 + Finsupp.single 1 (-1)) φ = fun g => φ (g * a) - φ g := by
  funext g
  unfold act
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  simp [sub_eq_add_neg]

theorem invariant_col [IsTotallyReal k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hJ : LocalLevelBound.St_inj) {c : k} {ϖ} {h φ₀ h₀}
    {Φ : G k (m + 1) → ℂ} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) (hϖ : Unif v ϖ) (hCl : WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ) (hN : LocalLevelBound.IsWhittakerNormalForm v ϖ c Φ)
    {x : Fin m → v.adicCompletion k} (hx : ∀ i, ‖x i‖ ≤ 1) (g : G k (m + 1)) : Φ (g * finitePlaceEmbedding v (col m x)) = Φ g := by
  obtain ⟨hcf, -, -⟩ := id hCl
  have hF : Continuous Φ := hcf.cont
  have hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ := fun γ g _ => hcf.inv γ g
  have hm : act (Finsupp.single (finitePlaceEmbedding v (col m x) : G k (m + 1)) 1 + Finsupp.single 1 (-1)) Φ ∈ spn {v} Φ := by
    rw [act_single_sub_one]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨((B.cmp k _).jF v _).1, fun w hw => ((B.cmp k _).jF v _).2.2 w (by simpa using hw)⟩, rfl⟩)
      (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩)
  have := hJ k v m c h φ₀ h₀ Φ hU.1 hCl _ hm fun y x' hy => by
    rw [hL k (m + 1) c 0 _ Φ hF, act_single_sub_one]
    show co c 0 Φ (_ * _) - co c 0 Φ _ = 0
    rw [fourierCoeff_mul_column B hw hC hU hϖ hF hI hN hx hy x', sub_self]
  have h2 := congrFun this g
  rw [act_single_sub_one] at h2
  exact sub_eq_zero.1 h2

theorem column_invariant_of_newform [IsTotallyReal k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hJ : LocalLevelBound.St_inj) {c : k} {ϖ} {h φ₀ h₀}
    {Φ : G k (m + 1) → ℂ} {t : v.adicCompletion k} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) (hϖ : Unif v ϖ) (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hCl : WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ) (hN : LocalLevelBound.IsWhittakerNormalForm v ϖ c Φ) (hj : HasLevelAlong v (finitePlaceEmbedding v) t Φ) : LocalLevelBound.IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ := by
  intro κ hκ hR g
  obtain ⟨M', hM'⟩ := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.exists_idele_component_eq B.cmp B.mat v (Units.mk0 t ht0)
  rw [Units.val_mk0] at hM'
  have hK1 : K1 v M' κ := ⟨hκ, fun b => by
    rw [hM', Matrix.sub_apply, Matrix.one_apply]
    have := hR b
    simpa only [eq_comm] using this⟩
  obtain ⟨c', A, d, ρ, hc', hA, hd, hρ, e, -, -⟩ := dec B.bas B.cmp B.mat (by rw [hM']; exact ht) hK1
  rw [hM'] at hd hρ
  rw [e]
  simp only [map_mul, ← mul_assoc]
  rw [hj (row ρ) ⟨row_mem_maximalCompact B.bas B.cmp B.mat fun i => (hρ i).trans ht.le, row_sub ρ (norm_nonneg _) hρ⟩,
    hj (blockScalarDiagonal (m + 1) d) ⟨dia_mem_KO_of_norm_eq_one B.cmp (norm_d B.bas ht hd), norm_dia_sub_one_apply_le (norm_nonneg _) hd⟩, ← adelicBlockEmbed_localEmbed B.cmp, hN.1 A hA,
    invariant_col B hw hC hL hJ hU hϖ hCl hN hc']

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalLevelBound.St_inj → LocalLevelBound.St_k1 := by
  intro B hw hC hL hJ k _ _ _ _ v m c ϖ t h φ₀ h₀ Φ hU hϖ ht hCl hN hj
  by_cases ht0 : t = 0
  · obtain ⟨-, -, M, hM, hLev⟩ := id hCl
    have hp : ‖ϖ.val‖ < 1 := by
      have := (((B.bas k).nrm v 1).2.2 ϖ.val).1
      rw [map_one, hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp, norm_one] at this
      exact not_le.1 fun q => absurd (this.1 q) (by norm_num)
    have hM0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
    have hle : ‖pv v M.val * ϖ.val‖ ≤ ‖pv v M.val‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hp.le
    have hlt : ‖pv v M.val * ϖ.val‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hM.2.1 v) (norm_nonneg _) hp
    have hL' : Lev {v} M Φ := fun y g hn => hLev y g ⟨hn.1, fun w hw => absurd (Set.mem_univ w) hw, hn.2.2⟩
    have hj' : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val * ϖ.val) Φ := fun κ hκ g =>
      fix_lev B.cmp hL' hκ.1 (fun a b => (hκ.2 a b).trans hle) g
    have F := column_invariant_of_newform B hw hC hL hJ hU hϖ (mul_ne_zero hM0 ϖ.ne_zero) hlt hCl hN hj'
    intro κ hκ hR g
    exact F κ hκ (fun b => (hR b).trans (by rw [ht0, norm_zero]; exact norm_nonneg _)) g
  · exact column_invariant_of_newform B hw hC hL hJ hU hϖ ht0 ht hCl hN hj

end GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance
