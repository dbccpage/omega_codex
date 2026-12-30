import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTemperedness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem norm_prod_const (m : Multiset ℂ) (r : ℝ) (h : ∀ w ∈ m, ‖w‖ = r) : ‖m.prod‖ = r ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s), ih fun w hw => h w (Multiset.mem_cons_of_mem hw), Multiset.card_cons, pow_succ']

theorem unit_of (hG2 : JacquetShalikaBound.SatakeParameterBoundAllNumberFields) (hchar : AdelicAnalysis.St_char) {k : Type} [Field k] [NumberField k] (x : Form k) (u : Pl k) (a : Multiset ℂ) (ha : Sat u x.φ a)
    (hb : ∀ z ∈ a, ‖z‖ ≤ q u ^ (0 : ℝ)) : ∀ z ∈ a, ‖z‖ = 1 := by
  intro z hz
  have h1 := (hG2 k x u a ha).1
  obtain ⟨η, -, -, hη⟩ := (hchar k).1 x
  have h2 := (hη u a ha).2
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_eq_zero hz] at h2; simp at h2
  have h3 : (conj z)⁻¹ ∈ a := by rw [← h1]; exact Multiset.mem_map_of_mem _ hz
  have h4 := hb _ h3
  have h5 := hb z hz
  rw [Real.rpow_zero] at h4 h5
  rw [norm_inv, RCLike.norm_conj] at h4
  have h6 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h7 : 1 ≤ ‖z‖ := by rwa [inv_le_one₀ h6] at h4
  linarith

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → JacquetShalikaBound.SatakeParameterBoundAllNumberFields → IwahoriForms.WeakProductMembersTempered := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hG2 k _ _ x c W hx hc hW
  haveI := (hq k).2.1
  have hE : ∀ᶠ u in cofinite, ∀ i, ∃ β, Sat u (W.f i).φ β ∧ ∀ w ∈ β, ‖w‖ = q u ^ (W.x i) := by
    filter_upwards [hx, hc, hW] with u ⟨a, ha, hab⟩ ⟨b, hb, hbb⟩ ⟨a', b', ha', hb', β, hβ, hsum⟩ i
    have e1 : a' = a := hsatU k x u a' a ha' ha
    have e2 : b' = b := hsatU k c u b' b hb' hb
    subst e1 e2
    refine ⟨β i, hβ i, fun w hw => ?_⟩
    have hq0 : 0 < q u := by have := (hq k).1 u; linarith
    have h1 : w * ((q u ^ (-W.x i) : ℝ) : ℂ) ∈ ten a' b' := by
      rw [hsum, Multiset.mem_sum]
      exact ⟨i, Finset.mem_univ i, Multiset.mem_map_of_mem _ hw⟩
    obtain ⟨z, hz, h2⟩ := Multiset.mem_bind.mp h1
    obtain ⟨z', hz', h3⟩ := Multiset.mem_map.mp h2
    have h4 : ‖w * ((q u ^ (-W.x i) : ℝ) : ℂ)‖ = 1 := by
      rw [← h3, norm_mul, unit_of hG2 hchar x u a' ha hab z hz, unit_of hG2 hchar c u b' hb hbb z' hz', one_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 _).le, Real.rpow_neg hq0.le] at h4
    have h5 : q u ^ W.x i ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp at h4
    exact h4
  have hx0 : ∀ i, W.x i = 0 := by
    intro i
    obtain ⟨u, hu⟩ := hE.exists
    obtain ⟨β, hβ, hn⟩ := hu i
    obtain ⟨η, -, -, hη⟩ := (hchar k).1 (W.f i)
    have h1 := (hη u β hβ).2
    rw [norm_prod_const β _ hn, hβ.1] at h1
    have hq1 : 1 < q u := by have := (hq k).1 u; linarith
    have hq0 : 0 < q u := by linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le] at h1
    have h2 : W.x i * ((W.f i).n : ℝ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := Real.rpow_lt_one_of_one_lt_of_neg hq1 h; linarith
      · have := Real.one_lt_rpow hq1 h; linarith
    have h3 : ((W.f i).n : ℝ) ≠ 0 := by exact_mod_cast (W.f i).pos.ne'
    exact (mul_eq_zero.mp h2).resolve_right h3
  intro i
  refine ⟨hx0 i, hE.mono fun u hu => ?_⟩
  obtain ⟨β, hβ, hn⟩ := hu i
  exact ⟨β, hβ, fun w hw => by rw [hn w hw, hx0 i]⟩

end GeneralLinearForms.Proofs₂.IwahoriTemperedness
