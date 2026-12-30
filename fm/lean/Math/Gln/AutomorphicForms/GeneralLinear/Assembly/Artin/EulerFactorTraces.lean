import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter Complex RamanujanSelberg Matrix

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem hasDerivAt_eulerFactor_zero (s : Multiset ℂ) : HasDerivAt (fun x : ℂ => (s.map fun z => 1 - z * x).prod) (-s.sum) 0 := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    convert (((hasDerivAt_id (0 : ℂ)).const_mul a).const_sub 1).fun_mul ih using 1
    · simp
    · simp [add_comm]

theorem sum_eq_of_eulerFactor_eq {s t : Multiset ℂ} (h : ∀ x : ℂ, (s.map fun z => 1 - z * x).prod = (t.map fun z => 1 - z * x).prod) : s.sum = t.sum := by
  have a := hasDerivAt_eulerFactor_zero s
  rw [funext h] at a
  exact neg_injective (a.unique (hasDerivAt_eulerFactor_zero t))

theorem numberFieldCharacterImplication_holds : NumberFieldCharacterImplication := by
  intro tq F K _ _ i d ρ α L hρ hL ζ
  have mn := dirichletMeanRulesImplication_holds s_chr
  have dg := s_deg mn
  have D := dg K
  have rg := s_ring dg s_chr (inducedMeansImplication_holds mn dg) (s_split s_uni mn dg s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel mn dg))
    (rationalParametersImplication_holds eigenformOfFormStatement_holds (formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds) (cuspidalSumRulesImplication_holds mn s_chr)) F.toFrame2 K (towerFieldConclusionImplication_holds (rationalFieldConclusion_holds F.toFrame).2.1).1
  obtain ⟨e, σ, h1, h2⟩ := F.induced K d ρ α hρ
  simp only [← trace_eq_sum_roots_charpoly] at h1
  rw [← h1, tq F e σ _ _ (algebraMap ℚ ℂ) (rg.ind α ((F.repIff K α).2 ⟨d, ρ, hρ⟩)) (s_ExactTransfers_St_hlI ℚ K i α L hL) ?_ ζ]
  · simp only [eq_iff_true_of_subsingleton, Finset.filter_true]
    exact map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => ex z ζ)) _ _
  refine h2.mono fun p hp θ hθ w hw => ?_
  choose T _ hT using D.fib
  rw [trace_eq_sum_roots_charpoly]
  refine sum_eq_of_eulerFactor_eq fun x => ?_
  rw [hp θ hθ (T w) (fun v => (hT w v).trans (D.mem p w hw v).symm) x, inductionToRat_eq_sum_nthRoots hT, ← Multiset.coe_mapAddMonoidHom (fun z : ℂ => 1 - z * x), map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, (D.deg v).1]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => (prod_nthRoots ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1 z x).symm)

end GeneralLinearForms.LanglandsGroupStatements
