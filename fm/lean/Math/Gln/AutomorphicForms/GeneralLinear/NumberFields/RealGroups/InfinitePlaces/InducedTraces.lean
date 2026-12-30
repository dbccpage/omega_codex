import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.GaussianFieldTowers

open NumberField Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top
namespace Ind
variable {k : Type} [Field k] [NumberField k]

theorem was : Was := cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr

theorem weakAutomorphic_of_sum {a : Sys k} (h : R.Sum a) : IsWeaklyAutomorphic a := by
  obtain ⟨l, hl, e⟩ := h
  refine (was k).congr _ _ ?_ (EventuallyEq.symm e)
  clear e
  induction l using Multiset.induction_on with
  | empty => exact ⟨∅, 0, by simp, by simp⟩
  | cons c l ih =>
    obtain ⟨n, hn, f, e⟩ := hl c (Multiset.mem_cons_self c l)
    obtain ⟨g, hg⟩ := (s_eig k).2 n hn (ofReleaseK f)
    have h1 : IsWeaklyAutomorphic c := (was k).congr _ _ ((was k).cuspCondition₂ _ _ ⟨⟨g, hg⟩, fun v hv => (GeneralLinearForms.main.1.2 k).1 g v _ (hg v hv)⟩).1 (EventuallyEq.symm e)
    have := (was k).sum Bool Finset.univ (fun b => bif b then c else fun v => l.bind (· v)) (by
      rintro (_ | _) -
      exacts [ih fun d hd => hl d (Multiset.mem_cons_of_mem hd), h1])
    exact (was k).congr _ _ this (.of_forall fun v => by simp)

theorem sum_of_weaklyAutomorphic {a : Sys k} (h : IsWeaklyAutomorphic a) : R.Sum a := by
  obtain ⟨S, l, hl, e⟩ := h
  refine ⟨l, fun c hc => ?_, S.eventually_cofinite_notMem.mono e⟩
  obtain ⟨f, hf⟩ := (hl c hc).1
  obtain ⟨E, hE⟩ := (s_eig k).1 f S c hf
  exact ⟨f.n, f.pos, toReleaseK E, S.eventually_cofinite_notMem.mono fun v hv => (hE v hv).symm⟩

end Ind

theorem s_ind : St_ind := by
  intro k _ _ _ hI γ h
  have mn := dirichletMeanRulesImplication_holds s_chr
  have dg := s_deg mn
  have uq := systemUniquenessImplication_holds mn dg s_chr Ind.was (inducedMeansImplication_holds mn dg) (distinctTwistsImplication_holds mn s_chr Ind.was) (s_sep dg s_chr (s_fam s_fg))
  have h1 := ((uq k).1 (GeneralLinearForms.main.1.2 ℚ).2.1 hI _ (Ind.weakAutomorphic_of_sum h)).2 _ (s_chr k).one
  have e : SatakeSystemBackground.tw (R.res k γ) (fun _ => 1) = R.res k γ := by funext v; simp [SatakeSystemBackground.tw]
  rw [e] at h1
  refine ⟨_, Ind.sum_of_weaklyAutomorphic h1, .of_forall fun p => ?_⟩
  choose T hN hT using (dg k).fib
  refine (congrFun (trace_inductionToRat hT _) p).trans ?_
  rw [degreeOnePlaceSum, ← Finset.sum_filter, ← R.IndP.card_T, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr ?_ fun w hw => congrArg Multiset.sum (R.IndP.res_eq γ hw)
  ext w
  rw [Finset.mem_filter, hT, R.IndP.mem_T]
  obtain ⟨-, h2, h3, -⟩ := s_RecurrencesAndSeparation_St_pt ℚ k
  refine ⟨fun ⟨a, b⟩ => ?_, fun a => ⟨R.IndP.under_eq a, h3 w ((congrArg Nat.Prime a).mpr (R.IndP.prime_placeNorm_rat p))⟩⟩
  have := (h2 w).1
  rwa [show w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from b, pow_one, a] at this

end GeneralLinearForms.Link.A
