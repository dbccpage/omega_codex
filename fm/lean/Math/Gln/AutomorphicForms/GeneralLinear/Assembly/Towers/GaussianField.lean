import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem s_gauss : St_gauss := by
  intro toE eig dg wa rg F fl
  have R := rg F GaussianRationalField fl
  refine ⟨fun f S b h => ?_, fun f hf => ?_⟩
  · obtain ⟨E, hE⟩ := (eig GaussianRationalField).1 f S b h
    exact (wa ℚ).toI _ (R.ind b (R.congr _ _ (F.gauss f.n f.pos E) (S.eventually_cofinite_notMem.mono hE)))
  · obtain ⟨S, c, hc, -⟩ := (wa ℚ).eig fl f hf
    obtain ⟨E, hE⟩ := toE f S c hc
    obtain ⟨l, hl⟩ := F.base f.n f.pos E
    choose g hg using fun x : (m : ℕ) × EigenformK (m + 1) GaussianRationalField => (eig GaussianRationalField).2 (x.1 + 1) (Nat.le_add_left 1 x.1) x.2
    induction l using Quotient.inductionOn with
    | h L =>
    refine ⟨⟨L.length, fun i => g L[i], fun _ => 0⟩, ?_⟩
    refine ((dg GaussianRationalField).up _ (S.eventually_cofinite_notMem.and E.S.eventually_cofinite_notMem)).mono fun w ⟨h1, h2⟩ a ha => ?_
    obtain ⟨h3, h4⟩ := hl _ h2 w _ ((s_RecurrencesAndSeparation_St_pt ℚ GaussianRationalField).2.1 w).1
    refine ⟨fun i => L[i].2.params w, fun i => hg L[i] w (h3 _ (List.getElem_mem _)), ?_⟩
    rw [satake_uniqueness ℚ f _ _ _ ha (hc _ h1), ← hE _ h1, ← h4]
    simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    refine Eq.trans ?_ (Fin.sum_univ_fun_getElem L fun x => x.2.params w).symm
    simp [Multiset.bind, Multiset.join]

end GeneralLinearForms.LanglandsGroupStatements
