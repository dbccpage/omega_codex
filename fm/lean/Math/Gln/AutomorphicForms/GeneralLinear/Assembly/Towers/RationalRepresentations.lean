import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem rationalParametersImplication_holds : RationalParametersImplication := by
  intro toE ofE was F γ fl
  have wa := was ℚ
  constructor
  · intro h
    obtain ⟨l, hl⟩ := F.forms _ ((F.rep_rat γ).1 h)
    have one : ∀ π, IsWeaklyAutomorphic fun v : Pl ℚ => F.α π (Ideal.absNorm v.asIdeal) := fun π => by
      obtain ⟨n, hn, E, hE⟩ := F.realised π
      obtain ⟨g, hg⟩ := ofE n hn E
      have hS := E.S.eventually_cofinite_notMem
      obtain ⟨S, c, hc, cu⟩ := wa.eig fl g (hS.mono fun v hv => ⟨_, hg v hv⟩)
      refine wa.congr _ _ (wa.cuspCondition₂ S c cu).1 ?_
      filter_upwards [hS, hE, S.eventually_cofinite_notMem] with v h1 h2 h3
      rw [h2]
      exact Main.Top.satake_uniqueness _ g v _ _ (hc v h3) (hg v h1)
    refine wa.congr _ _ ?_ (hl.mono fun v h => h.symm)
    clear hl
    induction l using Multiset.induction_on with
    | empty => exact ⟨∅, 0, by simp, by simp⟩
    | cons π l ih =>
      refine wa.congr _ _ (wa.sum Bool Finset.univ (fun b => bif b then fun v => F.α π (Ideal.absNorm v.asIdeal)
        else fun v => l.bind fun π => F.α π (Ideal.absNorm v.asIdeal)) ?_) (.of_forall fun v => by simp)
      rintro (_ | _) -
      exacts [ih, one π]
  · rintro ⟨S, m, hm, h⟩
    have hS := S.eventually_cofinite_notMem
    refine F.congrK ℚ (fun v => m.bind (· v)) _ ?_ (hS.mono fun v hv => (h v hv).symm)
    clear h
    induction m using Multiset.induction_on with
    | empty => exact (F.rep_rat _).2 (F.rep _ ⟨0, 1, .of_forall fun v u _ => by simp⟩)
    | cons c m ih =>
      obtain ⟨⟨f, hf⟩, -⟩ := hm c (Multiset.mem_cons_self _ _)
      obtain ⟨E, hE⟩ := toE f S c hf
      obtain ⟨ρ, hρ, -⟩ := F.cover f.n f.pos E
      have hc := (F.rep_rat _).2 (F.rep c ⟨_, ρ, (hS.and hρ).mono fun v ⟨hv, _, h⟩ u hu => (h u hu).trans (hE v hv)⟩)
      simpa only [Multiset.cons_bind] using F.addK ℚ _ _ hc (ih fun d hd => hm d (Multiset.mem_cons_of_mem hd))

end GeneralLinearForms.LanglandsGroupStatements
