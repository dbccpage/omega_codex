import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem s_endAll : St_endAll := by
  intro eQ mn cr wa rg eig endK mA F
  obtain ⟨fl, wQ, aQ, fin⟩ := endK (eQ F.toFrame).2.1
  have fK : ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → AllRanksTemperedAE K := fun K _ _ i => (unit_moduli_pass_along_extensions ℚ K).1 i fl
  have mt := fun (K : Type) [Field K] [NumberField K] i b => mA K _ (rg F.toFrame2 K fl) fl (fK K i) i b
  have hw : ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → WPr K := fun K _ _ i b f g hf hg => by
    obtain ⟨S, c, hc, cc⟩ := (wa K).eig (fK K i) f hf
    obtain ⟨T, d, hd, cd⟩ := (wa K).eig (fK K i) g hg
    obtain ⟨m1, m2, -⟩ := mt K i b
    obtain ⟨Y, hY⟩ := (wa K).toI _ (m2 _ ((rg F.toFrame2 K fl).tn _ _ (m1 S c cc) (m1 T d cd)))
    refine ⟨Y, ?_⟩
    filter_upwards [ev_notMem S, ev_notMem T, hY] with v h1 h2 h3 using ⟨c v, d v, hc v h1, hd v h2, h3⟩
  intro K _ _
  refine ⟨fun i b => ?_, fun t => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := mt K i b
    refine ⟨fun α => ⟨m2 α, fun h => ?_⟩, fun n hn f => ?_⟩
    · obtain ⟨S, r, c, hc, e⟩ := h.fam
      have z : F.RepK K 0 := (rg F.toFrame2 K fl).res 0 ⟨∅, 0, by simp, by simp⟩
      have := Finset.sum_induction c (F.RepK K) (F.addK K) z (s := Finset.univ) fun j _ => m1 S _ (hc j)
      exact F.congrK K _ _ this ((ev_notMem S).mono fun v hv => by rw [e v hv, Finset.sum_apply])
    · obtain ⟨g, hg⟩ := (eig K).2 n hn f
      obtain ⟨S, c, hc, cc⟩ := (wa K).eig (fK K i) g ((ev_notMem f.S).mono fun v hv => ⟨_, hg v hv⟩)
      obtain ⟨T, -, h⟩ := exists_par_cus_of_eventually_sat (f := g) (c := f.params) (by
        filter_upwards [ev_notMem S, ev_notMem f.S] with v h1 h2
        exact ⟨hg v h2, satake_uniqueness _ g v _ _ (hc v h1) (hg v h2) ▸ cc.2 v h1⟩)
      exact ⟨m1 T _ h, m3 T _ h⟩
  · have w := fun (L : Type) [Field L] [NumberField L] => hw L (t ℚ L).1 (t ℚ L).2
    have ad : InfinitesimalCharactersAdd K := by
      obtain ⟨M, _, _, a, hG, ⟨g⟩, -⟩ := s_RecurrencesAndSeparation_St_M ℚ K
      exact @s_ExactTransfers_St_addD K M _ _ _ _ g.toRingHom.toAlgebra
        (s_ExactTransfers_St_hlG ℚ K M wQ aQ (t ℚ K).1 (t ℚ M).1 (t ℚ M).2 (fun g => (@t K M _ _ _ _ g.toRingHom.toAlgebra).2) g) (w M)
        (s_ExactTransfers_St_addG ℚ M wQ aQ (t ℚ M).1 (w M))
    have e := fin K (t ℚ K).1 (t ℚ K).2 (w K) ad
    obtain ⟨m1, m2, -⟩ := mt K (t ℚ K).1 (t ℚ K).2
    exact ⟨e, FunctorialLifts₂.lifts (mn K) (cr K) e.1 (FunctorialLifts₂.autK F K m1 m2), fun L _ _ _ =>
      ⟨(s_ExactTransfers_St_c16 K L (t K L).1).1, (s_ExactTransfers_St_c16 K L (t K L).1).2 (w K) ad (t K L).2⟩⟩

end GeneralLinearForms.LanglandsGroupStatements
