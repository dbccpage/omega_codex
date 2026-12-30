import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.LocalInduction

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open WhittakerExponentBound (ind)
open scoped GeneralLinearForms.Twisted.AsaiTensorInduction

theorem localInduction (M : Model) (A : ArchFamily) (h : GoodFieldModelHypotheses M) (a : IsArchOnAdmissible A) (K : Type) [Field K] [NumberField K] (gK : GoodField K)
    (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A) : LocalInductionOnAdmissible K M.fam A := fun E _ _ _ δ wa ok => by
  obtain ⟨f, hf, -⟩ := (h.rules E).1.full δ wa
  obtain ⟨N, _, _, _, _, -, ex, cyc⟩ := s_cyc K E
  obtain ⟨cl, li⟩ := fu N (AsaiTensorInduction.dat K N hf) fun _ => ok
  obtain ⟨Y, γ, hY, -, s, -, -, e⟩ := li _ (MainTheorems₃.Ind.r (n := f.rank)) MainTheorems₃.Ind.cont
  have hY' : Has Y (ind E δ) := ⟨hY.1, MainTheorems₃.Ind.sat hf cyc cl s⟩
  have wa' := ((h.rules K).1.sat Y _ hY').1
  refine ⟨wa', fun p t g hg => ?_, fun τ w => ?_⟩
  · obtain ⟨wγ, l⟩ := (h.rules K).1.sat Y _ hY
    obtain ⟨φ, tφ⟩ := (M.aut K γ).1 ⟨wγ, .inl gK⟩
    have tφ' := ((h.rules K).2.2.1.congr _ _ (ind E δ) tφ).2 ((hY.2.and hY'.2).mono fun v b => (l v _ b.1).symm.trans (l v _ b.2))
    obtain ⟨u, rfl, hu⟩ := ex _ t
    obtain ⟨⟨l, hl⟩, e⟩ := e p u
    have v := hl ⟨g, hg⟩
    have fx : ∀ x : E →ₐ[K] N, g ∈ CompletionLanglandsSubgroup (u.comp x.toRingHom) ↔ (l ⟨g, hg⟩).right • x = x := fun x =>
      Subgroup.mem_iInf.trans <| (forall_congr' fun y => (Eq.congr_left (v.1 (x y)).symm).trans u.injective.eq_iff).trans (AlgHom.ext_iff (φ₁ := (l ⟨g, hg⟩).right • x)).symm
    beta_reduce
    rw [h.well K _ _ tφ', ← h.well K _ _ tφ, ← Finset.filter_filter, Finset.sum_filter, ← MainTheorems₃.Ind.sum_emb hu]
    refine (e g _ v).trans (MainTheorems₃.Ind.tr _ _ (fun x c => ?_) fun x c => ite_eq_right (mt (fx x).1 c))
    rw [v.2 () x 1 c, pow_one, ite_eq_left ((fx x).2 (by rwa [pow_one] at c))]
  · by_cases c : Outer w → ComplexEmbedding.IsReal τ
    · obtain ⟨u, rfl, hu⟩ := ex _ τ
      obtain ⟨g, e⟩ := fi N (AsaiTensorInduction.dat K N hf) (fun _ => ok) _ (MainTheorems₃.Ind.r (n := f.rank)) Y _ MainTheorems₃.Ind.cont hY' s u w
      obtain ⟨G, v⟩ := g c
      rw [← MainTheorems₃.Ind.sum_emb hu]
      refine (e G v).trans (MainTheorems₃.Ind.tr _ _ (fun x c => (v.2 () x 1 c).trans (by rw [pow_one])) fun x c => ?_)
      have k : (ac w).comp (u.comp x.toRingHom) ≠ u.comp x.toRingHom := fun k => c (AlgHom.ext fun y => u.injective ((v.1 (x y)).trans (RingHom.congr_fun k y)))
      unfold ac at k
      split_ifs at k with o
      exacts [(a E _ _ wa ok).1 _ k o, absurd rfl k]
    · obtain ⟨o, c⟩ := not_imp.1 c
      refine ((a K _ _ wa' (.inl gK)).1 _ c o).trans (Finset.sum_eq_zero fun t ht => ?_).symm
      exact (a E _ _ wa ok).1 _ (fun k => c ((Finset.mem_filter.1 ht).2 ▸ k.comp _)) o

end GeneralLinearForms.GoodFieldModel
