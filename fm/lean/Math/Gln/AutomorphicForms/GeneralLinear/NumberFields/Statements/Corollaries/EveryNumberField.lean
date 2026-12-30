import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Corollaries.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.InducedTraces
import Gln.GaussianModel.Corollaries.Corollaries
import Gln.GaussianModel.Ramanujan.Main
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01

open Filter

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements ModelCorollaries.Statement

variable {E : Type} [Field E] [NumberField E]

theorem AllFieldCorollaries.converse (w : ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
    ∀ α : Sys E, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) : Converse E := fun L _ _ Θ h α r => by
  obtain ⟨l, hl, e⟩ := A.Ind.sum_of_weaklyAutomorphic ((w L Θ h α).1 r)
  suffices ∃ m : Multiset (CuspFormAnyRank E), ∀ᶠ v in cofinite, l.bind (· v) = m.bind (·.params v) from
    this.imp fun m k => (e.and k).mono fun v x => x.1.trans x.2
  clear e
  induction l using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons c l ih =>
    obtain ⟨n, hn, f, e⟩ := hl c (Multiset.mem_cons_self c l)
    obtain ⟨m, k⟩ := ih fun d hd => hl d (Multiset.mem_cons_of_mem hd)
    refine ⟨⟨n, hn, f⟩ ::ₘ m, (e.and k).mono fun v x => ?_⟩
    rw [Multiset.cons_bind, Multiset.cons_bind, x.1, x.2]; rfl

theorem AllFieldCorollaries.corollaryC (forward : Forward E) : SatoTateLawCuspForms E := fun π normal => by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨Λ⟩ := forward.nonempty h a
  obtain ⟨ρ, c, i⟩ := forward.exists_rep Λ h a π
  exact ⟨_, c.isSatoTate ((lemma42 Λ π ρ c i).1 normal)⟩

theorem AllFieldCorollaries.corollaries (forward : Forward E) (converse : Converse E) : Corollaries E := by
  refine ⟨AllFieldCorollaries.corollaryC forward, fun k N π r => ?_, fun L _ _ Θ Z K h a => ⟨forward.nonempty h a, fun Λ =>
    ⟨bijection_of_converse Λ forward h a converse, lemma42 Λ, fun k π M _ _ _ _ => ⟨exists_parameter π M Λ forward h a, fun φ p =>
      ⟨p.theorem51 forward h a converse, p.theorem53 forward h a⟩⟩⟩⟩, consequences_of_ramanujan_forward_converse_equations RamanujanBound.Main.ramanujan forward converse⟩
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, K, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨Λ⟩ := forward.nonempty h a
  obtain ⟨φ, p⟩ := exists_parameter π E Λ forward h a
  obtain ⟨l, t⟩ := (p.theorem51 forward h a converse N (r.comp (.fst ..))).1
  exact ⟨l, t.rank, t.params.mono fun v e c satake => e (c, 1) ⟨satake, isArtin_one v⟩⟩

theorem joinCorollaries_of (H : JoinAll) : JoinCorollaries := fun hI Q F hK hC hB K _ _ i b =>
  have h := (H hI Q F hK hC hB K).1 i b
  AllFieldCorollaries.corollaries h.1 (AllFieldCorollaries.converse h.2)

theorem bestCorollaries_of (H : BestEnd) : BestCorollaries := fun t Q F hK hC K _ _ =>
  have h := ((H t Q F hK hC).2.2.2 K).1
  AllFieldCorollaries.corollaries h.1 (AllFieldCorollaries.converse h.2.1)

end GeneralLinearForms.Link
