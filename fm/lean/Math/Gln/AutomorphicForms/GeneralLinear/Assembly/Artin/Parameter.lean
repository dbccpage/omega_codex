import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem exists_param_hasEig_of_form (F : Frame4) {K : Type} [Field K] [NumberField K] (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) (f : Form K) {a : Sys K}
    (h : ∀ᶠ v in cofinite, Sat v f.φ (a v)) : ∃ ρ : Param (F.sub K) f.n, HasEig (F.Frob K) ρ a := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have hf : Par f (eventually_cofinite.1 h).toFinset a := fun v hv => by
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hv
  obtain ⟨E, hE⟩ := (s_eig K).1 f _ a hf
  obtain ⟨d, ρ, hρ⟩ := (F.repIff K _).1 (F.congrK K _ _ (((endAll F.toFrame3 K).1 i b).2 f.n f.pos E).1 ((ev_notMem _).mono hE))
  obtain ⟨v, ⟨u, hu⟩, e, s⟩ := ((F.exK K).and (hρ.and h)).exists
  obtain rfl : d = f.n := by rw [← uni_card (ρ u), e u hu, s.1]
  exact ⟨ρ, hρ⟩

theorem artinAlmostEverywhereImplication_holds : ArtinAlmostEverywhereImplication := by
  intro nm F K _ _ i b f S a hf h0
  have ev := (ev_notMem S).mono hf
  obtain ⟨ρ, hρ⟩ := exists_param_hasEig_of_form F i b f ev
  obtain ⟨L, hL, e⟩ := (exact_transfers_aux_one K).2.2.2.1 f a ev
  obtain ⟨c, hc⟩ := nm F K i b
  refine F.artin K _ ρ a hρ (F.finite K _ ρ fun g u x hx => ArtinRepresentations₂.eq_one_of_trace _ ?_)
  have eu : expUnit₃ (log u) = u := Units.ext (exp_log u.ne_zero)
  rw [trace_eq_sum_roots_charpoly, hc _ ρ a L hρ hL g⁻¹ (log u) x (by rw [eu, inv_inv, hx]), ← e _ _ (h0 _)]
  simp [ex]

end GeneralLinearForms.LanglandsGroupStatements
