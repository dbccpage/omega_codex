import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.IsobaricSums.EmbeddingSums
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hlR
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums GeneralLinearForms.Proofs₂.ExactTransfers_hlI

theorem main : NumberFieldPlaces.St_up → ArchimedeanConverse.InducedParameterProjectionFormula → ProductsFromTransfers.MultisetSeparationByShifts → ExactTransfers.IsobaricParameterRules → ExactTransfers.InductionInfinitesimalCharacters → ExactTransfers.St_hlP → ExactTransfers.UnramifiedCharactersWithExponents → ExactTransfers.BaseChangeInfinitesimalCharacters := by
  intro hup qP sep hl hlI hlP hkA k K _ _ _ _ _ hW γ L h
  obtain ⟨-, c2, c3, -, c5, c6⟩ := hl K
  have ex : ∃ L', HasIsobaricInfinitesimalCharacter₂ (res K γ) L' := by
    obtain ⟨r, f, b, l, x, a1, -, a3, -⟩ := dec h
    choose M hM using fun i => show ∃ M, HasIsobaricInfinitesimalCharacter₂ (res K (b i)) M from by
      obtain ⟨Y, hY⟩ := hW (f i) ((a1 i).mono fun v h => ⟨_, h⟩)
      exact (c3 Y (res K (b i)) ((hY.and ((und hup).eventually (a1 i))).mono fun w h => h.1 _ h.2)).imp fun _ h => h.1
    refine ⟨_, c2 _ _ _ (c5 _ _ M x hM) (((und (K := K) hup).eventually a3).mono fun w hw => ?_)⟩
    simp only [res]
    rw [hw, multiset_map_sum_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [mul_pow, ((hup k K).2.2 w).2, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (ShiftedIsobaricSums.q_pos _).le,
      ← Real.rpow_mul (ShiftedIsobaricSums.q_pos _).le, mul_comm (-x i)]
  obtain ⟨L', hL'⟩ := ex
  refine ⟨L', hL', fun hP hA hI => congrFun ?_⟩
  obtain ⟨σ, hσ, hκ⟩ := hkA K K
  refine sep _ σ _ _ hσ fun N => ?_
  obtain ⟨κ, k1, -⟩ := hκ N
  have h1 := hlI k K hI _ _ (c6 _ _ _ _ hL' k1)
  obtain ⟨θ, -, t2, t3⟩ := k1
  obtain ⟨L'', h2, h3⟩ := hlP k hP _ _ _ _ h (hlI k K hI _ _ (one θ (b := fun w => {κ w}) (.of_forall t2) t3))
  have e := (hl k).1 _ _ _ _ h1 h2 (.of_forall fun v => by
    have := qP k K γ (fun w => {κ w}) v
    simp only [tensor_singleton] at this
    exact this.symm)
  refine (fib_sum (k := k) _).symm.trans ((Finset.sum_congr rfl fun τ _ => ?_).trans (fib_sum (k := k) _))
  refine (congrFun e τ).trans ?_
  rw [h3 hA]
  simp only [multiset_map_sum_distrib]
  rw [bsum']
  refine Finset.sum_congr rfl fun τ' h => ?_
  rw [(Finset.mem_filter.1 h).2]
  simp [Multiset.bind_singleton]

end GeneralLinearForms.Proofs₂.ExactTransfers_hlR
