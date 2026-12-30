import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IsobaricShifts.InducedSquare

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → St_fib → RankinSelbergIntegrals.SatakeTheoryBasicProperties → St_sq → CuspidalSumHasNoShift → WeakInductionHasNoShift := by
  intro hq hup exists_place_above₆ hapi hsq hno k K _ _ _ _ _ f S a m T hpar hPm hev
  choose Tf hT using exists_place_above₆ k K
  have hT' : IsPlaceFibreData Tf := hT
  have hc : satakeSystemTheory.Cusp S a := ⟨f, hpar⟩
  have hE : {v | ¬ (shiftedSatakeUnion m v = ind k a v)}.Finite := Filter.eventually_cofinite.mp hev
  obtain ⟨Sk, hSk⟩ : ∃ Sk : Finset (Pl k), Sk = T ∪ hE.toFinset ∪ S.image (fun w => w.under (𝓞 k)) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : Multiset (ℝ × Sys k), m' = m.map fun x => (x.1, x.2.2) := ⟨_, rfl⟩
  have hS : ∀ w ∈ S, w.under (𝓞 k) ∈ Sk := fun w hw => by
    rw [hSk]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  have hoff : ∀ v ∉ Sk, ind k a v = IsobaricUniqueness.ev m' v := by
    intro v hv
    have h1 : v ∉ hE.toFinset := fun h => hv (by rw [hSk]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
    rw [hE.mem_toFinset, Set.mem_ofPred_eq, not_not] at h1
    rw [← h1, hm', IsobaricUniqueness.ev, shiftedSatakeUnion, Multiset.bind_map]
  have hsq1 : RankinSelbergSquareSummable Sk (ind k a) := sq_ind hq hup Tf hT' S Sk hS a (hsq K S a hc)
  have hsq' : RankinSelbergSquareSummable Sk (IsobaricUniqueness.ev m') := sq_congr (b := IsobaricUniqueness.ev m') hoff hsq1
  have hcu : ∀ y ∈ m', satakeSystemTheory.Cusp Sk y.2 := by
    intro y hy
    rw [hm'] at hy
    obtain ⟨x, hx', rfl⟩ := Multiset.mem_map.mp hy
    have hT1 : T ⊆ Sk := fun v hv => by rw [hSk]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    have h0 : satakeSystemTheory.Cusp T x.2.2 := ⟨x.2.1, hPm x hx'⟩
    exact (hapi k).mono T Sk x.2.2 hT1 h0
  have hnm : ∀ v ∉ Sk, ‖(IsobaricUniqueness.ev m' v).prod‖ = 1 := by
    intro v hv
    rw [← hoff v hv]
    exact prod_ind hup Tf hT' a v fun w hw =>
      ((hapi K).nrm S a hc w fun h => hv (by rw [← ((hT' v).1 w).mp hw]; exact hS w h)).1
  have hx := hno k Sk m' hcu hsq' hnm
  intro x hx'
  exact hx (x.1, x.2.2) (by rw [hm']; exact Multiset.mem_map_of_mem _ hx')

end GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
