import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.BadPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SolubleTowerThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SolubleTowerLemmas

theorem main : NumberFieldPlaces.St_q3 → SolubleTowerLemmas.CommonBadPlaceSetExists := by
  intro hq k _ _ ι _ g B hE
  have hfin : {v : Pl k | ¬ ∀ i, ∃ a, Sat v (g i).φ a}.Finite := by
    have : ∀ᶠ v in cofinite, ∀ i, ∃ a, Sat v (g i).φ a := eventually_all.2 hE
    exact this
  set W : Finset (Pl k) := B ∪ hfin.toFinset with hW
  set M : ℕ := ∏ v ∈ W, Ideal.absNorm v.asIdeal with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  set N : ℕ := M * (discr k).natAbs with hN
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hM0 (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have hd : discr k ∣ (N : ℤ) := by
    rw [hN]; push_cast
    exact Dvd.dvd.mul_left ((dvd_abs _ _).2 dvd_rfl) _
  have hmem : ∀ v ∈ W, (N : 𝓞 k) ∈ v.asIdeal := by
    intro v hv
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl k => Ideal.absNorm v.asIdeal) hv
    rw [hN, hM, hc]; push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
  obtain ⟨S, hS, -⟩ := hq k (N : 𝓞 k) (by exact_mod_cast hN0)
  refine ⟨S, ⟨N, hN0, Or.inr (Or.inr hd), hS⟩, fun v hv => (hS v).2 (hmem v (Finset.mem_union_left _ hv)), fun i => ?_⟩
  have key : ∀ v ∉ S, ∃ a, Sat v (g i).φ a := by
    intro v hv
    by_contra hc
    exact hv ((hS v).2 (hmem v (Finset.mem_union_right _ (hfin.mem_toFinset.2 fun h => hc (h i)))))
  refine ⟨fun v => if h : v ∉ S then (key v h).choose else 0, fun v hv => ?_⟩
  simp only [dif_pos hv]
  exact (key v hv).choose_spec

end GeneralLinearForms.Proofs₂.SolubleTowerThirdPart
