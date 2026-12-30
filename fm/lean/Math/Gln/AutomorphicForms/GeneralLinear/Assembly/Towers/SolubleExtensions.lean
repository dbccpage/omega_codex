import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.WeakTransferTowers

section
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem tow_up [IsGalois k L] (t : Tower k) (s : Group.IsSolvable Gal(L/k)) : Tower L := fun C h0 h1 => h1 k L s (t C h0 h1)

theorem tower_of_tower_of_stp (t : Tower k) (s : IsSolubleOrLowDegreeStep 0 k L) : Tower L := by
  obtain ⟨_, s⟩ := s.resolve_right Module.finrank_pos.not_ge
  exact tow_up t s

theorem tow_sol (ac : PrimeSteps) [IsGalois k L] (t : Tower k) (s : Group.IsSolvable Gal(L/k)) : HasL k L ∧ HasWeakInductions k L := by
  refine (s_SolubleTowerLemmas_St_solT k (fun K _ _ _ => Tower K ∧ HasL k K ∧ HasWeakInductions k K) ?_ ?_ L s).2
  · intro K _ _ _ h1
    have : IsGalois k K := s_WhittakerExponentBound_St_gal1 k K h1
    have : Subsingleton Gal(K/k) := (Nat.card_eq_one_iff_unique.1 ((IsGalois.card_aut_eq_finrank k K).trans h1)).1
    exact ⟨tow_up t inferInstance, s_SolubleTowerLemmas_weakLiftsDegreeOne k K h1, s_SphericalVectors_St_hI1 k K h1⟩
  · intro k1 K _ _ _ _ _ _ _ _ _ hp ⟨hr, hl, hi⟩
    have h := ac k1 K hr hp
    have : Fact (Module.finrank k1 K).Prime := ⟨hp⟩
    have c : IsCyclic Gal(K/k1) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank k1 K)
    exact ⟨tow_up hr (Group.isSolvable_of_comm fun a b => c.commGroup.mul_comm a b),
      s_WeakTransferTowers_St_gdL k k1 K hl (hasLift_of_weakBaseChange h.2), s_WeakTransferTowers_St_gdI k k1 K hi (tow_hi h.1)⟩

theorem solubleStep_transfers_of_tower (ac : PrimeSteps) (t : Tower k) (s : IsSolubleOrLowDegreeStep 0 k L) : StF k L := by
  obtain ⟨_, s⟩ := s.resolve_right Module.finrank_pos.not_ge
  obtain ⟨l, i⟩ := tow_sol ac t s
  exact (weak_lift_induction_consequences_hold k L (weakInduction_of_hasInduction i) (weakBaseChange_of_hasLift l)).2

theorem tow_tri (ac : PrimeSteps) (t : Tower k) (s : IsSolubleOrLowDegreeStep 0 k L) (p : ProductsExactOffLevelPlaces k) : Tri k L := by
  obtain ⟨M, i1, i2, i3, hG, hFM, hne, hg⟩ := galois_step_embedding 0 (Nat.zero_le _) k L s
  refine ⟨p, solubleStep_transfers_of_tower ac t s, M, i1, i2, i3, hG, solubleStep_transfers_of_tower ac t hFM, hne, fun g => ?_⟩
  let _ := g.toRingHom.toAlgebra
  exact solubleStep_transfers_of_tower ac (tower_of_tower_of_stp t s) (hg g)

theorem cyclotomicProducts_of_solubleStep (ac : PrimeSteps) (t : Tower k) (hS : IsSolubleOrLowDegreeStep 0 k L) (hC : CyP k) : CyP L := by
  intro T L' _ _ _ hcy
  have hcs := s_RecurrencesAndSeparation_St_cs
  have hsq := s_RecurrencesAndSeparation_St_sq
  letI a1 : Algebra k L' := ((algebraMap L L').comp (algebraMap k L)).toAlgebra
  haveI t1 : IsScalarTower k L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨k', _, _, _, _, hSq, hS'⟩ := hsq 0 T k L L' hcy hS
  haveI := hSq.2.2.1
  have tk' : Tower k' := tower_of_tower_of_stp t ((hcs k).2 0 T k')
  refine s_ProductsFromTransfers_St_gen k' L' (tow_tri ac tk' hS' (hC T k' hSq.2.2.1)) fun m hm => ?_
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨K', _, _, _, hK'⟩ := (hcs L').1 m
  letI a2 : Algebra k' K' := ((algebraMap L' K').comp (algebraMap k' L')).toAlgebra
  haveI t2 : IsScalarTower k' L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨F', _, _, _, _, hSq2, hS2⟩ := hsq 0 {m} k' L' K' hK' hS'
  letI a3 : Algebra k F' := ((algebraMap k' F').comp (algebraMap k k')).toAlgebra
  haveI t3 : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hSq2.2.2.1
  have hc3 : IsCyclotomicExtension (T ∪ {m}) k F' :=
    IsCyclotomicExtension.trans T {m} k k' F' (algebraMap k' F').injective
  have tF' : Tower F' := tower_of_tower_of_stp tk' ((hcs k').2 0 {m} F')
  have hLK : StF L' K' := solubleStep_transfers_of_tower ac (tower_of_tower_of_stp tk' hS') ((hcs L').2 0 {m} K')
  exact ⟨F', inferInstance, inferInstance, K', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a2, hSq2, tow_tri ac tF' hS2 (hC _ F' hc3), hLK, s_ProductsFromTransfers_St_tr k' L' K' (solubleStep_transfers_of_tower ac tk' hS') hLK⟩

end

theorem s_tow : St_tow := by
  intro ac k _ _ hk
  have t0 : Tower ℚ := fun _ h _ => h
  refine ⟨?_, fun cy => ?_, fun L _ _ _ _ s => ⟨weakInduction_of_hasInduction (tow_sol ac hk s).2, weakBaseChange_of_hasLift (tow_sol ac hk s).1⟩⟩
  · have h : Tower k ∧ HasL ℚ k ∧ HasWeakInductions ℚ k := hk (fun k _ _ => Tower k ∧ HasL ℚ k ∧ HasWeakInductions ℚ k)
      ⟨t0, s_SolubleTowerLemmas_weakLiftsDegreeOne ℚ ℚ (Module.finrank_self ℚ), s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)⟩
      fun k L _ _ _ _ _ _ s ⟨t, l, i⟩ => ⟨tow_up t s, s_WeakTransferTowers_St_gdL ℚ k L l (tow_sol ac t s).1,
        s_WeakTransferTowers_St_gdI ℚ k L i (tow_sol ac t s).2⟩
    exact ⟨weakInduction_of_hasInduction h.2.2, weakBaseChange_of_hasLift h.2.1⟩
  · have h : Tower k ∧ CyP k := hk (fun k _ _ => Tower k ∧ CyP k) ⟨t0, cy⟩
      fun k L _ _ _ _ _ g s ⟨t, c⟩ => ⟨tow_up t s, cyclotomicProducts_of_solubleStep ac t (Or.inl ⟨g, s⟩) c⟩
    exact weakProducts_of_exactProducts (h.2 ∅ k ⟨fun h => h.elim, fun x => Subalgebra.algebraMap_mem _ x⟩)

end GeneralLinearForms.LanglandsGroupStatements
