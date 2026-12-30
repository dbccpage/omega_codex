import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange SymmetricPowerInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem c4g (I : AutomorphicTensorProduct.In) (ht : WXt) : C4g := by
  intro k _ π hw u hT
  let P : CF k := cf π two_pos
  have uP : P.f.Unitary := u
  have hT' : ∀ v, (P.f.loc v).Sph → CMBaseChange.Tp {P} v := hT
  have hP : CMBaseChange.IsTemperedAlmostEverywhere₃ {P} := (sph_ev I {P}).mono fun v s => hT' v (isobaric_spherical_singleton_iff.1 s)
  choose M hM using exists_tempered_weakTensor I hw uP hP
  have tm : ∀ ρ, Finsupp.toMultiset (Multiset.toFinsupp (M ρ)) = M ρ := fun ρ => Multiset.toFinsupp_toMultiset _
  obtain ⟨V, h0, h1, hr, hk⟩ := DirichletSeriesPositivity.main_symPower.{0} (RR k) (twE I (om P) (UH_om_of_unitary uP)) (fun ρ => Multiset.toFinsupp (M ρ))
    (fun ρ => ρ.1.rk) (SymmetricPowerInduction.trivialTemperedCharacter I) (fun ρ ρ' => by
      rw [Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]; exact sym_W I rfl uP hM ρ ρ') (fun ρ => ρ.1.2)
    (fun ρ => rfl) (fun ρ => by
      rw [finsupp_sum_eq_sum_map_toMultiset, tm]
      have e := rank_weakTensor I (hM ρ)
      rw [CMBaseChange.rank_one, CMBaseChange.rank_one] at e
      rw [← show rank ((M ρ).map Subtype.val) = ((M ρ).map fun ρ => ρ.1.rk).sum by simp [rank, Multiset.map_map], e]) rfl
  have h0W : Finsupp.toMultiset (V 0) = {SymmetricPowerInduction.trivialTemperedCharacter I} := by rw [h0, Finsupp.toMultiset_single, one_smul]
  have h1W : (Finsupp.toMultiset (V 1)).map Subtype.val = {P} := by
    rw [h1, tm]; exact SymmetricPowerInduction.M_one I uP (hM _)
  have hrW : ∀ j, (Finsupp.toMultiset (V (j + 1))).bind M =
      Finsupp.toMultiset (V (j + 2)) + (Finsupp.toMultiset (V j)).map (twE I (om P) (UH_om_of_unitary uP)) := fun j => by
    have e := congrArg Finsupp.toMultiset (hr j)
    rw [toMultiset_finsupp_sum_smul, map_add, ← Finsupp.toMultiset_map] at e
    simpa only [tm] using e
  have Q := SymmetricPowerInduction.q_all I ht uP hT' hM (W := fun j => Finsupp.toMultiset (V j)) h0W h1W hrW
  refine ⟨fun j => (Finsupp.toMultiset (V j)).map Subtype.val, ?_, h1W, fun j => ⟨unit_val _, ?_, fun v a b s hab => ⟨?_, (Q j).2 v a b s hab⟩⟩⟩
  · show (Finsupp.toMultiset (V 0)).map Subtype.val = _
    rw [h0W, Multiset.map_singleton]; rfl
  · have e := hk j
    rw [finsupp_sum_eq_sum_map_toMultiset] at e
    rw [← e]; simp [rank, Multiset.map_map]
  · intro x m
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact (Q j).1 v s ρ hρ
end SolubleTowers
