import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.WeakTransferTowers

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem weakInduction_of_hasInduction (h : HasWeakInductions k K) : WeakInduction k K := Proofs₂.ExactTransfers_ends.wi satake_uniqueness h

theorem weakBaseChange_of_hasLift (h : HasL k K) : WeakBaseChange k K := fun f hf => by
  obtain ⟨D, hD⟩ := h f hf
  exact ⟨D, hD.mono fun w ⟨a, h1, h2⟩ a' h' => satake_uniqueness k f _ _ _ h1 h' ▸ h2⟩

theorem tow_hi (h : WeakInduction k K) : HasWeakInductions k K := fun f hf => by
  obtain ⟨S, b, hb⟩ := Proofs₂.TemperedEverywhere_ends.par f hf
  obtain ⟨Y, hY⟩ := h f S b hb
  exact ⟨Y, b, S.eventually_cofinite_notMem.mono hb, hY⟩

theorem hasLift_of_weakBaseChange (h : WeakBaseChange k K) : HasL k K := fun f hf => by
  obtain ⟨S, a, ha⟩ := Proofs₂.TemperedEverywhere_ends.par f hf
  obtain ⟨S', hO⟩ := (numberFieldPlaces_aux_holds k K).1 S
  obtain ⟨Y, hY⟩ := h f hf
  refine ⟨Y, (hY.and S'.eventually_cofinite_notMem).mono fun w ⟨h1, h2⟩ => ?_⟩
  have := ha _ fun e => h2 ((hO w).2 e)
  exact ⟨_, this, h1 _ this⟩

theorem tow_iso (h : Function.Bijective (algebraMap k K)) : StF k K :=
  have e : Module.finrank k K = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.2 h
  (weak_lift_induction_consequences_hold k K (weakInduction_of_hasInduction (s_SphericalVectors_St_hI1 k K e)) (weakBaseChange_of_hasLift (s_SolubleTowerLemmas_weakLiftsDegreeOne k K e))).2

theorem weakProducts_of_exactProducts (h : ProductsExactOffLevelPlaces k) : WPr k := Proofs₂.TemperedEverywhere_ends.wpr fun S => by
  obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := Proofs₂.TemperedEverywhere_ends.sets s_WhittakerExponentBound_St_cS k k S ∅
  exact ⟨S₁, h1, h N S₁ h2⟩

end

end GeneralLinearForms.LanglandsGroupStatements
