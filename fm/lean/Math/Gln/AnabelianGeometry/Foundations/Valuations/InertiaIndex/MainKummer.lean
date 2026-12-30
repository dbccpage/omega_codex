import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.DecompositionGroupOrderKummer
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerRamificationIndex_holds : KummerRamificationIndex := by
  intro k L A _ _ _ _ _ l S hB z hz H hH
  letI := layerConstantAlgebra H
  intro W si hsi V hVW
  classical
  have hl : l.Prime := hB.2.2.2.2.1
  obtain ⟨N, hNn, hN, hNH⟩ := exists_normal_isOpen_le_tower hB H hH
  haveI := hNn
  obtain ⟨a, ha⟩ := (galois_towerGroup_isProL k L A l S hB).2.2.2 N hNn hN
  have hpa : si ^ (l ^ a) ∈ H := hNH (by rw [← ha]; exact N.pow_index_mem si)
  have h1 : 1 ≤ l ^ a := Nat.one_le_pow _ _ hl.pos
  have hdv := (pow_mem_iff_leastExponent_dvd H si (l ^ a) h1 hpa (l ^ a)).1 hpa
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hl).1 hdv
  refine ⟨b, hb, ?_⟩
  intro tV htV x hx t ht
  obtain ⟨γ, π, hπ0, hπ1, hgen, hpt, hiffN, hdec⟩ :=
    canonicalElement_generates_layer_stabilizer hB z hz W si hsi N hN x hx t ht
  obtain ⟨r, hr, π', hπ'0, hπ'1, hgen', hpt'⟩ :=
    galoisLayer_decompositionGroup_over_openLayer hB H hH N hN hNH W si hsi.1 γ hiffN hdec V hVW tV htV
  set Wm := intermediateFieldPlaceBelow (IntermediateField.fixedField N) W with hWm
  obtain ⟨i, hi⟩ := hgen π' hπ'0
  obtain ⟨j, hj⟩ := hgen' π hπ0
  have hπ0' : Wm.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have heq : Wm.valuation π = Wm.valuation π' := eq_of_mutual_zpow_of_lt_one hπ0' hπ1 hπ'1 hj hi
  have hfin : Wm.valuation
      ((IntermediateField.inclusion (IntermediateField.fixedField_antitone hNH) tV) ^ (l ^ b)) =
      Wm.valuation (algebraMap L (IntermediateField.fixedField N) t) := by
    rw [map_pow, hpt', hpt, ← heq, ← pow_mul, ← hb, mul_comm, hr]
  have h2 := (valuation_comap_eq_iff₂ (algebraMap (IntermediateField.fixedField N) (twT k L A l S)) W.1 _ _).1
    hfin
  rw [map_pow, ← IsScalarTower.algebraMap_apply] at h2
  exact h2

end G
end PadicSections

end
