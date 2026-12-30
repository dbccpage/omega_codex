import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_ext_toZModPow {a b : ℤ_[p]} (h : ∀ k, PadicInt.toZModPow k a = PadicInt.toZModPow k b) : a = b :=
  PadicInt.ext_of_toZModPow.1 h

def reduceContinuousFunction {j : ℕ} {Φ : (Fin j → ℤ_[p]) → ℤ_[p]} (h : Continuous Φ) (k : ℕ) : LC p j k :=
  ⟨fun t => PadicInt.toZModPow k (Φ t), (isLocallyConstant_toZModPow₉ k).comp_continuous h⟩

theorem existsUnique_isMeasureIntegral {j : ℕ} {Φ : (Fin j → ℤ_[p]) → ℤ_[p]} (h : Continuous Φ) (a : ∀ k, LC p j k → ZMod (p ^ k)) (ha : IsPadicMeasure a) :
    ∃! b, IsMeasureIntegral a Φ b := by
  obtain ⟨b, hb⟩ := exists_padicInt_of_compatible_residues₂ (fun k => a k (reduceContinuousFunction h k)) fun k k' hk =>
    (ha.2 k' k (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _ fun t => by
      change PadicInt.toZModPow k (Φ t) = ZMod.castHom (pow_dvd_pow p hk) _ (PadicInt.toZModPow k' (Φ t))
      rw [ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ hk]).symm
  refine ⟨b, fun k φ e => ?_, fun b' hb' => padicInt_ext_toZModPow fun k => ?_⟩
  · rw [hb, show φ = reduceContinuousFunction h k from LocallyConstant.ext e]
  · rw [hb, hb' k (reduceContinuousFunction h k) fun _ => rfl]

theorem cocycle_integration : CocycleIntegration := by
  intro p _ G _ _ χ j Φ h
  refine ⟨existsUnique_isMeasureIntegral h, fun m hm => ?_⟩
  choose κ hκ _ using fun g => existsUnique_isMeasureIntegral h (m g) (hm.1 g)
  have e : ∀ g k, PadicInt.toZModPow k (κ g) = m g k (reduceContinuousFunction h k) := fun g k => (hκ g k _ fun _ => rfl).symm
  refine ⟨κ, continuous_of_isLocallyConstant_toZModPow₂ _ fun k => ?_, hκ, fun g g' b hb => padicInt_ext_toZModPow fun k => ?_⟩
  · simp only [e]
    exact hm.2.2.1 k _
  · have h' : Continuous fun t => b * Φ t := continuous_const.mul h
    rw [map_add, map_mul, e, e, e, hm.2.2.2 g g' k _ (reduceContinuousFunction h' k) fun t => ?_,
      (hm.1 g').2 k k (AddMonoidHom.mulLeft (PadicInt.toZModPow k b)) (reduceContinuousFunction h k) (reduceContinuousFunction h' k) fun t => ?_]
    · rfl
    · exact map_mul (PadicInt.toZModPow k) _ _
    · change PadicInt.toZModPow k (b * Φ t) = _ * PadicInt.toZModPow k _
      rw [← hb, map_mul, map_pow]
      rfl
end ProPGrothendieck.MeasureValuedCocycles
