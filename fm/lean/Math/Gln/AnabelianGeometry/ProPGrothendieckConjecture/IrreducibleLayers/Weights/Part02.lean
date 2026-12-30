import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements

noncomputable section
namespace ProPGrothendieck.IR
theorem inertiaCharacterExample_of_irreducible (im : ProPGrothendieck.IR.IrreducibleLayersExample) : ProPGrothendieck.IR.InertiaCharacterExample := by
  intro q r d hq h2 hr hd H
  have : Fact q.Prime := ⟨hq⟩
  refine im q r d h2 hr hd ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ hs hk hu g a b hS hP hh hg ht
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure R Ω)
  refine H q ℚ_[q] h2 Ω Q E F A R j π hF hR hj hi hπ hs hk hu g a b hS hP rfl hg ht ?_
  let ι : algebraicClosure ℚ_[q] Ω →ₐ[ℚ_[q]] PadicAlgCl q := IsAlgClosed.lift
  refine ⟨ι.toRingHom, m, ∅, hm, ?_, fun e c _ _ _ hc => hh e c hc⟩
  have : IntermediateField.adjoin ℚ_[q] (Set.range fun c : ℚ_[q] => ι.toRingHom (algebraMap _ _ c)) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨c, (ι.commutes c).symm⟩
  rw [this]
  infer_instance
end ProPGrothendieck.IR
