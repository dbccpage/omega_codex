import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements

noncomputable section
namespace ProPGrothendieck.IR
theorem if_and {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {T T' U : ℕ → Cardinal → (_ _ _ : Prop) → Prop} (h : ForallClosedSurfaceGroupSetting p K T) (h' : ForallClosedSurfaceGroupSetting p K T')
    (k : ∀ g d s c i, T g d s c i → T' g d s c i → U g d s c i) : ForallClosedSurfaceGroupSetting p K U := by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3
  exact k _ _ _ _ _ (h Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3) (h' Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3)
theorem if_of (i1 : ProPGrothendieck.IR.I1) (i2 : ProPGrothendieck.IR.I2) (i3 : ProPGrothendieck.IR.I3) : ProPGrothendieck.IR.IrreducibleLayersCriterion := by
  intro p _ K _ hp sp
  have : CharZero K := by
    obtain ⟨F, _, _, -, ⟨j⟩⟩ := sp
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
    exact j.charZero
  exact if_and (if_and (U := fun _ _ s c i => s → c ∧ i) (i1 p K hp sp) (i2 p K hp) fun _ _ _ _ _ a b s => ⟨a s, b s⟩) (i3 p K hp sp) fun _ _ _ _ _ a b => ⟨a, fun o => b o.1 o.2⟩
end ProPGrothendieck.IR
