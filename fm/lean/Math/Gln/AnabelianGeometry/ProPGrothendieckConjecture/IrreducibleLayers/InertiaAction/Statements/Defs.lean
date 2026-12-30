import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements

noncomputable section
namespace ProPGrothendieck.IR.J2
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] (j : Q →* E) {g : ℕ} (a b : Fin g → Q)
def ElementActsOnSecondHomologyBy (e : E) (u : ℤ_[p]ˣ) : Prop := ∃ c : Q → Q, (∀ y, j (c y) = e * j y * e⁻¹) ∧ ∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (c ∘ a) (c ∘ b) l l' = u * om p a b l l'
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (π : E →* (Ω ≃ₐ[F] Ω)) (R : Subalgebra K Ω)
def HasInfiniteInertiaCharacter : Prop := ∃ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)) (e : E) (u : ℤ_[p]ˣ), m.IsMaximal ∧
  FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧
    (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) ∧ ElementActsOnSecondHomologyBy p j a b e u ∧ ¬ IsOfFinOrder u
end
def ForallInertiaActionSetting (T : ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p g (Algebra.trdeg K F) ((∀ e u, π e ∈ Ge F → ElementActsOnSecondHomologyBy p j a b e u → IsOfFinOrder u) ∧ HasInfiniteInertiaCharacter p j a b π R)
    (G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def InfiniteInertiaCriterion : Prop := ForallInertiaActionSetting fun _ _ _ h s c => h → s → c
def InfiniteInertiaExample : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallInertiaActionSetting fun p g t h s _ => p = q → g = r → t = d → h → ¬ s
end ProPGrothendieck.IR.J2
