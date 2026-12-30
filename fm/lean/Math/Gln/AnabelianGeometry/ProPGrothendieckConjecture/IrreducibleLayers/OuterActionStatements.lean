import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def NearIdentityKeepsOuterAction (p : ℕ) [Fact p.Prime] {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (K : Subfield k) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q) : Prop :=
  ∃ S : Finset Ω, ∀ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) → (∀ z ∈ K, s (algebraMap k Ω z) = algebraMap k Ω z) → ∃ c : MulAut Q, Continuous c ∧ (∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' →
    om p (c ∘ a) (c ∘ b) l l' = (cyclotomicCharacter Ω p s : ℤ_[p]ˣ) * om p a b l l') ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y y', j y' = e * j y * e⁻¹ → j (c y') = e' * j (c y) * e'⁻¹
def ForallOuterActionSetting (p : ℕ) [Fact p.Prime] (T : ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (K : Subfield k) [Algebra.IsAlgebraic K k], IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ F _ _ _ _ _ _ j π =>
  ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T g (Algebra.trdeg k F) (NearIdentityKeepsOuterAction p K j π a b) (IrreducibleOnCofinalLayers p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
    ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0)
def ArithmeticActionCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForallOuterActionSetting p fun _ _ r s c i => r ∧ s ↔ c ∧ i
def OuterActionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallOuterActionSetting p fun g t _ _ c i => g = r → t = d → c → ¬ i
def TorsionUnitsOfGroupRing : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A] [Finite A] (s : MonoidAlgebra ℤ_[p] A) (n : ℕ), p ≠ 2 → IsPGroup p A → s ^ p ^ n = 1 → ∃ a, s = .of _ _ a
def CentralizesModuloInner {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) (c : MulAut Q) : Prop := Continuous c ∧ ∀ k ∈ G, c * k * c⁻¹ * k⁻¹ ∈ MulAut.conj.range
def CentralizerFiniteOrderOnHomology : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ _ _ _ _ _ => IrreducibleOnCofinalLayers p (cs G) → ∀ c U, CentralizesModuloInner G c → IsOpenCharacteristicSubgroup U → ∃ n ≠ 0, ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ ⇑(c ^ n) = l
def CentralizerDescentStep : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ O _ _ _ _ => ∀ c, CentralizesModuloInner G c → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ c = l) → (∀ U, IsOpenCharacteristicSubgroup U → ∃ n ≠ 0, ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ ⇑(c ^ n) = l) →
  ∀ U ≤ O, IsOpenCharacteristicSubgroup U → ⁅O, O⁆ ≤ U → ∃ a ∈ O, ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y, l (c y) = l (a * y * a⁻¹)
def IrreducibleLayerChain : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ _ _ _ _ _ => IrreducibleOnCofinalLayers p (cs G) → ∃ L : ℕ → Subgroup Q, (∀ n, IsOpenCharacteristicSubgroup (L n) ∧ ActsIrreduciblyOnLayer p (cs G) (L n) ∧ L (n + 1) ≤ L n ∧ ⁅L n, L n⁆ ≤ L (n + 1)) ∧ ⨅ n, L n = ⊥
def Z1 : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ _ _ _ _ _ => IrreducibleOnCofinalLayers p (cs G) → ∃ N : OpenSubgroup Q, ∀ c, CentralizesModuloInner G c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range
def F1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForallOuterActionSetting p fun _ _ r s c _ => r → s → c
def F4 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForallOuterActionSetting p fun _ _ r s c i => (s → i) ∧ (c → r ∧ (i → s))
def OfF : Prop := (TorsionUnitsOfGroupRing → CentralizerDescentStep) ∧ (TorsionPointsOffHypersurfaceGenerate → Y1 → Y2 → G3 → G4 → T2 → R3 → SmallLayersNoCommutingPowers → IrreducibleLayerChain) ∧ (CentralizerFiniteOrderOnHomology → CentralizerDescentStep → IrreducibleLayerChain → Z1) ∧ (Z1 → IrreducibleLayersCriterion → F1) ∧ (IrreducibleLayersCriterion → F4) ∧ (F1 → F4 → ArithmeticActionCriterion) ∧ (IrreducibleLayersCriterion → IrreducibleLayersExample → OuterActionExample)
end ProPGrothendieck.IR
