import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification IntermediateField
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ)
def ModPCharacterKernel : Subgroup G := ((Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp χ).ker
def CharactersOfWeight (j : ℕ) : Set (ModPCharacterKernel χ →* Multiplicative (ZMod p)) := {φ ∈ ContinuousCharactersModN p (ModPCharacterKernel χ) | ∀ (d : G) (u u' : ModPCharacterKernel χ), u.1 = d * u' * d⁻¹ → (φ u).toAdd = PadicInt.toZMod (χ d : ℤ_[p]) ^ j * (φ u').toAdd}
def CharactersLiftingToPadicInt : Set (ModPCharacterKernel χ →* Multiplicative (ZMod p)) := {φ | ∃ z : ModPCharacterKernel χ →ₜ* Multiplicative ℤ_[p], ∀ u, (φ u).toAdd = PadicInt.toZMod (z u).toAdd}
def WeightCharacterCountBound : Prop := ∀ j < p - 1, (CharactersOfWeight χ j).encard ≤ if j ≤ 1 then p ^ 2 else p
end
abbrev PadicAbsoluteGaloisGroup₄ (p : ℕ) [Fact p.Prime] := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
def PlacesAreEmbeddings : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : Type) [Field N] [CharZero N] [IsAlgClosure ℚ N] (w : Ideal (𝓞 N)), RestrictedRamification.IsPlaceOver₃ p w → ∃ ι : N →+* PadicAlgCl p, (∀ a : 𝓞 N, a ∈ w ↔ ‖ι a‖ < 1) ∧
  ∀ g : N ≃ₐ[ℚ] N, g • w = w ↔ ∃ s : PadicAbsoluteGaloisGroup₄ p, ∀ a, ι (g a) = s (ι a)
def LocalCyclotomicSurjectiveBound : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Function.Surjective (cy p ℚ_[p] (PadicAlgCl p)) ∧ WeightCharacterCountBound (cy p ℚ_[p] (PadicAlgCl p))
def LiftableCharacterIsTransfer : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (χ : G →* ℤ_[p]ˣ) (α : ModPCharacterKernel χ →* _), Continuous χ → Function.Surjective χ → B.CocyclesDivisible χ (ModPCharacterKernel χ) → B.CocyclesDivisible χ (α.ker.map (ModPCharacterKernel χ).subtype) → α ∈ ContinuousCharactersModN p (ModPCharacterKernel χ) → (∀ u, α u = 1 ↔ (p : ℤ_[p]) ^ 2 ∣ χ u.1 - 1) → ∀ β ∈ CharactersLiftingToPadicInt χ, B.IsTransferFromKernel α β
def DecompositionCyclotomicBound : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ => PrimeSplitsCompletely p K → ∀ x : Ideal (𝓞 M), RestrictedRamification.IsPlaceOver₃ p x → ∀ χ, χ = (cy p K M).comp (stabilizer _ x).subtype → Function.Surjective χ ∧ WeightCharacterCountBound χ ∧ ¬ CharactersOfWeight χ 1 ⊆ CharactersLiftingToPadicInt χ
def ActionOnMapsToPadicInt : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (χ : G →* ℤ_[p]ˣ) (σ τ ρ : G ≃ₜ* G), Continuous χ → Function.Surjective χ → WeightCharacterCountBound χ → ¬ CharactersOfWeight χ 1 ⊆ CharactersLiftingToPadicInt χ → (∀ u, χ (σ u) = χ u ∧ χ (τ u) = χ u) →
  (⇑ρ = σ^[p - 1] ∨ ρ ∘ τ ∘ σ = σ ∘ τ) → PowerFixesPadicHoms p (ModPCharacterKernel χ) ρ → FixesPadicHomsModP p (ModPCharacterKernel χ) ρ
def InnerOnOpenDecompositionParts : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ => ∀ σ : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M), (∀ x : Ideal (𝓞 M), RestrictedRamification.IsPlaceOver₃ p x → ∃ g, ∀ u, u • x = x → (∀ z : M, z ^ p = 1 → u z = z) → σ u = g * u * g⁻¹) → ∃ g, ∀ u, σ u = g * u * g⁻¹
def MapsTrivialOnCharacters : Prop := ForallProfiniteGroupsPrime fun p _ Q _ _ _ => (∀ V : OpenNormalSubgroup Q, ∃ e, V.toSubgroup.index = p ^ e) → (ContinuousCharactersModN p Q).Finite → ∀ z : Q ≃ₜ* Q, (∀ φ ∈ ContinuousCharactersModN p Q, ∀ u, φ (z u) = φ u) →
  ∀ V : OpenNormalSubgroup Q, ∃ k, ∀ u, u⁻¹ * z^[p ^ k] u ∈ V
def AutomorphismsDescendToGaloisQuotient : Prop := ForallGeometricallyProPGroups fun p _ _ E _ _ _ M _ _ _ π => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ z : E ≃ₜ* E, ∃ σ : (M ≃ₐ[ℚ] M) ≃ₜ* (M ≃ₐ[ℚ] M), ∀ e, π (z e) = σ (π e)
def ProfiniteWithKummerCharacters : Prop := ForallGeometricallyProPGroups fun p _ Ω E _ _ t _ _ _ j π => CompactSpace E ∧ TotallyDisconnectedSpace E ∧ Continuous π ∧ Function.Surjective π ∧ (∀ V : OpenNormalSubgroup π.ker, ∃ e, V.toSubgroup.index = p ^ e) ∧
  (ContinuousCharactersModN p π.ker).Finite ∧ Subgroup.center π.ker = ⊥ ∧ ∀ u ∈ Ge ℚ⟮t⟯, ∀ e : π.ker, e.1 = j u → ((∀ φ ∈ ContinuousCharactersModN p π.ker, φ e = 1) ↔ ∀ y : Ω, y ^ p = t ∨ y ^ p = 1 - t → u y = y)
def CentralisingLiftsExist : Prop := ForallGeometricallyProPGroups fun p _ _ _ _ _ _ M _ _ _ π => ∀ g ∈ PrimeToPLocalClosure p ℚ M, ∃ e, π e = g ∧ ∀ q ∈ π.ker, Commute e q
def ForAllGeometricAutomorphisms (T : ∀ (_ : ℕ) (Ω E : Type) [Field Ω] [CharZero Ω] (t : Ω) [Group E] [TopologicalSpace E], ((Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E) → (P : Subgroup E) → (P ≃ₜ* P) → (E → E) → Prop) : Prop :=
  ForallGeometricallyProPGroups fun p _ Ω E _ _ t _ _ _ j π => ∀ (y : π.ker ≃ₜ* π.ker) (z : E → E), (∀ u : π.ker, z u = y u) → T p Ω E t j π.ker y z
def GaloisImageCentraliser : Prop := ForAllGeometricAutomorphisms fun _ _ E _ _ _ _ _ j P _ z => (∀ e : E, ∃ q ∈ P, ∀ u ∈ P, z (e * u * e⁻¹) = q * e * z u * (q * e)⁻¹) → IsAnharmonicTimesGalois j z Eq
def GaloisImageNormaliserOnCharacters : Prop := ForAllGeometricAutomorphisms fun p _ E _ _ _ _ _ j P _ z => (∀ U : OpenSubgroup E, ∃ W : OpenSubgroup E, ∀ e ∈ W, ∃ f ∈ U, ∀ u ∈ P, z (f * u * f⁻¹) = e * z u * e⁻¹) →
  IsAnharmonicTimesGalois j z fun a b => ∀ φ ∈ ContinuousCharactersModN p P, ∀ a' b' : P, a'.1 = a → b'.1 = b → φ a' = φ b'
def NormaliserImplications₂ : Prop := (PlacesAreEmbeddings → LocalCyclotomicSurjectiveBound → LiftableCharacterIsTransfer → DecompositionCyclotomicBound) ∧ (DecompositionCyclotomicBound → ActionOnMapsToPadicInt → InnerOnOpenDecompositionParts → A0) ∧ (FixedFieldExamples → A0 → A1) ∧ (ProfiniteWithKummerCharacters → AutomorphismsDescendToGaloisQuotient ∧ GaloisImageCentraliser ∧ GaloisImageNormaliserOnCharacters ∧ (MapsTrivialOnCharacters → CentralisingLiftsExist)) ∧ (ProfiniteWithKummerCharacters → A1 → MapsTrivialOnCharacters → AutomorphismsDescendToGaloisQuotient → CentralisingLiftsExist → GaloisImageCentraliser → GaloisImageNormaliserOnCharacters → B0) ∧ (PlacesAreEmbeddings → C0)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
