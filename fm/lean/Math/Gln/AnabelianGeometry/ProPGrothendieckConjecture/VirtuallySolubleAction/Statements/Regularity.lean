import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.TensorExtensions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def IsRegularInEveryOrder {R J : Type} [CommRing R] (ξ : J → R) : Prop := ∀ (T : Set J), ∀ j ∉ T, ∀ a, a * ξ j ∈ Ideal.span (ξ '' T) → a ∈ Ideal.span (ξ '' T)
def CharacterFamilyRegularity : Prop := ForAllCharacterFamilies fun p _ U V _ _ _ _ _ x _ => ∀ (θ : U →* Br p V) (j : U → V) (r : V →* U), ∀ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j → Continuous r → (∀ y, r (j y) = y) → (∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y) → IsRegularInEveryOrder (θ ∘ x - 1)
def KoszulExactAtEnds : Prop := ∀ (R J : Type) [CommRing R] [Fintype J] (ξ : J → R), IsRegularInEveryOrder ξ → (∀ w : J → R, ∑ i, ξ i * w i = 0 → ∃ m : Matrix J J R, (∀ i j, m i i = 0 ∧ m i j = -m j i) ∧ w = m.mulVec ξ) ∧ (3 ≤ Fintype.card J →
  (∀ w : J → R, (∀ i j, ξ i * w j = ξ j * w i) → ∃ a : R, w = a • ξ) ∧ ∀ m : Matrix J J R, (∀ i j k, m i i = 0 ∧ m i j = -m j i ∧ ξ i * m j k + ξ j * m k i + ξ k * m i j = 0) → ∃ w : J → R, ∀ i j, m i j = ξ i * w j - ξ j * w i)
def TensorExtensionFoxMatrices : Prop := ForAllCharacterFamilies fun p _ U V _ _ _ _ h x F => ∀ (I : Type) [Fintype I] (θ : I → U →* Br p V) (ω : U →* Br p V) (g : I → U → Br p V), (∀ i, F (θ i) ∧ g i ∈ CocycleSectionsAlongFamily (θ i)) → F ω →
  ∃ (α : U → Fin h ⊕ Fin h → Matrix (Finset I) (Finset I) (Br p V)) (δ : Fin h ⊕ Fin h → Matrix (Finset I) (Finset I) (Br p V)), ∀ Ψ Z, Z = IsTensorCocycle (fun i => (vl Ψ).toMonoidHom.comp (θ i)) (fun i => vl Ψ ∘ g i) ((vl Ψ).toMonoidHom.comp ω) →
    (∀ b, Z b → ∀ y, b y = ∑ j, ((α y j).map (vl Ψ)).mulVec (b (x j))) ∧ ∀ w : _ → Finset I → ℂ_[p], ∑ j, ((δ j).map (vl Ψ)).mulVec (w j) = 0 ↔ ∃ b, Z b ∧ b ∘ x = w
def ExpansionsAndFreeLinesDense : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ (t : ContinuousCharacterPoint p V) (θ : V →* Br p V), t.1 ∈ FiniteOrderCharacters₂ p V → (∀ Ψ y, vl Ψ (θ y) = Ψ.1 y) → ∃ (n : ℕ) (e : Br p V →+* MvPowerSeries (Fin n) ℂ_[p]), Function.Injective e ∧ (∀ f, constantCoeff (e f) = vl t f) ∧
  ∀ x : V → ℂ_[p], Continuous x → (∀ y z, x (y * z) = x y + x z) → ∃ s : MvPowerSeries (Fin n) ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p], (∀ f, PowerSeries.constantCoeff (s f) = constantCoeff f) ∧
    (∀ y, s (e (θ y)) = t.1 y • PowerSeries.rescale (x y) (PowerSeries.exp _)) ∧ ((∀ y, x y = 0 → θ y = 1) → Function.Injective (s ∘ e)) ∧
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] (ω : U →* Br p V) (y : Finset U), Dense (Subgroup.closure (y : Set U) : Set U) → (∃ j : U → V, ∃ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j ∧ ∀ Ψ u, vl Ψ (ω u) = Ψ.1 (j u) * ζ u) → ∀ c ∈ CocycleSectionsAlongFamily ω, ∀ k, Continuous fun u => PowerSeries.coeff k (s (e (c u)))
def LineForCountablyManyWalls : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ R : ℕ → Pt p V → Prop, (∀ n, HoldsAtGeneralFiniteOrderPoints (R n)) → (∃ y, HoldsOffThinSet fun ψ : Pt p V => ψ y ≠ 1) → ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ Function.Surjective l ∧
  ∀ n, {ψ | ψ ∈ FiniteOrderCharacters₂ p V ∧ l.ker ≤ ψ.ker ∧ ¬ R n ψ}.Finite
section
variable {L Γ : Type} [Field L] {r : ℕ} (ρ : Γ → Matrix (Fin r) (Fin r) L)
def dm : ℕ × ℕ × (ℕ → ℕ) := let A := Submodule.span L (Set.range ρ); let J := Submodule.span L {a ∈ A | IsNilpotent a}; (Module.finrank L A, Module.finrank L J, fun i => Module.finrank L ↥(J ^ i * ⊤))
end
def GG : Prop := ∀ (R Γ : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] [Group Γ] r (ρ : Γ →* Matrix (Fin r) (Fin r) R), (∀ g ∈ commutator Γ, IsNilpotent (ρ g - 1)) → ∃ d ≠ 0, ∃ m, ∀ (L : Type) [Field L] (e : R →+* L), e d ≠ 0 → dm (fun g => (ρ g).map e) = m
def NilpotentLiftRankLowerBound : Prop := ∀ (C Ω Γ : Type) [Field C] [CharZero C] [Field Ω] [Group Γ] (ι : PowerSeries C →+* Ω) r (ρ : Γ →* Matrix (Fin r) (Fin r) (PowerSeries C)) (E : Matrix (Fin r) (Fin r) (PowerSeries C)) (E' : Matrix (Fin r) (Fin r) Ω)
  (e f h : Matrix (Fin r) (Fin r) C) (w : Fin r → ℤ) A A₀ (k : ℕ), Function.Injective ι → (∀ g ∈ commutator Γ, IsNilpotent (ρ g - 1)) → A = Submodule.span Ω (Set.range fun g => (ρ g).map ι) →
  A₀ = Submodule.span C (Set.range fun g => (ρ g).map PowerSeries.constantCoeff) → dm (fun g => (ρ g).map ι) = dm (fun g => (ρ g).map PowerSeries.constantCoeff) → (∀ a ∈ A, E.map ι * a - a * E.map ι ∈ A) → E' - E.map ι ∈ A → IsNilpotent E' →
  e = E.map PowerSeries.constantCoeff → h = e * f - f * e → (∀ a ∈ A₀, f * a - a * f ∈ A₀) → h * e - e * h - 2 • e ∈ A₀ → h * f - f * h + 2 • f ∈ A₀ → h.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C)) →
  Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} ≤ (E' ^ k).rank
def W2 : Prop := ∀ (C : Type) [Field C] [CharZero C] [IsAlgClosed C] (r j : ℕ) (H E : Matrix (Fin r) (Fin r) (PowerSeries C)) (A : Submodule (PowerSeries C) (Matrix (Fin r) (Fin r) (PowerSeries C))) (D : _ → Matrix (Fin r) (Fin r) (PowerSeries C)),
  (∀ a, D a = H * a - a * H - ((j : PowerSeries C) * PowerSeries.X) • a.map (PowerSeries.derivative (R := C)) - 2 • a) → (∀ a ∈ A, D a ∈ A) → D E ∈ A → ∃ ν, ν - E ∈ A ∧ ∀ c, ∃ m, ∀ i k, PowerSeries.X ^ c ∣ D^[m] ν i k
def OfY : Prop := (BoundedRingNoetherianFactorial → CharacterFamilyRegularity ∧ LineForCountablyManyWalls ∧ (SectionsFoxVectorsFibres → TensorExtensionFoxMatrices) ∧ (LeafTranslationRingHom → ExpansionsAndFreeLinesDense)) ∧ (S2 → NilpotentLiftRankLowerBound)
end ProPGrothendieck.VirtuallySolubleAction
