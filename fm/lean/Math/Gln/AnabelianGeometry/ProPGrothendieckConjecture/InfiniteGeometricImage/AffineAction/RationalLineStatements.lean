import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.HyperbolicCurves (lg lw)
section
variable {k : Type} [Field k] (α β : k) {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧))
def OnPositiveRationalLine : Prop := ∃ (a b : ℕ) (η : k), 0 < a ∧ a < b ∧ α = a * η ∧ β = b * η
def HasFiniteRankStableSet (S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧)) : Prop := ∃ (A : Subalgebra k k⟦X⟧) (m : ℕ) (M : AddSubgroup (Fin r → PolynomialPowerSeries k⟦X⟧)), Transcendental A (X : k⟦X⟧) ∧ (∀ x ∈ M, x ∈ S ∧ de α β μ B 0 x ∈ M ∧ ∀ f, mp A.val.toRingHom f • x ∈ M) ∧
  (∀ x : Fin m → M, ∃ f : Fin m → PolynomialPowerSeries A, f ≠ 0 ∧ ∑ i, mp A.val.toRingHom (f i) • (x i).1 = 0) ∧ ∀ x ∈ S, ∃ f ≠ 0, ∃ y ∈ Submodule.span (PolynomialPowerSeries k⟦X⟧) (M : Set (Fin r → PolynomialPowerSeries k⟦X⟧)), ∀ a, X ∣ C f * x a - y a
def PowersBoundedDegree : Prop := ∃ D, ∀ N a b i n j, cf i n j ((de α β μ B 0)^[N] (Pi.single b 1) a) ≠ 0 → i ≤ D
def HigherCoeffsConstant (z : ℕ → PolynomialPowerSeries (Polynomial k)) : Prop := ∀ n j i, ((coeff (j + 1) (z n)).coeff i).natDegree = 0
end
def LocallyFiniteLineConnections : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] r (ρ : Fin r → k) (B : Matrix (Fin r) (Fin r) (Polynomial k)) D, (∀ a b, B a b ≠ 0 → ρ a = ρ b) →
  (∀ N a b, ((fun g : Matrix _ _ _ => g.map Polynomial.derivative + B * g)^[N] 1 a b).natDegree ≤ D) → ∃ (g : Matrix _ _ _) (c ν : Fin r → k), IsUnit g ∧ g.map Polynomial.derivative + B * g = g * diagonal (.C ∘ c) ∧ ∀ a b, g a b ≠ 0 → ρ a = ν b
def BoundedDegreeOfFiniteRank : Prop := P.ForallAlgClosedWeights fun k _ α β r => ∀ (μ : Fin r → k) B, OnPositiveRationalLine α β → Tm α β (β - α) μ μ B = 0 → HasFiniteRankStableSet α β μ B ⊤ → PowersBoundedDegree α β μ B
def RationalLineWeightsAgree : Prop := P.ForallAlgClosedWeights fun k _ α β r => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (j j' : k⟦X⟧ →ₐ[k] Ω) (μ μ' : Fin r → k) B B' u, OnPositiveRationalLine α β → j X ≠ 0 → j' X = j X → Tm α β (β - α) μ μ B = 0 → Tm α β (β - α) μ' μ' B' = 0 → PowersBoundedDegree α β μ B → PowersBoundedDegree α β μ' B' →
  IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u → ∃ π : Equiv.Perm (Fin r), μ' ∘ π = μ
def RationalLineTwoLeafPoints : Prop := P.ForallAlgClosedWeights fun k _ α β r => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (j j' : k⟦X⟧ →ₐ[k] Ω) (μ μ' : Fin r → k) B B' u N z Φ Φ', OnPositiveRationalLine α β → j X ≠ 0 → j' X = j X → IsErrorLoweredFlag α β μ B 0 N z Φ → IsErrorLoweredFlag α β μ' B' 0 N z Φ' → HigherCoeffsConstant z → IsNilpotent (B.map constantCoeff) →
  (∀ n, HasFiniteRankStableSet α β μ B (Φ n) ∧ HasFiniteRankStableSet α β μ' B' (Φ' n)) → IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u →
  (∀ n, (Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' (Φ n : Set _))).map u.mulVecLin = Submodule.span _ ((mp j'.toRingHom ∘ ·) '' (Φ' n : Set _))) → (∀ n, ∃ S, IsCompl (Φ n) S) →
  ∃ c : ℕ, ∑ a, μ' a = ∑ a, μ a ∧ ∑ a, μ' a ^ 2 + 2 * α * β * c = ∑ a, μ a ^ 2
def IsUnipotentOnCoset {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (x : Q → ℂ_[p]) (t : U →* ℂ_[p]) (u : MulAut Q) : Prop := ∃ (u' : U → U) (N : ℕ), (∀ y, (u' y : Q) = u y) ∧
  ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ∀ c ∈ ContinuousTwistedCocycles (t * s), (fun b => b ∘ u' - b)^[N] c = 0
def InnerErrorsAffine : Prop := P.ForallWeightPlanes fun p _ _ _ _ G θ d α β U x a => MulAut.conj.range ≤ G → ∀ m, IsOneWeightModulo (U.map MulAut.conj) θ d α β m → ∃ z, HigherCoeffsConstant z ∧ ∀ t ∈ FiniteOrderCharacters₂ p U, Lw ((⁅U, U⁆ : Subgroup _).map MulAut.conj) θ d α β (PlaneCharacter x a t) m z
def BoundedCoefficientsRationalLine : Prop := P.ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => (∀ y, x y ∈ (zC p).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ u γ, d = .single u γ → IsUnipotentOnCoset x t u → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B →
  IsNilpotent (B.map constantCoeff) ∧ ∀ n, HasFiniteRankStableSet α β μ B ((WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b))
def NoOneRootPlane : Prop := VirtuallySolubleAction.ForAllGroupRingPairs fun p _ _ _ _ _ G θ _ U => ∀ α β x a, α ≠ 0 → OnPositiveRationalLine α β → MulAut.conj.range ≤ G → (∀ y, x y ∈ (zC p).range) →
  ¬ ∀ t ∈ FiniteOrderCharacters₂ p U, ∃ u ∈ G, ∃ γ, IsWeightPlane θ (.single u γ) α β U x a ∧ IsOneWeightModulo (U.map MulAut.conj) θ (.single u γ) α β 1 ∧ IsUnipotentOnCoset x t u
def LogTranscendentalOverBounded : Prop := ∀ (p : ℕ) [Fact p.Prime], Transcendental (Algebra.adjoin ℂ_[p] (Set.range fun g : ℤ_[p]⟦X⟧ => (g.map (zC p)).subst (exp ℂ_[p] - 1))) (X : ℂ_[p]⟦X⟧)
def OfC : Prop := (LogTranscendentalOverBounded → BoundedCoefficientsRationalLine) ∧ (LocallyFiniteLineConnections → RationalLineWeightsAgree) ∧ (BoundedDegreeOfFiniteRank → RationalLineWeightsAgree → RationalLineTwoLeafPoints) ∧ (RationalLineTwoLeafPoints → InnerErrorsAffine → BoundedCoefficientsRationalLine → P.L2 → NoOneRootPlane)
end ProPGrothendieck.SO.A
