import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerStatements

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable (p : ℕ) [Fact p.Prime]
def FiniteOrderCharacters₂ (V : Type) [Group V] [TopologicalSpace V] : Set (V →* ℂ_[p]) := {ψ | IsLocallyConstant ψ}
variable {V : Type} [Group V] [TopologicalSpace V]
def IsCutOutByPadicHoms (B : Set V) : Prop := ∀ y ∉ B, ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ l y ≠ 1 ∧ ∀ b ∈ B, l b = 1
variable {p}
def HoldsOffFinitelyManyWalls (B : Set V) (ζ : V →* ℂ_[p]) (R : (V →* ℂ_[p]) → Prop) : Prop := ∃ S : Finset V, (∀ y ∈ S, y ∉ B) ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p V, (∀ b ∈ B, ψ b = ζ b) → (∀ y ∈ S, ψ y ≠ 1) → R ψ
variable (i : (V →* ℂ_[p]) → ℤ)
def IsGenericallyConstantOnFlats : Prop := ∀ B, IsCutOutByPadicHoms p B → ∀ ζ ∈ FiniteOrderCharacters₂ p V, ∃ c, HoldsOffFinitelyManyWalls B ζ (i · = c)
def HasCharacterSumOrder (j : ℕ) : Prop := ∃ c : ℝ, ∀ (n : ℕ) y (S : Finset (V →* ℂ_[p])), (∀ ψ, ψ ∈ S ↔ ψ ∈ FiniteOrderCharacters₂ p V ∧ ψ ^ p ^ n = 1) → ‖∑ ψ ∈ S, i ψ * ψ y‖ * S.card ≤ c * p ^ (j * n)
end
section
variable {p : ℕ} [Fact p.Prime] {I : Type} (c : Submodule ℤ_[p] (I → ℤ_[p]) × (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) →₀ ℤ)
def va (ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]) : ℤ := c.sum fun w n => if ∀ b ∈ w.1, ψ (.ofAdd b) = w.2 (.ofAdd b) then n else 0
def ph (B : Submodule ℤ_[p] (I → ℤ_[p])) (t : I → ℤ_[p]) : ℂ_[p] := c.sum fun w n => if w.1 ≤ B ∧ t ∈ w.1 then n * w.1.toAddSubgroup.relIndex B.toAddSubgroup * w.2 (.ofAdd (-t)) else 0
end
def ForAllPrimesAndIndexTypes₂ (T : ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I], T p I
def FiniteOrderZerosOnWalls : Prop := ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ (J : Type) [Fintype J] (f : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p]) d, ∑ j, c j * zC p (coeff d (f j)) ≠ 0 → HoldsOffFinitelyManyWalls {1} 1 fun ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p] =>
  ∀ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev → (∀ i, 1 + ev (X i) = ψ (.ofAdd (Pi.single i 1))) → ∑ j, c j * ev (f j) ≠ 0
def FlatDecomposition : Prop := ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ i : (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) → ℤ, IsGenericallyConstantOnFlats i → ∃ c, (∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ IsCutOutByPadicHoms p (Multiplicative.ofAdd '' (w.1 : Set (I → ℤ_[p])))) ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p _, i ψ = va c ψ
def TransformUniqueRankLeOrder : Prop := ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ c (B : Submodule ℤ_[p] (I → ℤ_[p])) t, (∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _) → IsCutOutByPadicHoms p (Multiplicative.ofAdd '' (B : Set (I → ℤ_[p]))) →
  (∀ ψ ∈ FiniteOrderCharacters₂ p _, va c ψ = 0) ∨ (∃ j, HasCharacterSumOrder (va c) j ∧ j < Module.finrank ℤ_[p] B) → ph c B t = 0
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (P : Subgroup (MulAut Q))
def HomologyLineHasFiniteOrbit (U : Subgroup Q) (t : Q) : Prop := ∃ P' ≤ P, P'.relIndex P ≠ 0 ∧ ∀ k ∈ P', (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l m : Q → ℤ_[p], IsZeroExtendedHom U l → IsZeroExtendedHom U m → l t * m (k t) = l (k t) * m t
def HoldsForPowersOnAllLayers (x : Q) : Prop := x ≠ 1 ∧ ∀ O n, IsOpenCharacteristicSubgroup O → x ^ n ∈ O → HomologyLineHasFiniteOrbit p P O (x ^ (n : ℕ))
end
def ForAllSurfaceAutomorphismSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop) : Prop :=
  IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ P : Subgroup (MulAut Q), MulAut.conj.range ≤ P → (∀ k ∈ P, Continuous k) → T p Q P
def DescentAlongLayers : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ S : Set (Subgroup Q × Q × ℕ), S.Nonempty → (∀ U t a, (U, t, a) ∈ S → IsOpen (U : Set Q) ∧ t ∈ U ∧ (∃ l : Q → ℤ_[p], IsZeroExtendedHom U l ∧ l t ≠ 0) ∧ HomologyLineHasFiniteOrbit p P U t ∧
  ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f ≠ 0 → f t = 0 → ∃ (U' : _) (t' : _) (a' : _) (c : ℤ_[p]), (U', t', a') ∈ S ∧ (∀ y, y ∈ U' ↔ y ∈ U ∧ f y = 0) ∧ c ≠ 0 ∧ a' + c.valuation ≤ a ∧ ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l t' = c * l t) → ∃ x, HoldsForPowersOnAllLayers p P x
def CyclicCoveringFixedClasses : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (U O : Subgroup Q) h (x : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (f : Q → ℤ_[p]) (n c : ℕ) t, IsUniversalSurfaceCharacter x χ → IsZeroExtendedHom U f → (∃ y, IsUnit (f y)) → (∀ y, y ∈ O ↔ y ∈ U ∧ (p : ℤ_[p]) ^ (n + c) ∣ f y) → t ∈ O →
  (∀ q ∈ U, (p : ℤ_[p]) ^ c ∣ f q → ∀ l : Q → ℤ_[p], IsZeroExtendedHom O l → l (q * t * q⁻¹) = l t) → ∃ s : ℤ_[p], ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l t - s * SurfaceGroupOuterActions.mu (fun i => f (x i)) fun i => l (x i)
def NonconstantFiniteOrderAdditive : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ (U₀ : Subgroup Q) (j : ℕ) (i : ∀ U : Subgroup Q, (U →* ℂ_[p]) → ℤ), IsOpenCharacteristicSubgroup U₀ → (∀ U ≤ U₀, IsOpen (U : Set Q) → IsGenericallyConstantOnFlats (i U) ∧ HasCharacterSumOrder (i U) j ∧
  (∀ U' (m : U' ≤ U), ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ≠ 1 → ζ ^ p = 1 → U'.subgroupOf U = ζ.ker → ∀ ψ ∈ FiniteOrderCharacters₂ p U, i U' (ψ.comp (Subgroup.inclusion m)) = ∑ a ∈ Finset.range p, i U (ψ * ζ ^ a)) ∧
  ∀ k ∈ P, (∀ y, k y ∈ U ↔ y ∈ U) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = k y → ψ' z = ψ y) → i U ψ' = i U ψ) → (∃ ψ ∈ FiniteOrderCharacters₂ p U₀, i U₀ ψ ≠ i U₀ 1) → ∃ x, HoldsForPowersOnAllLayers p P x
def FiniteOrbitOfAllLayers : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ x, HoldsForPowersOnAllLayers p P x → ∃ N : OpenSubgroup Q, ∀ k ∈ P, (∀ q, (k q)⁻¹ * q ∈ N) → ∃ q, k x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def RankEqHilbertFunctionDifference : Prop := ∀ (A I J R M : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Finite I] [Finite J] [CommRing R] (e : MvPowerSeries (I ⊕ J) A ≃+* R) [AddCommGroup M] [Module R M] [Module.Finite R M] (d : ℕ) (𝔭 : Ideal R),
  𝔭 = Ideal.span (Set.range fun i => e (X (.inl i))) → (∀ n, d ∣ Module.finrank (R ⧸ 𝔭) (↥(𝔭 ^ n • ⊤ : Submodule R M) ⧸ (𝔭 • ⊤ : Submodule R ↥(𝔭 ^ n • ⊤ : Submodule R M)))) → d ∣ Module.finrank R M
def IndexDividesStableCocycleRank : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (O U : Subgroup Q) h (x : _ → O) (χ : _ →* SurfacePowerSeriesRing p h) (W : Submodule (SurfacePowerSeriesRing p h) (O → SurfacePowerSeriesRing p h)), IsUniversalSurfaceCharacter x χ → O ≤ U → U ≤ Subgroup.normalizer (O : Set Q) → TwistedCoboundaries χ ≤ W → W ≤ ContinuousTwistedCocycles χ →
  (∀ q ∈ U, ∀ (σ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h) (k : O → O), Continuous σ → (∀ y, (k y : Q) = q⁻¹ * y * q ∧ σ (χ (k y)) = χ y) → ∀ c ∈ W, σ ∘ c ∘ k ∈ W) → O.relIndex U ∣ Module.finrank (SurfacePowerSeriesRing p h) W - 1
def OfA : Prop := (FlatDecomposition → TransformUniqueRankLeOrder → CyclicCoveringFixedClasses → DescentAlongLayers → NonconstantFiniteOrderAdditive) ∧ (RankEqHilbertFunctionDifference → IndexDividesStableCocycleRank)
end ProPGrothendieck.VirtuallySolubleAction
