import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Statement

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X]
abbrev PadicQuotientModule : Type := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])
def HasBoundedPIndex (D H : Subgroup G) : Prop := ∃ k, ∀ V ≥ H, IsOpen (V : Set G) → ¬ p ^ k ∣ V.relIndex D
variable {p}
def IsNontrivialPrincipalUnit (l : ℤ_[p]) : Prop := l ≠ 1 ∧ ‖l - 1‖ < 1
def IsTransferFromKernel (α β : G →* Multiplicative (ZMod p)) : Prop := ∃ φ ∈ ContinuousCharactersModN p α.ker, φ.transfer = β
def HasTransferCompatibleEigenFamily (U Z : Subgroup G) (γ : G) (l : ℤ_[p]) : Prop := ∃ φ : ∀ V : Subgroup G, V →* Multiplicative (PadicQuotientModule p), (∃ V ∈ Set.Icc Z U, IsOpen (V : Set G) ∧ φ V ≠ 1) ∧ ∀ V ∈ Set.Icc Z U, IsOpen (V : Set G) → IsOpen ((φ V).ker : Set V) ∧
  (γ ∈ Subgroup.normalizer (V : Set G) → ∀ v v' : V, v'.1 = γ * v * γ⁻¹ → (φ V v').toAdd = l • (φ V v).toAdd) ∧
  ∀ V' ≤ U, ∀ (h : V ≤ V') [(V.subgroupOf V').FiniteIndex], ((φ V).comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer = φ V'
variable (χ : G →* ℤ_[p]ˣ) (Z : Subgroup G)
def TwistedTorsionCocycles : Set (Z → PadicQuotientModule p) := {c | IsLocallyConstant c ∧ ∀ u v, c (u * v) = c u + (χ u : ℤ_[p]) • c v}
def CocyclesDivisible : Prop := ∀ c ∈ TwistedTorsionCocycles χ Z, ∃ c' ∈ TwistedTorsionCocycles χ Z, p • c' = c
def HasEigenFormOnClasses (γ : G) (l : ℤ_[p]) : Prop := ∃ ρ : (Z → PadicQuotientModule p) → PadicQuotientModule p, (∃ c ∈ TwistedTorsionCocycles χ Z, ρ c ≠ 0) ∧ (∀ w, ρ (fun u => (χ u : ℤ_[p]) • w - w) = 0) ∧
  ∀ c ∈ TwistedTorsionCocycles χ Z, ∀ c' ∈ TwistedTorsionCocycles χ Z, ρ (c + c') = ρ c + ρ c' ∧ ((∀ u u' : Z, u.1 = γ * u' * γ⁻¹ → c' u = (χ γ : ℤ_[p]) • c u') → ρ c' = l • ρ c)
def ContinuousTwistedCocycles₂ : Submodule ℚ_[p] (Z → ℚ_[p]) := Submodule.span _ {c | Continuous c ∧ ∀ u v, c (u * v) = c u + (χ u : ℤ_[p]) * c v}
variable (S : Set X) (U : OpenNormalSubgroup G)
def IsOpenPartOfStabilizer (y : X) (H : Subgroup G) : Prop := y ∈ S ∧ ∃ V : OpenSubgroup G, V.toSubgroup ≤ U.toSubgroup ∧ H = V.toSubgroup ⊓ stabilizer G y
def IsCharacterNearOne (η : G →* ℤ_[p]ˣ) : Prop := Continuous η ∧ ∀ u ∈ U, ‖(η u : ℤ_[p]) - 1‖ < 1
def b1 : Prop := ∀ g ∈ U, ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → g • y = y → g • y' = y' → χ g ≠ 1 → HasTransferCompatibleEigenFamily U.toSubgroup ⊥ g (χ g : ℤ_[p])
def b0 : Prop := ∀ g ∈ U, ∀ l : ℤ_[p], IsNontrivialPrincipalUnit l → HasTransferCompatibleEigenFamily U.toSubgroup ⊥ g l → l = χ g
def ro : Prop := ∀ y H (η : G →* ℤ_[p]ˣ), IsOpenPartOfStabilizer S U y H → IsCharacterNearOne U η → ∀ γ ∈ H, η γ ≠ 1 → HasEigenFormOnClasses χ (H ⊓ η.ker) γ 1
def sx : Prop := ∀ Z ≤ U.toSubgroup, IsClosed (Z : Set G) → ∀ γ ∈ Subgroup.normalizer (Z : Set G), ∀ l, IsNontrivialPrincipalUnit l → HasEigenFormOnClasses χ Z γ l → HasTransferCompatibleEigenFamily U.toSubgroup Z γ l
def vs : Prop := ∀ y H (η : G →* ℤ_[p]ˣ), IsOpenPartOfStabilizer S U y H → IsCharacterNearOne U η → (∀ y' ∈ S, y' ≠ y → H ⊓ stabilizer G y' ≤ η.ker) → ∀ γ ∈ H, η γ ≠ 1 → ∀ l : ℤ_[p], IsNontrivialPrincipalUnit l → ¬ HasTransferCompatibleEigenFamily U.toSubgroup (H ⊓ η.ker) γ l
def lf : Prop := ∀ y H, IsOpenPartOfStabilizer S U y H → CocyclesDivisible χ H
def lp : Prop := ∀ y H, IsOpenPartOfStabilizer S U y H → ∃ B : (H →* Multiplicative (ZMod p)) → (H →* Multiplicative (ZMod p)) → ZMod p, ∀ α ∈ ContinuousCharactersModN p H, (α ≠ 1 → ∃ β ∈ ContinuousCharactersModN p H, B α β ≠ 0) ∧ ∀ β ∈ ContinuousCharactersModN p H, (B α β = 0 ↔ IsTransferFromKernel α β) ∧
  ∀ α' ∈ ContinuousCharactersModN p H, B (α * α') β = B α β + B α' β ∧ B β (α * α') = B β α + B β α' ∧ ∀ β' ∈ ContinuousCharactersModN p H, ∀ d ∈ Subgroup.normalizer (H : Set G), d • y = y →
    (∀ u u' : H, u.1 = d * u' * d⁻¹ → α' u = α u' ∧ β' u = β u') → PadicInt.toZMod (χ d : ℤ_[p]) * B α' β' = B α β
def divisibleKernelCondition : Prop := ∀ H ≤ U.toSubgroup, IsClosed (H : Set G) → ∀ α ∈ ContinuousCharactersModN p H, CocyclesDivisible χ H → CocyclesDivisible χ (α.ker.map H.subtype) → (∀ x ∈ S, ¬ HasBoundedPIndex p (stabilizer G x) H) → ∀ β ∈ ContinuousCharactersModN p H, IsTransferFromKernel α β
def ux : Prop := ∀ H ≤ U.toSubgroup, IsClosed (H : Set G) → ∀ α ∈ ContinuousCharactersModN p H, CocyclesDivisible χ (α.ker.map H.subtype) → ¬ HasBoundedPIndex p ⊤ H → (∃ β₀ ∈ ContinuousCharactersModN p H, ∀ β ∈ ContinuousCharactersModN p H, ∃ i : ℕ, IsTransferFromKernel α (β * β₀ ^ i)) → ∀ x : Bool → X,
  (∀ i, x i ∈ S ∧ HasBoundedPIndex p (stabilizer G (x i)) H ∧ ∃ u : H, u • x i = x i ∧ α u ≠ 1) → x true ∈ orbit H (x false)
def tu : Prop := ∀ (V : OpenNormalSubgroup G) (g : G) (A : Module.End ℚ_[p] (ContinuousTwistedCocycles₂ χ V.toSubgroup)), g * g ∉ V → (∀ v ∈ V, ∀ x ∈ S, (g * v) • x ≠ x) → (∀ c (v v' : V.toSubgroup), v.1 = g * v' * g⁻¹ → (A c).1 v = c.1 v') →
  (χ g : ℤ_[p]) * LinearMap.trace _ _ A = (χ g : ℤ_[p]) - 1
def cx (T : Set X) : Prop := S.Nonempty ∧ (∀ η : G →* ℤ_[p]ˣ, IsCharacterNearOne U η → (∀ y ∈ S, U.toSubgroup ⊓ stabilizer G y ≤ η.ker) → U.toSubgroup ≤ η.ker) ∧ ∀ y ∈ S, IsClosed (stabilizer G y : Set G) ∧ (∀ g : G, g • y ∈ S) ∧ ¬ HasBoundedPIndex p ⊤ (stabilizer G y) ∧
  ¬ HasBoundedPIndex p (stabilizer G y) χ.ker ∧ (∀ H, IsOpenPartOfStabilizer S U y H → ((ContinuousCharactersModN p H).encard = p ^ 2 ↔ y ∉ T)) ∧ (∀ y' ∈ S, (∀ V : OpenSubgroup G, y' ∈ orbit V.toSubgroup y) → y' = y) ∧
  ∀ y' ∈ S, y' = y ↔ ∃ g ∈ χ.ker, g • y = y ∧ g • y' = y' ∧ ∃ V : OpenNormalSubgroup G, ∀ n, g ^ n ∈ V → p ∣ n
def DivisibleClassesConditions (T : Set X) : Prop := Continuous χ ∧ ∀ U, IsCharacterNearOne U χ → b1 χ S U ∧ b0 χ U ∧ ro χ S U ∧ sx χ U ∧ vs (p := p) S U ∧ lf χ S U ∧ lp χ S U ∧ divisibleKernelCondition χ S U ∧ ux χ S U ∧ tu χ S ∧ cx χ S U T
end
def GroupTheoreticComparison : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X Y : Type) [MulAction G X] [MulAction G Y] (χ ψ : G →* ℤ_[p]ˣ) (S T : Set X) (S' T' : Set Y), DivisibleClassesConditions χ S T → DivisibleClassesConditions ψ S' T' →
  χ = ψ ∧ ∃ s : S' ≃ S, ∀ y, ((s y).1 ∈ T ↔ y.1 ∈ T') ∧ ∀ x, x = s y ↔ stabilizer G x.1 = stabilizer G y.1
def TransportAlongIsomorphism : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (G' X : Type) [Group G'] [TopologicalSpace G'] [MulAction G X] [MulAction G' X] (σ : G' ≃ₜ* G) (χ : G →* ℤ_[p]ˣ) (S T : Set X), (∀ g (x : X), g • x = σ g • x) → DivisibleClassesConditions χ S T → DivisibleClassesConditions (χ.comp σ.toMulEquiv.toMonoidHom) S T
def ForallPlaceConditions (T : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X], (G →* ℤ_[p]ˣ) → Set X → OpenNormalSubgroup G → Set X → Prop) : Prop := AA fun p m _ K M _ _ _ _ _ _ _ =>
  (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → ∀ U, IsCharacterNearOne U (cy p K M) → T p (M ≃ₐ[K] M) (Ideal (𝓞 M)) (cy p K M) {x | IsPlaceOver₃ m x} U {x | (p : 𝓞 M) ∈ x}
def B1 : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => b1 χ S U
def B0 : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ _ U _ => b0 χ U
def FirstPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => ro χ S U
def SecondPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ _ U _ => sx χ U
def ThirdPlaceConditionHolds : Prop := ForallPlaceConditions fun p _ _ _ _ _ _ _ S U _ => vs (p := p) S U
def LF : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => lf χ S U
def FourthPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => lp χ S U
def DivisibleKernelConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => divisibleKernelCondition χ S U
def FifthPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U _ => ux χ S U
def SixthPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S _ _ => tu χ S
def SeventhPlaceConditionHolds : Prop := ForallPlaceConditions fun _ _ _ _ _ _ _ χ S U T => cx χ S U T
section
variable (m : ℕ) {K N A : Type} [Field K] [NumberField K] [Field N] [Algebra K N] [CommGroup A] (d : Ideal (𝓞 K) → A) (w : Ideal (𝓞 N))
def IsNearAtPlace (r : ℕ) (a b : 𝓞 N) : Prop := ∃ s ∉ w, a * m ^ r ∣ s * (b - a)
variable (K) in
def NonzeroDecompositionFixedIntegers : Set (𝓞 N) := {a | a ≠ 0 ∧ ∀ g : N ≃ₐ[K] N, g • w = w → g • a = a}
variable (K) in
def IsPlaceOrbitTransversal (T : Finset (Ideal (𝓞 N))) : Prop := (∀ w ∈ T, IsPlaceOver₃ m w) ∧ ∀ w, IsPlaceOver₃ m w → ∃! t, t ∈ T ∧ w ∈ orbit (N ≃ₐ[K] N) t
def Lo (a : 𝓞 N) (z : A) : Prop := ∃ r, ∀ ν I, IsPrimeToPart m ν I → IsNearAtPlace m w r a (algebraMap _ _ ν) → (∀ w', IsPlaceOver₃ m w' → w' ∉ orbit (N ≃ₐ[K] N) w → IsNearAtPlace m w' r 1 (algebraMap _ _ ν)) → om d I = z
end
def PlaceApproximation : Prop := ForallNumberFieldExtensions fun _ m _ K N _ _ _ _ => (∃ T : Finset (Ideal (𝓞 N)), IsPlaceOrbitTransversal m K T) ∧ (∀ ν : 𝓞 K, ν ≠ 0 → ∃! I, IsPrimeToPart m ν I) ∧ ∀ T (a : Ideal (𝓞 N) → 𝓞 N) r, IsPlaceOrbitTransversal m K T → (∀ w ∈ T, a w ∈ NonzeroDecompositionFixedIntegers K w) → ∃ ν : 𝓞 K, ∀ w ∈ T, IsNearAtPlace m w r (a w) (algebraMap _ _ ν)
def LR : Prop := ForallNumberFieldExtensions fun _ m _ K N _ _ _ _ => ∀ (A : Type) [CommGroup A] (d : Ideal (𝓞 K) → A), ComponentsTrivialAt m d ∅ → ∃ R : Ideal (𝓞 N) → 𝓞 N → A, (∀ T ν I, IsPlaceOrbitTransversal m K T → IsPrimeToPart m ν I → om d I = ∏ w ∈ T, R w (algebraMap _ _ ν)) ∧ ∀ w, IsPlaceOver₃ m w →
  (ComponentsTrivialAt m d {w.comap (algebraMap _ _)} ↔ ∀ a ∈ NonzeroDecompositionFixedIntegers K w, R w a = 1) ∧ ∃ r, ∀ a ∈ NonzeroDecompositionFixedIntegers K w, (∀ z, Lo m d w a z ↔ z = R w a) ∧ (∀ g : N ≃ₐ[K] N, R (g • w) (g • a) = R w a) ∧ ∀ b ∈ NonzeroDecompositionFixedIntegers K w, R w (a * b) = R w a * R w b ∧ (IsNearAtPlace m w r a b → R w b = R w a)
def ExtensionAndNorm : Prop := ForallNumberFieldExtensions fun _ m _ K N _ _ _ _ => ∀ (A : Type) [CommGroup A] (E : IntermediateField K N) [NumberField E] (w : Ideal (𝓞 N)) (t : Finset (N ≃ₐ[K] N)), IsPlaceOver₃ m w →
  (∀ d : Ideal (𝓞 E) → A, ComponentsTrivialAt m d ∅ → ComponentsTrivialAt m (fun q : Ideal (𝓞 K) => om d (q.map (algebraMap _ _))) ∅ ∧ ((∀ g : N ≃ₐ[K] N, ∃! s, s ∈ t ∧ g • w ∈ orbit (N ≃ₐ[E] N) (s • w)) → ∀ a ∈ NonzeroDecompositionFixedIntegers K w, ∀ z : _ → A, (∀ s ∈ t, Lo m d (s • w) (s • a) (z s)) →
    Lo m (fun q : Ideal (𝓞 K) => om d (q.map (algebraMap _ _))) w a (∏ s ∈ t, z s))) ∧
  ∀ d : Ideal (𝓞 K) → A, ComponentsTrivialAt m d ∅ → ComponentsTrivialAt m (fun q : Ideal (𝓞 E) => om d (Ideal.relNorm _ q)) ∅ ∧ ((∀ s ∈ t, s • w = w) → (∀ g : N ≃ₐ[K] N, g • w = w → ∃! s, s ∈ t ∧ s⁻¹ * g ∈ E.fixingSubgroup) → ∀ a ∈ NonzeroDecompositionFixedIntegers E w, ∀ z,
    Lo m d w (∏ s ∈ t, s • a) z → Lo m (fun q : Ideal (𝓞 E) => om d (Ideal.relNorm _ q)) w a z)
def CharacterWithGivenComponents : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j T (f : Ideal (𝓞 N) → 𝓞 N → Multiplicative (ZMod (p ^ j))), IsPlaceOrbitTransversal m K T → (∀ w ∈ T, ∀ a ∈ NonzeroDecompositionFixedIntegers K w, ∀ b ∈ NonzeroDecompositionFixedIntegers K w, f w (a * b) = f w a * f w b) →
  (∀ (ν : 𝓞 K) I, IsPrimeToPart m ν (I ^ p ^ j) → ∏ w ∈ T, f w (algebraMap _ _ ν) = 1) → ∃ d : Ideal (𝓞 K) → _, ComponentsTrivialAt m d ∅ ∧ ∀ w ∈ T, ∀ a ∈ NonzeroDecompositionFixedIntegers K w, Lo m d w a (f w a)
def NormsInDegreeP : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ α ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), ∀ d (ν : 𝓞 K) I, Fd m α d → IsPrimeToPart m ν (I ^ p) → (∀ w : Ideal (𝓞 N), IsPlaceOver₃ m w → Lo m d w (algebraMap _ _ ν) 1) → ∃ c : IntermediateField.fixedField α.ker, Algebra.norm K c = ν
section
variable {p : ℕ} [Fact p.Prime] (m : ℕ) {K M : Type} [Field K] [Field M] [Algebra K M] (U Z : Subgroup (M ≃ₐ[K] M)) (γ : M ≃ₐ[K] M) (l : ℤ_[p])
abbrev up {F : IntermediateField K M} (I : Ideal (𝓞 F)) : Ideal (𝓞 M) := I.map (algebraMap _ _)
def IsIdealMapOnLayers (d : Ideal (𝓞 M) → Multiplicative (PadicQuotientModule p)) : Prop := (∃ (F : IntermediateField K M) (_ : NumberField F) (I : Ideal (𝓞 F)), F.fixingSubgroup ∈ Set.Icc Z U ∧ IsNonzeroCoprimeIdeal m I ∧ d (up I) ≠ 1) ∧
  ∀ (F : IntermediateField K M) [NumberField F], F.fixingSubgroup ∈ Set.Icc Z U → ComponentsTrivialAt m (d ∘ up (F := F)) ∅ ∧ ∃ j, ∀ I : Ideal (𝓞 F), IsNonzeroCoprimeIdeal m I → om (d ∘ up) I = d (up I) ∧ d (up I) ^ p ^ j = 1 ∧ (d (γ • up I)).toAdd = l • (d (up I)).toAdd
end
def CharacterIdealDictionary : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ U, IsCharacterNearOne U (cy p K M) → ∀ Z ≤ U.toSubgroup, IsClosed (Z : Set (M ≃ₐ[K] M)) → ∀ γ ∈ Subgroup.normalizer (Z : Set (M ≃ₐ[K] M)), ∀ l : ℤ_[p], HasTransferCompatibleEigenFamily U.toSubgroup Z γ l ↔ ∃ d, IsIdealMapOnLayers m U.toSubgroup Z γ l d
def KummerRootsAndCocycles : Prop := AA fun p m _ K M N _ _ _ _ _ _ => Continuous (cy p K M) ∧ (cy p K M).ker = CyclotomicKernel p K M ∧ (∀ (F : IntermediateField K M) [NumberField F] (ν : 𝓞 F) I n, IsPrimeToPart m ν (I ^ p ^ n) → ∃ b : 𝓞 M, b ^ p ^ n = algebraMap _ _ ν) ∧
  (∀ (w : Ideal (𝓞 N)) (b : 𝓞 N) n, w.IsMaximal → IsPlaceWithInfiniteOrbit m K (w.comap (algebraMap (𝓞 M) _)) → b ^ p ^ n ∈ NonzeroDecompositionFixedIntegers M w → b ∈ NonzeroDecompositionFixedIntegers M w) ∧ ∃ ι : Multiplicative (PadicQuotientModule p) →* 𝓞 M, Function.Injective ι ∧ (∀ z n, z ^ p ^ n = 1 → z ∈ Set.range ι) ∧
  (∀ (g : M ≃ₐ[K] M) t, g • ι (ofAdd t) = ι (ofAdd ((cy p K M g : ℤ_[p]) • t))) ∧ ∀ Z : Subgroup (M ≃ₐ[K] M), IsClosed (Z : Set (M ≃ₐ[K] M)) → ∀ c ∈ TwistedTorsionCocycles (cy p K M) Z, ∀ n, p ^ n • c = 0 →
    ∃ (F : IntermediateField K M) (_ : NumberField F) (ν : 𝓞 F) (I : _) (b : 𝓞 M), Z ≤ F.fixingSubgroup ∧ IsPrimeToPart m ν (I ^ p ^ n) ∧ b ^ p ^ n = algebraMap _ _ ν ∧ ∀ u : Z, u.1 • b = ι (ofAdd (c u)) * b
def ClassesBecomeDivisible : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ H : Subgroup (M ≃ₐ[K] M), IsClosed (H : Set (M ≃ₐ[K] M)) → CocyclesDivisible (cy p K M) H → ∀ (F : IntermediateField K M) [NumberField F] n, H ≤ F.fixingSubgroup →
  ∃ (E : IntermediateField K M) (_ : NumberField E), F ≤ E ∧ H ≤ E.fixingSubgroup ∧ ∀ I : Ideal (𝓞 F), IsNonzeroCoprimeIdeal m I → ∃ (ν : 𝓞 E) (I' J : Ideal (𝓞 E)), up I' = up I ∧ IsPrimeToPart m ν (I' * J ^ p ^ n)
def DivisibleClassesImplications : Prop := DecompositionGroupsMeetPrimeToP → CompletionsNoCyclicDegreeP → ClosedFieldProperties → LocalPowersAndCharacters → ReciprocityAllExponents → CharacterExistenceAllPowers → LocalCompatibilityAllPowers → TransferIsIdealExtension → ChoiceOfBaseField → (PlaceApproximation → LR) ∧ (PlaceApproximation → LR → ExtensionAndNorm ∧ CharacterWithGivenComponents) ∧ CharacterIdealDictionary ∧ KummerRootsAndCocycles ∧ (KummerRootsAndCocycles → ClassesBecomeDivisible ∧ LF ∧ SixthPlaceConditionHolds ∧ SeventhPlaceConditionHolds) ∧ (PlaceApproximation → LR → ExtensionAndNorm → CharacterWithGivenComponents → NormsInDegreeP) ∧ (PlaceApproximation → LR → ExtensionAndNorm → CharacterWithGivenComponents → CharacterIdealDictionary → KummerRootsAndCocycles → ClassesBecomeDivisible →
  B1 ∧ B0 ∧ FirstPlaceConditionHolds ∧ SecondPlaceConditionHolds ∧ FourthPlaceConditionHolds ∧ FifthPlaceConditionHolds ∧ (LF → ThirdPlaceConditionHolds) ∧ (NormsInDegreeP → DivisibleKernelConditionHolds)) ∧ (GroupTheoreticComparison → TransportAlongIsomorphism → KummerRootsAndCocycles → B1 → B0 → FirstPlaceConditionHolds → SecondPlaceConditionHolds → ThirdPlaceConditionHolds → LF → FourthPlaceConditionHolds → DivisibleKernelConditionHolds → FifthPlaceConditionHolds → SixthPlaceConditionHolds → SeventhPlaceConditionHolds → IsoPreservesDecompositionGroups)
end ProPGrothendieck.RestrictedRamification.B
