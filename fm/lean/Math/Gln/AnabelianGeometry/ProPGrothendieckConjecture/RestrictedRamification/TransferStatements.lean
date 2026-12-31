import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
abbrev PadicMeasures (Y : Type) [TopologicalSpace Y] := C(Y, ℚ_[p]) →L[ℚ_[p]] ℚ_[p]
def tr (u : G) : C(Y, Y) := ⟨(u • ·), continuous_const_smul u⟩
variable {p} (δ : G → PadicMeasures p Y)
def IsMeasureCocycle : Prop := (∀ f, Continuous (δ · f)) ∧ ∀ u v f, δ (u * v) f = δ u f + δ v (f.comp (tr u))
def IsCoboundaryModMeasures (D : Subgroup G) (A : Set Y) : Prop := ∃ μ : PadicMeasures p Y, ∀ d ∈ D, ∀ f : C(Y, ℚ_[p]), (∀ y ∈ A, f y = 0) → δ d f = μ (f.comp (tr d)) - μ f
variable (p) (W : Subgroup G) (S : Set X)
def SplitMapsKilledByPower : Prop := ∀ (U : OpenSubgroup G) (α : G → ℚ_[p]), ContinuousOn α U → (∀ u ∈ U, ∀ v ∈ U, α (u * v) = α u + α v) → ∀ γ ∈ U, α γ ≠ 0 → ∃ n, ∀ (f : ℕ → G → ℚ_[p]) A, A = {u | u ∈ U ∧ α u = 0} →
  (∀ i, ContinuousOn (f i) A ∧ ∀ u ∈ A, f (i + 1) u = f i (γ * u * γ⁻¹) - f i u ∧ (∀ v ∈ A, f i (u * v) = f i u + f i v) ∧ ∀ z ∈ S, u • z = z → f i u = 0) → (∃ k, ∀ u ∈ A, f k u = 0) → ∀ u ∈ A, f n u = 0
def Tr : Prop := ∀ U : OpenSubgroup G, ∀ φ ∈ ContinuousCharactersModN p U, ∀ l ∈ ContinuousCharactersModN p U, ∀ a b : U, a.1 ∈ W → b.1 ∈ W → φ a ≠ 1 → ((b = 1 ∨ φ b ≠ 1) → a ^ p = b ^ p → l a = l b) ∧ (Commute a b → φ b = 1 → l b = 1)
def CharactersKilling₂ (A : Set G) : Set (G →* Multiplicative (ZMod p)) := {θ | θ ∈ ContinuousCharactersModN p G ∧ A ⊆ θ.ker}
variable {p} (P : ∀ (V : Subgroup G) (j : ℕ), Set (V →* Multiplicative (ZMod (p ^ j))))
def IsTransferClosedSystem : Prop := ∀ V ≥ W, IsOpen (V : Set G) → ∀ j, (P V j).Finite ∧ (P V j).Nonempty ∧ P V j ⊆ ContinuousCharactersModN _ V ∧ (∀ ψ ∈ P V (j + 1), (ZMod.castHom (pow_dvd_pow p j.le_succ) _).toAddMonoidHom.toMultiplicative.comp ψ ∈ P V j) ∧
  ∀ V' (h : V ≤ V') [(V.subgroupOf V').FiniteIndex], ∀ ψ ∈ P V j, (ψ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer ∈ P V' j
def OpenPartNormalizers (c : Multiplicative ℤ_[p] →ₜ* G) : Set G := {h | ∃ k, h ∈ Subgroup.normalizer (c '' {t | (p : ℤ_[p]) ^ k ∣ t.toAdd})}
end
def ForallProfiniteGroupsPrime (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G], p ≠ 2 → T p G
def MeasureCocycleFlow : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (S : Set X) (H : Subgroup G) (δ : G → PadicMeasures p (G ⧸ H)), IsClosed (H : Set G) → SplitMapsKilledByPower (G := G) p S → IsMeasureCocycle δ → (∀ h ∈ H, ∀ f, δ h f = δ h 1 * f (1 : G)) →
  (∀ z ∈ S, (∃ u : G, stabilizer G (u • z) ≤ H) ∨ IsCoboundaryModMeasures δ (stabilizer G z) ∅) → (∃ h ∈ H, δ h 1 ≠ 0) → CharactersKilling₂ p (H : Set G) = {1}
def CharactersGiveCocycle : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (Z : Subgroup G) P, IsClosed (Z : Set G) → IsTransferClosedSystem (p := p) Z P → ∃ δ : G → PadicMeasures p (G ⧸ Z), IsMeasureCocycle δ ∧ (∃ ψ ∈ P ⊤ 1, ∀ u, δ u.1 1 = 0 → ψ u = 1) ∧ ∀ (D : Subgroup G) (A : Set G), IsClosed (D : Set G) → (A = ∅ ∨ A = D) →
  (∀ V ≥ Z, IsOpen (V : Set G) → ∀ j, ∀ ψ ∈ P V j, ∀ u ∉ A * V, ∀ v : V, u * v * u⁻¹ ∈ D → ψ v = 1) → IsCoboundaryModMeasures δ D ((↑) '' A)
def SU : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (Z A B H : Subgroup G) (C : Set G) (δ : G → PadicMeasures p (G ⧸ Z)), IsMeasureCocycle δ → Z ≤ A ⊓ B → IsCoboundaryModMeasures δ A ((↑) '' (A : Set G)) → IsCoboundaryModMeasures δ B ((↑) '' (B : Set G)) → H = (A ⊔ B ⊔ Subgroup.closure C).topologicalClosure →
  (Z = ⊥ ∧ A = B ∧ C = ∅ ∨ ∃ c : Multiplicative ℤ_[p] →ₜ* G, Function.Injective c ∧ Z = c.toMonoidHom.range ∧ C = OpenPartNormalizers c) →
  ∃ ε : G → PadicMeasures p (G ⧸ H), IsMeasureCocycle ε ∧ (∀ u, ε u 1 = δ u 1) ∧ (∀ h ∈ H, ∀ f, ε h f = ε h 1 * f (1 : G)) ∧ ∀ D, IsCoboundaryModMeasures δ D ∅ → IsCoboundaryModMeasures ε D ∅
def NormalisersSmall : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ χ : G →* ℤ_[p]ˣ, Continuous χ → Tr p χ.ker → ∀ c : Multiplicative ℤ_[p] →ₜ* G, c ≠ 1 → (∀ t, χ (c t) = 1) → Function.Injective c ∧ ∀ A : Set G, (CharactersKilling₂ p A).encard ≤ p ^ 3 * (CharactersKilling₂ p (A ∪ OpenPartNormalizers c)).encard
def PP : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ g : G, (∀ V : OpenNormalSubgroup G, ∃ n, ¬ p ∣ n ∧ g ^ n ∈ V) ∨ ∃ c : Multiplicative ℤ_[p] →ₜ* G, c ≠ 1 ∧ ∀ t, c t ∈ (Subgroup.zpowers g).topologicalClosure
def ForallNumberFieldExtensions (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N], Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 → (∃ ζ : K, IsPrimitiveRoot ζ p) → T p m K N
section
variable (m : ℕ) {K A : Type} [Field K] [NumberField K] [CommGroup A] (d : Ideal (𝓞 K) → A)
def IsPrimeToPart (ν : 𝓞 K) (I : Ideal (𝓞 K)) : Prop := IsNonzeroCoprimeIdeal m I ∧ ∃ J n, Ideal.span {ν} = I * J ∧ (m : 𝓞 K) ^ n ∈ J
def ComponentsTrivialAt (T : Set (Ideal (𝓞 K))) : Prop := ∃ r, ∀ ν I, IsPrimeToPart m ν I → (∀ v ∉ T, IsPlaceOver₃ m v → ν - 1 ∈ v ^ r) → om d I = 1
end
def ReciprocityModPrimePower (p m j : ℕ) (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] : Prop := ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d →
  ComponentsTrivialAt m d {v | ∀ w : Ideal (𝓞 N), w.IsMaximal → w.comap (algebraMap _ _) = v → stabilizer _ w ≤ ψ.ker}
def CharacterExistenceModPow (p m j : ℕ) (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] : Prop := ∀ d, ComponentsTrivialAt m d ∅ → ∃ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), Fd m ψ d
def Lc (p m j : ℕ) (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] : Prop := ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d (w : Ideal (𝓞 N)), Fd m ψ d → IsPlaceOver₃ m w → ComponentsTrivialAt m d {w.comap (algebraMap _ _)} → stabilizer _ w ≤ ψ.ker
def ReciprocityAllExponents : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j, ReciprocityModPrimePower p m j K N
def E1 : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => CharacterExistenceModPow p m 1 K N
def CharacterExistenceAllPowers : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j, CharacterExistenceModPow p m j K N
def L1 : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => Lc p m 1 K N
def LocalCompatibilityAllPowers : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j, Lc p m j K N
def LocalPowersAndCharacters : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ w : Ideal (𝓞 N), IsPlaceOver₃ m w → ∀ v, v = w.comap (algebraMap (𝓞 K) _) → (∀ j, ∃ r, ∀ ν : 𝓞 K, ν - 1 ∈ v ^ r → ∃ y : N, y ^ p ^ j = algebraMap K N ν ∧ ∀ g : N ≃ₐ[K] N, g • w = w → g y = y) ∧
  (ContinuousCharactersModN p (stabilizer (N ≃ₐ[K] N) w)).encard = p ^ 2 * Nat.card (𝓞 K ⧸ (Ideal.span {(p : 𝓞 K)} ⊔ v ^ Module.finrank ℚ K)) ∧ ∀ φ ∈ ContinuousCharactersModN p (stabilizer (N ≃ₐ[K] N) w), ∃ ψ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), ∀ g, φ g = ψ g
def ClosedFieldProperties : Prop := AA fun p m _ K M N _ _ _ _ _ _ => (∃ χ : (M ≃ₐ[K] M) →* ℤ_[p]ˣ, Continuous χ ∧ χ.ker = CyclotomicKernel p K M) ∧ (∀ k (z : N), z ^ p ^ k = 1 → z ∈ Set.range (algebraMap M N)) ∧ (∀ F : IntermediateField K M, IsUnramifiedOutsideWithRoot p m F M N) ∧
  ∀ j, ∀ φ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[M] N), (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[M] N) ≤ φ.ker) → φ = 1
def GaloisSplitMapsKilledByPower : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => SplitMapsKilledByPower (G := M ≃ₐ[K] M) p {x : Ideal (𝓞 M) | IsPlaceOver₃ m x}
def CyclotomicKernelTransfer : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => Tr p (CyclotomicKernel p K M)
def ChoiceOfBaseField : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ (x x' : Ideal (𝓞 M)) (Z : Subgroup (M ≃ₐ[K] M)) (E : IntermediateField K M) (e : ℕ), IsPlaceWithInfiniteOrbit m K x → IsPlaceWithInfiniteOrbit m K x' → x ≠ x' → IsClosed (Z : Set (M ≃ₐ[K] M)) →
  Z ≤ stabilizer _ x ⊓ stabilizer _ x' ⊓ CyclotomicKernel p K M ⊓ E.fixingSubgroup → FiniteDimensional K E → ∃ F ≥ E, FiniteDimensional K F ∧ Z ≤ F.fixingSubgroup ∧ (∃ ζ : F, IsPrimitiveRoot ζ p) ∧ x' ∉ orbit (M ≃ₐ[F] M) x ∧
    p ^ e < (CharactersKilling₂ p {g : M ≃ₐ[F] M | g • x = x ∨ g • x' = x'}).encard
def CharactersAtTwoLocalElements : Prop := AA fun p m _ K M N _ _ _ _ _ _ => ∀ (w w' : Ideal (𝓞 N)) (x x' : Ideal (𝓞 M)) (γ γ' : N ≃ₐ[K] N) (g : M ≃ₐ[K] M) Z, (∃ ζ : K, IsPrimitiveRoot ζ p) → IsPlaceOver₃ m w → IsPlaceOver₃ m w' → x = w.comap (algebraMap _ _) → x' = w'.comap (algebraMap _ _) →
  x' ∉ orbit (M ≃ₐ[K] M) x → γ • w = w → γ' • w' = w' → g ∈ CyclotomicKernel p K M → g ∈ Z → (∀ z, γ (algebraMap M N z) = algebraMap M N (g z) ∧ γ' (algebraMap M N z) = algebraMap M N (g z)) → (∃ φ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), φ γ ≠ 1) →
  ∃ P, IsTransferClosedSystem (p := p) Z P ∧ (∀ ψ ∈ P ⊤ 1, ∃ u, u.1 • x = x ∧ ψ u ≠ 1) ∧ ∀ V ≥ Z, IsOpen (V : Set (M ≃ₐ[K] M)) → ∀ j, ∀ ψ ∈ P V j, ∀ z, IsPlaceOver₃ m z → z ∉ orbit V x → (z ∉ orbit V x' ∨ γ' = 1) → ∀ v : V, v • z = z → ψ v = 1
def TransferImplications : Prop := (LocalPowersAndCharacters → ReciprocityAllExponents → E1) ∧ (ReciprocityAllExponents → E1 → CharacterExistenceAllPowers) ∧ (LocalPowersAndCharacters → ReciprocityAllExponents → E1 → L1) ∧ (L1 → LocalCompatibilityAllPowers) ∧ (ClosedFieldProperties → ReciprocityAllExponents → GaloisSplitMapsKilledByPower) ∧ (ClosedFieldProperties → ReciprocityAllExponents → CharacterExistenceAllPowers → CyclotomicKernelTransfer) ∧ (ClosedFieldProperties → LocalPowersAndCharacters → ChoiceOfBaseField ∧ RestrictedExtensionExists) ∧ (ClosedFieldProperties → LocalPowersAndCharacters → ReciprocityAllExponents → CharacterExistenceAllPowers → LocalCompatibilityAllPowers → CharactersAtTwoLocalElements) ∧
  (MeasureCocycleFlow → CharactersGiveCocycle → SU → NormalisersSmall → PP → ClosedFieldProperties → LocalPowersAndCharacters → GaloisSplitMapsKilledByPower → CyclotomicKernelTransfer → ChoiceOfBaseField → CharactersAtTwoLocalElements → DecompositionGroupsMeetPrimeToP ∧ CompletionsNoCyclicDegreeP)
section
variable (p : ℕ) (K : Type) {N : Type} [Field K] [Field N] [Algebra K N]
def InCyclotomicLayer (r : ℕ) (ε : (𝓞 N)ˣ) : Prop := ∀ g : N ≃ₐ[K] N, (∀ z : N, z ^ p ^ r = 1 → g z = z) → g • (ε : 𝓞 N) = ε
end
def UnitsNearOneFromLowerLayer : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ᶠ r in Filter.atTop, ∀ j, ∃ s, ∀ ε : (𝓞 N)ˣ, InCyclotomicLayer p K (r + 1) ε → (m : 𝓞 N) ^ s ∣ (ε : 𝓞 N) - 1 →
  ∃ ε₀ η : (𝓞 N)ˣ, InCyclotomicLayer p K r ε₀ ∧ InCyclotomicLayer p K (r + 1) η ∧ (m : 𝓞 N) ^ j ∣ (ε₀ : 𝓞 N) - 1 ∧ ε = ε₀ * η ^ p ^ j
def IdealsRepresentElements : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => (∀ j (g : N ≃ₐ[K] N), ∃ I, IsNonzeroCoprimeIdeal m I ∧ ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d → om d I = ψ g) ∧ ∀ s, ∀ᶠ j in Filter.atTop, ∀ I I', IsNonzeroCoprimeIdeal m I → IsNonzeroCoprimeIdeal m I' →
  (∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d → om d I = om d I') → ∃ (t : ℕ) (a a' : 𝓞 K), ¬ p ∣ t ∧ (m : 𝓞 K) ^ s ∣ a - 1 ∧ (m : 𝓞 K) ^ s ∣ a' - 1 ∧ a ≠ 0 ∧ I ^ t * Ideal.span {a} = I' ^ t * Ideal.span {a'}
def TransferIsIdealExtension : Prop := ∀ (m : ℕ) (K N A : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N] [CommGroup A] (E : IntermediateField K N) [NumberField E] [E.fixingSubgroup.FiniteIndex]
  (ψ : (N ≃ₐ[E] N) →* A) d, (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[K] N) ≤ E.fixingSubgroup) → Fd m ψ d →
  Fd m (ψ.comp E.fixingSubgroupEquiv.toMonoidHom).transfer fun q => om d (q.map (algebraMap (𝓞 K) (𝓞 E)))
def OfT : Prop := (ReciprocityAllExponents → CharacterExistenceAllPowers → IdealsRepresentElements) ∧ (ClosedFieldProperties → ReciprocityAllExponents → UnitsNearOneFromLowerLayer → IdealsRepresentElements → TransferIsIdealExtension → CyclotomicKernelTransfer)
end ProPGrothendieck.RestrictedRamification
