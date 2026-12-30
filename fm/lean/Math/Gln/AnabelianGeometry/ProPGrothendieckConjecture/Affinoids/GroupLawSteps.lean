import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.FixedFieldSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ApproximateMapsAndLayers.StatementsLayers
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function Set Filter Topology Finset
section
variable (p : ℕ) {Z : Type}
def GroupLawPMultiple [Field Z] (ζ y : Z) : Z := ∏ n ∈ range p, (y - ∑ i ∈ range n, ζ ^ i)
variable (Z) in
def IsSmallLevel [NormedField Z] (N : ℕ) (x : ℝ) : Prop := ‖(p : Z)‖ * x ^ (N * p ^ 2) < 1
variable {p} {C C' Z' G : Type} [NormedField C] [NormedField Z] [NormedField C'] [NormedField Z'] [Group G] [TopologicalSpace G] (κ : C →+* Z) (κ' : C' →+* Z') (ρ : G →* RingAut Z) (ρ' : G →* RingAut Z') (U V : Subgroup G)
def IsCharacterClassOf (a : Z) (χ : G → ZMod p) : Prop := χ ∈ ContinuousCharactersMod p U ∧ ∃ ζ y, SolvesCharacter ρ norm U χ ζ y ∧ GroupLawPMultiple p ζ y = a
variable (p) in
def HasDifferentNorm (η : ℝ) : Prop := ∀ t δ t' δ', IsTypeTwoField p κ (SubgroupFixedField₄ ρ U) t δ → IsTypeTwoField p κ (SubgroupFixedField₄ ρ V) t' δ' → ‖δ' t‖ = η
def HasBoundedCupPrimitive (f g : Fin 2 → G → ZMod p) (e : G → ZMod p) : Prop := ∃ c : G → ZMod p, (∀ᶠ a in 𝓝 1, c a = 0) ∧ (∀ a ∈ U, ∀ b ∈ U, c (a * b) = c a + c b + ∑ i, g i a * f i b) ∧
  CharacterLevel ρ norm (CharacterKernel₃ U (f 0) ⊓ CharacterKernel₃ U (f 1)) c ≤ CharacterLevel ρ norm (CharacterKernel₃ U (f 0) ⊓ CharacterKernel₃ U (f 1)) e
variable (p) (c : ℝ)
def SmallLevelsMatch : Prop := ∀ χ ∈ ContinuousCharactersMod p U, ∀ x ≥ 1, IsSmallLevel p Z 40 x → IsSmallLevel p Z' 40 (x ^ c) → (CharacterLevel ρ norm U χ ≤ x ↔ CharacterLevel ρ' norm U χ ≤ x ^ c)
def HasDifferentNormAtLeast (ε : ℝ) (U V : Subgroup G) : Prop := V ≤ U ∧ IsOpen (V : Set G) ∧ (∃ η ≥ ε, HasDifferentNorm p κ ρ U V η) ∧ ∃ η ≥ ε, HasDifferentNorm p κ' ρ' U V η
def PowersActAlikeInRange (x d : ℝ) (u : Z) (u' : Z') : Prop := u ∈ SubgroupFixedField₄ ρ U ∧ u' ∈ SubgroupFixedField₄ ρ' U ∧ ‖u‖ ≤ 1 ∧ ‖u'‖ ≤ 1 ∧ ∀ t δ t' δ' (χ ψ : G → ZMod p) a b a' b', IsTypeTwoField p κ (SubgroupFixedField₄ ρ U) t δ → IsTypeTwoField p κ' (SubgroupFixedField₄ ρ' U) t' δ' → IsCharacterClassOf ρ U a χ → IsCharacterClassOf ρ U b ψ → IsCharacterClassOf ρ' U a' χ → IsCharacterClassOf ρ' U b' ψ →
  ‖a‖ ≤ x → ‖b‖ ≤ x → ‖a'‖ ≤ x ^ c → ‖b'‖ ≤ x ^ c → (‖δ b - u ^ p * δ a‖ ≤ x / d ↔ ‖δ' b' - u' ^ p * δ' a'‖ ≤ (x / d) ^ c)
structure Ap (ε : ℝ) (Θ : Z → Z' → Prop) : Prop where
  nm : ∀ a a', Θ a a' → ‖a‖ ≤ 1 ∧ ‖a'‖ ≤ 1 ∧ ∀ s ≥ ε, ‖a‖ ≤ s ↔ ‖a'‖ ≤ s ^ c
  rg : Θ 1 1 ∧ ∀ a a' b b', Θ a a' → Θ b b' → Θ (a - b) (a' - b') ∧ Θ (a * b) (a' * b')
  eq : ∀ σ a a', Θ a a' → Θ (ρ σ a) (ρ' σ a')
  sj : ∀ U : Subgroup G, IsOpen (U : Set G) → (∀ a ∈ SubgroupFixedField₄ ρ U, ‖a‖ ≤ 1 → ∃ a' ∈ SubgroupFixedField₄ ρ' U, Θ a a') ∧ ∀ a' ∈ SubgroupFixedField₄ ρ' U, ‖a'‖ ≤ 1 → ∃ a ∈ SubgroupFixedField₄ ρ U, Θ a a'
def HasEquivariantValuedIso : Prop := ∃ Φ : Z ≃+* Z', (∀ a, ‖Φ a‖ ≤ 1 ↔ ‖a‖ ≤ 1) ∧ ∀ σ a, Φ (ρ σ a) = ρ' σ (Φ a)
end
def N0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Z : Type) [Field Z] (v : AbsoluteValue Z ℝ) (ζ : Z), IsNonarchimedean v → v p < 1 → ∑ i ∈ range p, ζ ^ i = 0 → v (ζ - 1) ^ (p - 1) = v p ∧ (∀ n, v (∑ i ∈ range n, ζ ^ i - n) ≤ v (ζ - 1)) ∧
  (∀ y, 1 + (ζ - 1) ^ p * GroupLawPMultiple p ζ y = (1 + (ζ - 1) * y) ^ p ∧ v (GroupLawPMultiple p ζ y - (y ^ p - y)) ≤ v (ζ - 1) * max 1 (v y) ^ (p - 1) ∧ max 1 (v (GroupLawPMultiple p ζ y)) = max 1 (v y) ^ p ∧
    ∀ y', GroupLawPMultiple p ζ (y + y' + (ζ - 1) * y * y') = GroupLawPMultiple p ζ y + GroupLawPMultiple p ζ y' + (ζ - 1) ^ p * GroupLawPMultiple p ζ y * GroupLawPMultiple p ζ y') ∧
  ∃ (m : Z) (P : Polynomial Z), v (m + 1) ≤ v (ζ - 1) ∧ P.Monic ∧ P.natDegree = p ∧ (∀ i, P.coeff i ∈ Subring.closure {ζ}) ∧ ∀ y, P.eval y = GroupLawPMultiple p ζ y ∧ P.derivative.eval y = m * (1 + (ζ - 1) * y) ^ (p - 1)
def N1 : Prop := ForAllClosedCompleteFields fun p _ C _ _ => ∀ (Z : Type) [NormedField Z] [IsUltrametricDist Z] (κ : C →+* Z) K t δ, IsTypeTwoField p κ K t δ → (∀ a ∈ K, ‖a‖ ≤ 1 → (‖δ a‖ < 1 ↔ ∃ b ∈ K, ‖a - b ^ p‖ < 1)) ∧
  (∀ b : ℕ → Z, (∀ i, b i ∈ K) → ∀ j < p, ‖b j‖ ^ p ≤ ‖∑ i ∈ range p, b i ^ p * t ^ i‖) ∧ (∀ δ', IsBoundedDerivation κ K δ' → ∀ a ∈ K, δ' a = δ a * δ' t) ∧
  ∃ (κ₁ : C →+* K) (t₁ : K) (δ₁ : K → K), (∀ c, κ₁ c = κ c) ∧ t₁ = t ∧ (∀ a, δ₁ a = δ a) ∧ IsTypeTwoField p κ₁ ⊤ t₁ δ₁
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (C Z : Type) [NormedField C] [NormedField Z] (G : Type) [Group G] [TopologicalSpace G], (C →+* Z) → (G →* RingAut Z) → Subgroup G → Z → (Z → Z) → Prop) : Prop :=
  ForAllLocalGaloisActions fun p _ C Z _ _ G _ _ κ ρ => ∀ (U : Subgroup G) t δ, IsOpen (U : Set G) → IsTypeTwoField p κ (SubgroupFixedField₄ ρ U) t δ → T p C Z G κ ρ U t δ
def NormalFormsAndLevels : Prop := AV fun p _ _ Z _ _ _ _ _ κ ρ U _ δ => (∃ ζ : Z, ∑ i ∈ range p, ζ ^ i = 0) ∧ ∀ ζ : Z, ∑ i ∈ range p, ζ ^ i = 0 → ζ ∈ κ.range ∧ (∀ a ∈ SubgroupFixedField₄ ρ U, ‖1 + (ζ - 1) ^ p * a‖ = 1 → ∃ χ ∈ ContinuousCharactersMod p U, ∃ y, SolvesCharacter ρ norm U χ ζ y ∧ GroupLawPMultiple p ζ y = a) ∧
  ∀ χ ∈ ContinuousCharactersMod p U, (∃ y, SolvesCharacter ρ norm U χ ζ y ∧ CharacterLevel ρ norm U χ = max 1 (‖y‖ ^ p) ∧ (1 < ‖y‖ → ‖δ (GroupLawPMultiple p ζ y)‖ = ‖y‖ ^ p)) ∧ (∀ ψ ∈ ContinuousCharactersMod p U, CharacterLevel ρ norm U (χ - ψ) ≤ max (CharacterLevel ρ norm U χ) (CharacterLevel ρ norm U ψ)) ∧
    ∀ y, SolvesCharacter ρ norm U χ ζ y → GroupLawPMultiple p ζ y ∈ SubgroupFixedField₄ ρ U ∧ (‖GroupLawPMultiple p ζ y‖ < 1 → χ = 0) ∧ ∀ x ≥ 1, ‖y‖ ≤ x → (CharacterLevel ρ norm U χ ≤ x ↔ ‖δ (GroupLawPMultiple p ζ y)‖ ≤ x)
def F2 : Prop := AV fun p _ _ _ _ _ G _ _ κ ρ U _ _ => (∀ V ≤ U, IsOpen (V : Set G) → ∃ η ∈ Ioc (0 : ℝ) 1, HasDifferentNorm p κ ρ U V η ∧ ∀ W ≤ V, IsOpen (W : Set G) → ∀ η', HasDifferentNorm p κ ρ V W η' → HasDifferentNorm p κ ρ U W (η * η')) ∧
  ∀ χ ∈ ContinuousCharactersMod p U, (∀ η, HasDifferentNorm p κ ρ U (CharacterKernel₃ U χ) η → η ^ p * CharacterLevel ρ norm U χ ^ (p - 1) = 1) ∧ (CharacterLevel ρ norm U χ = 1 ↔ ∀ σ ∈ U, (∀ a, ‖a‖ ≤ 1 → ‖ρ σ a - a‖ < 1) → χ σ = 0)
def SmallClassesAdd : Prop := AV fun p _ _ Z _ _ G _ _ _ ρ U _ δ => ∀ x ≥ 1, IsSmallLevel p Z 2 x → (∀ a ∈ SubgroupFixedField₄ ρ U, ‖a‖ ≤ x → ∃ χ : G → ZMod p, IsCharacterClassOf ρ U a χ) ∧ (∀ χ ∈ ContinuousCharactersMod p U, CharacterLevel ρ norm U χ ≤ x → ∃ a, IsCharacterClassOf ρ U a χ ∧ ‖a‖ ≤ x) ∧
  ∀ a b (χ ψ : G → ZMod p), IsCharacterClassOf ρ U a χ → IsCharacterClassOf ρ U b ψ → ‖a‖ ≤ x → ‖b‖ ≤ x → a ∈ SubgroupFixedField₄ ρ U ∧ IsCharacterClassOf ρ U (a - b) (χ - ψ) ∧ ∀ s ≥ 1, x ≤ s ^ p → (CharacterLevel ρ norm U χ ≤ s ↔ ‖δ a‖ ≤ s)
def CharacterRelationStatement : Prop := AV fun p _ _ Z _ _ G _ _ κ ρ U _ δ => ∀ (φ γ η : ℝ) (f g : Fin 2 → Z) (χ ψ : Fin 2 → G → ZMod p), ∀ e ∈ ContinuousCharactersMod p U, 1 ≤ φ → 1 ≤ γ → IsSmallLevel p Z 10 (γ * φ) → (∀ i, IsCharacterClassOf ρ U (f i) (χ i) ∧ IsCharacterClassOf ρ U (g i) (ψ i) ∧ ‖f i‖ ≤ φ ∧ ‖g i‖ ≤ γ) →
  HasDifferentNorm p κ ρ U (CharacterKernel₃ U (χ 0) ⊓ CharacterKernel₃ U (χ 1)) η → CharacterLevel ρ norm U e ≤ γ * φ → γ ^ p * φ ≤ CharacterLevel ρ norm U e ^ p → γ * φ < (CharacterLevel ρ norm U e * η) ^ p →
    (HasBoundedCupPrimitive ρ U χ ψ e ↔ ∃ b ∈ SubgroupFixedField₄ ρ U, ‖b‖ ≤ γ * φ ∧ ‖∑ i, g i * δ (f i) - δ b‖ ≤ CharacterLevel ρ norm U e)
def SmallLevelsMatchExists : Prop := L2 fun p _ _ _ _ _ _ _ _ _ G _ _ _ _ ρ ρ' => ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ c > 0, SmallLevelsMatch p ρ ρ' U c
def SmallLevelsMatchTransfer : Prop := L2 fun p _ _ _ _ _ _ _ _ _ _ _ _ κ κ' ρ ρ' => ∀ c > 0, ∃ ε < 1, ∀ U V, HasDifferentNormAtLeast p κ κ' ρ ρ' ε U V → SmallLevelsMatch p ρ ρ' U c → SmallLevelsMatch p ρ ρ' V c
def NearLayerChains : Prop := L2 fun p _ _ _ _ _ _ _ _ _ G _ _ κ κ' ρ ρ' => (∃ c > 0, ∀ U : Subgroup G, IsOpen (U : Set G) → SmallLevelsMatch p ρ ρ' U c) ∧
  ∀ ε < 1, ∀ U V : Subgroup G, V ≤ U → IsOpen (V : Set G) → ∃ W, Relation.ReflTransGen (HasDifferentNormAtLeast p κ κ' ρ ρ' ε) U W ∧ Relation.ReflTransGen (HasDifferentNormAtLeast p κ κ' ρ ρ' ε) V W
def SmallLevelsMatchConsequence : Prop := L2 fun p _ _ Z _ Z' _ _ _ _ G _ _ κ κ' ρ ρ' => ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ c > 0, SmallLevelsMatch p ρ ρ' U c → ∀ x d, 1 ≤ d → d ^ 4 ≤ x → IsSmallLevel p Z 500 x → IsSmallLevel p Z' 500 (x ^ c) →
  (∀ u ∈ SubgroupFixedField₄ ρ U, ‖u‖ ≤ 1 → ∃ u', PowersActAlikeInRange p κ κ' ρ ρ' U c x d u u') ∧ ∀ u' ∈ SubgroupFixedField₄ ρ' U, ‖u'‖ ≤ 1 → ∃ u, PowersActAlikeInRange p κ κ' ρ ρ' U c x d u u'
def MonotoneRelationFamilyExists : Prop := L2 fun p _ _ Z _ Z' _ _ _ _ _ _ _ _ _ ρ ρ' => ∃ c > 0, ∃ (N : ℕ) (Θ : ℝ → Z → Z' → Prop), Monotone Θ ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, IsSmallLevel p Z N ε⁻¹ → IsSmallLevel p Z' N (ε⁻¹ ^ c) → Ap ρ ρ' c ε (Θ ε)
def ApproximateIsoFamilyLimit : Prop := L2 fun _ _ _ Z _ Z' _ _ _ _ _ _ _ _ _ ρ ρ' => ∀ c > 0, ∀ Θ : ℝ → Z → Z' → Prop, Monotone Θ → (∀ ε ∈ Ioo (0 : ℝ) 1, Ap ρ ρ' c ε (Θ ε)) → HasEquivariantValuedIso ρ ρ'
def NearlyFixedNearFixed : Prop := ForAllLocalGaloisActions fun p _ _ Z _ _ G _ _ _ ρ => (p : Z) ≠ 0 → ∃ m : ℝ, ∀ (H : Subgroup G) a ε, (∀ σ ∈ H, ‖ρ σ a - a‖ ≤ ε) → ∃ b ∈ SubgroupFixedField₄ ρ H, ‖a - b‖ ≤ m * ε
def ApproximateIsoCharacteristic : Prop := L2 fun p _ _ Z _ Z' _ _ _ _ _ _ _ _ _ ρ ρ' => ∀ c > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ Θ, Ap ρ ρ' c ε Θ → ((p : Z) = 0 ↔ (p : Z') = 0)
def CompatiblePowerRootSystems : Prop := AV fun p _ _ Z _ _ _ _ _ _ ρ U t _ => (p : Z) ≠ 0 → ∀ r : ℕ → Z, r 0 = t → (∀ n, r (n + 1) ^ p = r n) → (∀ e : ℕ → Z, e 0 = 1 → (∀ n, e (n + 1) ^ p = e n) → ∃ γ ∈ U, ∀ n, ρ γ (r n) = e n * r n) ∧
  ∀ ξ ∈ SubgroupFixedField₄ ρ U, ∀ γ ∈ U, (∀ ε > 0, ∃ b, ‖b‖ = 1 ∧ ‖ρ γ b - ξ * b‖ ≤ ε ∧ ∀ σ ∈ U, (∀ n, ρ σ (r n) = r n) → ‖ρ σ b - b‖ ≤ ε) → ∃ n, ξ ^ p ^ n = 1
def UntiltDeterminedByRootOfUnity : Prop := ∀ (p : ℕ) [Fact p.Prime], FieldOfNormsTowers.ForallCompleteAlgClosedFields fun C _ _ => FieldOfNormsTowers.ForallCompleteAlgClosedFields fun Ω _ _ => FieldOfNormsTowers.ForallCompleteAlgClosedFields fun Ω' _ _ => ∀ (s : C →* Ω) (s' : C →* Ω') η, CharP C p → FieldOfNormsTowers.IsTiltSharpMap s p → FieldOfNormsTowers.IsTiltSharpMap s' p →
  s η ≠ 1 → s (η ^ p) = 1 → s' η ≠ 1 → s' (η ^ p) = 1 → ∃ Φ : Ω ≃+* Ω', ∀ c, Φ (s c) = s' c
def L0 : Prop := L2 fun p _ _ Z _ Z' _ _ _ _ _ _ _ _ _ ρ ρ' => (p : Z) ≠ 0 → (p : Z') ≠ 0 → ∀ c > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ Θ, Ap ρ ρ' c ε Θ → HasEquivariantValuedIso ρ ρ'
def OfL : Prop := (N0 → N1 → NormalFormsAndLevels) ∧ (N0 → N1 → NormalFormsAndLevels → F2 ∧ SmallClassesAdd) ∧ (N0 → N1 → NormalFormsAndLevels → F2 → SmallClassesAdd → CharacterRelationStatement) ∧ (N1 → NormalFormsAndLevels → F2 → SmallClassesAdd → (CharacterRelationStatement → SmallLevelsMatchExists ∧ SmallLevelsMatchConsequence) ∧ (SmallLevelsMatchExists → SmallLevelsMatchTransfer) ∧ (SmallLevelsMatchExists → SmallLevelsMatchTransfer → NearLayerChains) ∧ (NearLayerChains → SmallLevelsMatchConsequence → MonotoneRelationFamilyExists)) ∧
  (N1 → NearlyFixedNearFixed → ApproximateIsoCharacteristic ∧ CompatiblePowerRootSystems) ∧ (NearlyFixedNearFixed → CompatiblePowerRootSystems → UntiltDeterminedByRootOfUnity → L0) ∧ (MonotoneRelationFamilyExists → ApproximateIsoFamilyLimit → ApproximateIsoCharacteristic → L0 → LC)
end ProPGrothendieck.AffinoidCountableDescent
