import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.Statement
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function Set Filter Topology
section
variable {G Z : Type} [Group G] [TopologicalSpace G] [Field Z] (ρ : G →* RingAut Z)
def SubgroupFixedField₄ (U : Subgroup G) : Subfield Z := ⨅ σ ∈ U, RingHom.eqLocusField (ρ σ : Z →+* Z) (.id Z)
structure IsGaloisAction₂ : Prop where
  tg : IsTopologicalGroup G
  cp : CompactSpace G
  t2 : T2Space G
  ij : Injective ρ
  op : ∀ a, IsOpen {σ | ρ σ a = a}
def ContinuousCharactersMod (n : ℕ) (U : Subgroup G) : AddSubgroup (G → ZMod n) := .closure {χ | (∀ a ∈ U, ∀ b ∈ U, χ (a * b) = χ a + χ b) ∧ (∀ᶠ a in 𝓝 1, χ a = 0) ∧ ∀ a ∉ U, χ a = 0}
def CharacterKernel₃ {n : ℕ} (U : Subgroup G) (χ : G → ZMod n) : Subgroup G := .closure {a ∈ U | χ a = 0}
variable (v : Z → ℝ)
def NormDecompositionGroup : Subgroup G := .closure {σ | ∀ a, v (ρ σ a) = v a}
variable {p : ℕ} (U : Subgroup G) (χ : G → ZMod p)
def SolvesCharacter (ζ y : Z) : Prop := ∑ i ∈ Finset.range p, ζ ^ i = 0 ∧ v (1 + (ζ - 1) * y) = 1 ∧ ∀ σ ∈ U, ρ σ y = ζ ^ (χ σ).val * y + ∑ i ∈ Finset.range (χ σ).val, ζ ^ i
def CharacterLevel : ℝ := sInf {r | 1 ≤ r ∧ ∃ ζ y, SolvesCharacter ρ v U χ ζ y ∧ v y ^ p ≤ r}
end
section
variable (p : ℕ) {C Z : Type} [NormedField C] [NormedField Z] (κ : C →+* Z)
def IsBoundedDerivation (K : Subfield Z) (δ : Z → Z) : Prop := (∀ c, δ (κ c) = 0) ∧ ∀ a ∈ K, ‖δ a‖ ≤ ‖a‖ ∧ ∀ b ∈ K, δ (a + b) = δ a + δ b ∧ δ (a * b) = a * δ b + b * δ a
structure IsTypeTwoField (K : Subfield Z) (t : Z) (δ : Z → Z) : Prop where
  cp : IsComplete (K : Set Z)
  kc : ∀ c, κ c ∈ K ∧ ‖κ c‖ = ‖c‖
  vl : ∀ a ∈ K, δ a ∈ K ∧ ∃ c : C, ‖a‖ = ‖c‖
  de : IsBoundedDerivation κ K δ
  tt : t ∈ K ∧ ‖t‖ = 1 ∧ δ t = 1
  sp : ∀ a ∈ K, ∃ b : ℕ → Z, (∀ i, b i ∈ K ∧ ‖b i‖ ^ p ≤ ‖a‖) ∧ ‖a - ∑ i ∈ Finset.range p, b i ^ p * t ^ i‖ ≤ ‖(p : Z)‖ * ‖a‖
  ba : ∀ y, ∃ b ∈ K, ∀ b' ∈ K, ‖y - b‖ ≤ ‖y - b'‖
  cs : (p : Z) = 0 → ∀ a, (∀ n, ∃ b ∈ K, b ^ p ^ n = a) → a ∈ range κ
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : G →* RingAut Z)
structure Lo : Prop where
  ul : IsUltrametricDist Z
  sc : IsSepClosed Z
  ga : IsGaloisAction₂ ρ
  is : ∀ σ a, ‖ρ σ a‖ = ‖a‖
  ty : ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ t δ, IsTypeTwoField p κ (SubgroupFixedField₄ ρ U) t δ
end
section
variable (C : Type) [NormedField C] [IsUltrametricDist C] {Ω : Type} [Field Ω] [Algebra (TateFractionField C) Ω]
def IsAboveGaussPoint (v : AbsoluteValue Ω ℝ) : Prop := ∀ f, IsGreatest (range fun n => ‖PowerSeries.coeff n f.1‖) (v (ja C Ω f))
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : G →* RingAut Ω)
def IsAffinoidFundamentalGroup : Prop := IsGaloisAction₂ ρ ∧ ∃ F : IntermediateField (TateFractionField C) Ω, F.toSubfield = SubgroupFixedField₄ ρ ⊤ ∧ IsUniversalAffinoidCovering C F
variable {Z : Type} [NormedField Z] {D : Subgroup G} (τ : D →* RingAut Z)
def IsDenseEquivariantMap (θ : Ω →+* Z) : Prop := (∀ (σ : D) x, θ (ρ σ x) = τ σ (θ x)) ∧ (∀ ε > 0, ∃ c ≠ 0, ∀ x, IsSpectralNormLeOne C x → ‖θ (co C Ω c * x)‖ ≤ ε) ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) → (SubgroupFixedField₄ τ (U.subgroupOf D) : Set Z) ⊆ closure (θ '' SubgroupFixedField₄ ρ U)
def IsLocalFieldAt (p : ℕ) (v : AbsoluteValue Ω ℝ) (τ : NormDecompositionGroup ρ v →* RingAut Z) (ι : Ω →+* Z) : Prop := IsAboveGaussPoint C v ∧ Lo p (ι.comp (co C Ω)) τ ∧ IsDenseEquivariantMap C ρ τ ι ∧ ∀ x, ‖ι x‖ = v x
def LevelAtPlace₃ {p : ℕ} (v : AbsoluteValue Ω ℝ) (U : Subgroup G) (χ : G → ZMod p) : ℝ := CharacterLevel ρ v (U ⊓ NormDecompositionGroup ρ v) χ
end
structure LevelConductorData {H I : Type} [AddCommGroup H] [Fintype I] (β : H → ℕ) (lv : I → H → ℝ) (tr : I → H → Prop) (s : I → H → ℤ) : Prop where
  ul : ∀ i f g, 1 ≤ lv i f ∧ lv i (f - g) ≤ max (lv i f) (lv i g)
  tr1 : ∀ i, tr i 0 ∧ ∀ f, tr i f → lv i f = 1 ∧ ∀ h, s i (h + f) = s i h
  bd : BddBelow (range fun h => ∑ i, s i h) ∧ ∀ h : ℕ → H, BddAbove (range fun j => β (h j)) ↔ BddAbove (range fun j => ∑ i, s i (h j))
  lo : ∀ i f g, lv i g < lv i f → s i (f + g) = s i f
  l1 : ∀ i f, lv i f = 1 → ∃ c, ∀ h, |s i (h + f) - s i h| ≤ c
  bu : ∀ i, (∃ f, 1 < lv i f) ∧ ∀ f a b, 1 ≤ a → a < b → b ≤ lv i f → ∃ r ∈ Ioo a b, ∀ m, ∃ h, (∀ k ≠ i, tr k h) ∧ lv i h = r ∧ m ≤ s i h
  pg : ∀ i, ∃ n, ∀ r > 1, ∀ f : Fin n → H, (∀ a, lv i (f a) = r ∧ ∀ b ≠ a, lv i (f a - f b) = r) → ∀ m, ∃ m', ∀ h, lv i h = r → (∀ a, lv i (h + f a) = r) → m' ≤ s i h → ∃ a, m ≤ s i (h + f a)
def ForAllTateGaloisActions (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω] (G : Type) [Group G] [TopologicalSpace G], (G →* RingAut Ω) → Prop) : Prop :=
  ForAllClosedCompleteFields fun p _ C _ _ => ∀ (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω] (G : Type) [Group G] [TopologicalSpace G] ρ, IsAffinoidFundamentalGroup C ρ → T p C Ω G ρ
def A2 (T : ∀ (_ _ : ℕ) (C C' : Type) [NormedField C] [IsUltrametricDist C] [NormedField C'] [IsUltrametricDist C'] (Ω Ω' : Type) [Field Ω] [Algebra (TateFractionField C) Ω] [Field Ω'] [Algebra (TateFractionField C') Ω'] (G : Type) [Group G] [TopologicalSpace G],
    (G →* RingAut Ω) → (G →* RingAut Ω') → Prop) : Prop :=
  ForAllTateGaloisActions fun p _ C _ _ Ω _ _ G _ _ ρ => ForAllClosedCompleteFields fun p' _ C' _ _ => ∀ (Ω' : Type) [Field Ω'] [Algebra (TateFractionField C') Ω'] ρ', IsAffinoidFundamentalGroup C' ρ' → T p p' C C' Ω Ω' G ρ ρ'
def MaximumPrincipleAtPoints : Prop := ForAllTateGaloisActions fun _ _ C _ _ Ω _ _ G _ _ ρ => (∀ x, IsSpectralNormLeOne C x ↔ (ja C Ω).IsIntegralElem x ∧ ∀ v, IsAboveGaussPoint C v → v x ≤ 1) ∧ (∀ v : AbsoluteValue Ω ℝ, IsAboveGaussPoint C v → IsNonarchimedean v ∧ IsClosed (NormDecompositionGroup ρ v : Set G)) ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) → IsAffinoidFundamentalGroup C (ρ.comp U.subtype) ∧ (∀ v w : AbsoluteValue Ω ℝ, IsAboveGaussPoint C v → (∀ x ∈ SubgroupFixedField₄ ρ U, w x = v x) → ∃ σ ∈ U, ∀ x, w x = v (ρ σ x)) ∧
    ∃ (n : ℕ) (v : Fin (n + 1) → AbsoluteValue Ω ℝ), (∀ i, IsAboveGaussPoint C (v i)) ∧ ∀ w, IsAboveGaussPoint C w → ∃! i, ∀ x ∈ SubgroupFixedField₄ ρ U, w x = v i x
def LocalFieldAtPointExists : Prop := ForAllTateGaloisActions fun p _ C _ _ Ω _ _ G _ _ ρ => ∀ v, IsAboveGaussPoint C v → ∃ (Z : Type) (_ : NormedField Z) (τ : _) (ι : Ω →+* Z), IsLocalFieldAt C ρ p v τ ι ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ χ ∈ ContinuousCharactersMod p U, LevelAtPlace₃ ρ v U χ = CharacterLevel τ norm (U.subgroupOf _) (χ ∘ Subtype.val)
def PrimeToPCharacterFiniteness : Prop := ForAllTateGaloisActions fun p _ C _ _ Ω _ _ G _ _ ρ => ∀ l : ℕ, l.Prime → l ≠ p → Finite (ContinuousCharactersMod l (⊤ : Subgroup G)) ∧ ∀ (I : Type) [Fintype I] (v : I → AbsoluteValue Ω ℝ), (∀ i, IsAboveGaussPoint C (v i)) → (∀ w, IsAboveGaussPoint C w → ∃! i, ∀ x ∈ SubgroupFixedField₄ ρ ⊤, w x = v i x) →
  ∃ s, LevelConductorData (H := ContinuousCharactersMod p (⊤ : Subgroup G)) (fun χ => Nat.card (ContinuousCharactersMod l (CharacterKernel₃ ⊤ χ.1))) (fun i χ => LevelAtPlace₃ ρ (v i) ⊤ χ.1) (fun i χ => ∀ σ ∈ NormDecompositionGroup ρ (v i), χ.1 σ = 0) s
def PointsCorrespond : Prop := A2 fun p p' C C' _ _ _ _ _ _ _ _ _ _ G _ _ ρ ρ' => p' = p ∧ ∀ v, IsAboveGaussPoint C v → ∃ v', IsAboveGaussPoint C' v' ∧ NormDecompositionGroup ρ' v' = NormDecompositionGroup ρ v ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ χ ∈ ContinuousCharactersMod p U, ∀ ψ ∈ ContinuousCharactersMod p U, LevelAtPlace₃ ρ v U χ < LevelAtPlace₃ ρ v U ψ ↔ LevelAtPlace₃ ρ' v' U χ < LevelAtPlace₃ ρ' v' U ψ
def ForAllLocalGaloisActions (T : ∀ (p : ℕ) [Fact p.Prime] (C Z : Type) [NormedField C] [NormedField Z] (G : Type) [Group G] [TopologicalSpace G], (C →+* Z) → (G →* RingAut Z) → Prop) : Prop :=
  ForAllClosedCompleteFields fun p _ C _ _ => ∀ (Z : Type) [NormedField Z] (G : Type) [Group G] [TopologicalSpace G] κ ρ, Lo p κ ρ → T p C Z G κ ρ
def L2 (T : ∀ (p : ℕ) [Fact p.Prime] (C Z C' Z' : Type) [NormedField C] [NormedField Z] [NormedField C'] [NormedField Z'] (G : Type) [Group G] [TopologicalSpace G], (C →+* Z) → (C' →+* Z') → (G →* RingAut Z) → (G →* RingAut Z') → Prop) : Prop :=
  ForAllLocalGaloisActions fun p _ C Z _ _ G _ _ κ ρ => ForAllClosedCompleteFields fun p' _ C' _ _ => p' = p → ∀ (Z' : Type) [NormedField Z'] κ' ρ', Lo p κ' ρ' →
    (∀ U : Subgroup G, IsOpen (U : Set G) → ∀ χ ∈ ContinuousCharactersMod p U, ∀ ψ ∈ ContinuousCharactersMod p U, CharacterLevel ρ norm U χ < CharacterLevel ρ norm U ψ ↔ CharacterLevel ρ' norm U χ < CharacterLevel ρ' norm U ψ) → T p C Z C' Z' G κ κ' ρ ρ'
def LC : Prop := L2 fun _ _ _ Z _ Z' _ _ _ _ _ _ _ _ _ ρ ρ' => ∃ Φ : Z ≃+* Z', (∀ a, ‖Φ a‖ ≤ 1 ↔ ‖a‖ ≤ 1) ∧ ∀ σ a, Φ (ρ σ a) = ρ' σ (Φ a)
def LocalIsomorphismGluing : Prop := A2 fun p p' C C' _ _ _ _ Ω Ω' _ _ _ _ _ _ _ ρ ρ' => p' = p → (∀ v, IsAboveGaussPoint C' v → ∃ (Z : Type) (_ : NormedField Z) (τ : _) (ι : Ω' →+* Z) (θ : _), IsLocalFieldAt C' ρ' p v τ ι ∧ IsDenseEquivariantMap C ρ τ θ) →
  ∃ θ : Ω →+* Ω', (∀ x, (ja C Ω).IsIntegralElem x → (ja C' Ω').IsIntegralElem (θ x)) ∧ (∀ c, θ (co C Ω c) ∈ range (co C' Ω')) ∧
    ∀ v (Z : Type) [NormedField Z] τ (ι : Ω' →+* Z) θ', IsLocalFieldAt C' ρ' p v τ ι → IsDenseEquivariantMap C ρ τ θ' → θ' = ι.comp θ
def AffinoidReductionToSteps : Prop := MaximumPrincipleAtPoints → LocalFieldAtPointExists → PointsCorrespond → LC → LocalIsomorphismGluing → AffinoidIsomorphismTheorem
end ProPGrothendieck.AffinoidCountableDescent
