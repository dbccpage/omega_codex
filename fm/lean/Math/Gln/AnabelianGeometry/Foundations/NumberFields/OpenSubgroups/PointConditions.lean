import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.Generators
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

def SatisfiesPointPremises {O : Type} [CommRing O] {a d s y : ℕ} {Φ : Type} [Group Φ] {O' : Type} [CommRing O']
    [Algebra O O'] (x : MarkedGeneratorIndex a d s → Φ) (r : Fin y → Φ) (χ : Fin a → O) (N : Fin s → ℕ)
    (ρ : Φ →* GL (Fin 2) (R0 O a d s)) (ξ : R0 O a d s →ₐ[O] O') : Prop :=
  GeneratorMatrixConditions (fun i => algebraMap O O' (χ i)) N (fun i => (ρ (x i) : M2 (R0 O a d s)).map ξ) ∧
    ∀ j, (ρ (r j) : M2 (R0 O a d s)).map ξ = 1

def ValuationAtLeast {O R O' : Type} [CommRing O] [CommRing R] [CommRing O'] [Algebra O R] [Algebra O O']
    (ξ : R →ₐ[O] O') (t : R) (p q : ℕ) : Prop := (2 : O') ^ p ∣ ξ t ^ q

def Cv : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
  IsAdicComplete (maximalIdeal R) R → ∀ J : ℕ → Ideal R, Antitone J → ⨅ n, J n = ⊥ →
    ∀ m, ∃ n, J n ≤ maximalIdeal R ^ m

def PowerSeriesIdealStatement : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (f : PS σ O),
  Q.IsPrime → (2 : PS σ O) ∉ Q → f ∉ Q →
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O') (_ : Module.Finite O O') (_ : CharZero O') (ξ : PS σ O →ₐ[O] O'), Q ≤ RingHom.ker ξ ∧ ξ f ≠ 0

def LocalDomainStatement : Prop := ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ],
  (IsField Λ ∨ IsDiscreteValuationRing Λ ∧ IsAdicComplete (maximalIdeal Λ) Λ) →
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (t : τ → Λ),
    let ψ : MvPolynomial τ (PS σ Λ) →+* PS (σ ⊕ τ) Λ :=
      MvPolynomial.eval₂Hom (MvPowerSeries.rename (R := Λ) (Sum.inl : σ → σ ⊕ τ)).toRingHom
        (fun j => MvPowerSeries.C (t j) + MvPowerSeries.X (Sum.inr j))
    ψ.Flat ∧ ∀ J : Ideal (MvPolynomial τ (PS σ Λ)), J.IsPrime →
      J ≤ (maximalIdeal (PS (σ ⊕ τ) Λ)).comap ψ →
      ∀ (e : ℕ) (w : Fin e → MvPolynomial τ (PS σ Λ) ⧸ J),
        AlgebraicIndependent (PS σ Λ ⧸ J.comap (algebraMap (PS σ Λ) (MvPolynomial τ (PS σ Λ)))) w →
        ringKrullDim (PS σ Λ ⧸ J.comap (algebraMap (PS σ Λ) (MvPolynomial τ (PS σ Λ)))) + (e : WithBot ℕ∞) ≤
          ringKrullDim (PS (σ ⊕ τ) Λ ⧸ J.map ψ)

def OrderedMatrixProductsStatement : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A : Fin n → GL (Fin 2) R),
  let w : Finset (Fin n) → M2 R := fun s => ((s.sort (· ≤ ·)).map fun i => (A i : M2 R)).prod
  let S : Subring R := Subring.closure ({t | ∃ s, t = (w s).trace} ∪ {t | ∃ i, t = (A i : M2 R).det} ∪
    {t | ∃ i, t = (((Matrix.GeneralLinearGroup.det (A i))⁻¹ : Rˣ) : R)})
  ∀ g ∈ Subgroup.closure (Set.range A), (g : M2 R) ∈ Submodule.span S (Set.range w)

def PointConditionStatement : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s y _ Φ _ _ x _ _ r _ χ N ρ =>
  a + s ≤ y + 1 →
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O') (_ : Module.Finite O O') (_ : CharZero O') (ξ : R0 O a d s →ₐ[O] O') (f f' : Φ),
    SatisfiesPointPremises x r χ N ρ ξ ∧ ξ (ρ ⁅f, f'⁆ : M2 (R0 O a d s)).trace ≠ 2) →
  ∃ (n : ℕ) (w : Fin n → Φ) (θ : PS (Fin n) O →ₐ[O] R0 O a d s) (Q : Ideal (PS (Fin n) O)),
    Q.IsPrime ∧ ringKrullDim (PS (Fin n) O ⧸ Q) ≤ ((1 + 2 * d : ℕ) : WithBot ℕ∞) ∧
    (∀ i, θ (MvPowerSeries.X i) = (ρ (w i) : M2 (R0 O a d s)).trace - 2) ∧
    (∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (ξ : R0 O a d s →ₐ[O] O'), SatisfiesPointPremises x r χ N ρ ξ → Q ≤ RingHom.ker (ξ.comp θ)) ∧
    ∀ f : Φ, ∃ t : PS (Fin n) O, ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (ξ : R0 O a d s →ₐ[O] O'), SatisfiesPointPremises x r χ N ρ ξ →
      ξ (θ t) = ξ (ρ f : M2 (R0 O a d s)).trace

def NN : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)), Q.IsPrime → (2 : PS σ O) ∉ Q →
  ∃ (e : ℕ) (φ : PS (Fin e) O →ₐ[O] PS σ O ⧸ Q), Function.Injective φ ∧ φ.toRingHom.Finite ∧
    ringKrullDim (PS σ O ⧸ Q) = ((e + 1 : ℕ) : WithBot ℕ∞)

def PowerSeriesIdealStatement₂ : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (e : ℕ)
  (φ : PS (Fin e) O →ₐ[O] PS σ O ⧸ Q), Q.IsPrime → (2 : PS σ O) ∉ Q → Function.Injective φ →
  φ.toRingHom.Finite → ringKrullDim (PS σ O ⧸ Q) = ((e + 1 : ℕ) : WithBot ℕ∞) →
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : PS σ O ⧸ Q →ₐ[O] O'), ∃ C : ℕ, ∀ (t : PS σ O ⧸ Q) (k : ℕ), 1 ≤ k →
    ¬ (2 : O') ^ k ∣ x t → ∃ f : PS (Fin e) O, f ∉ maximalIdeal (PS (Fin e) O) ^ (C * k) ∧ t ∣ φ f

def PowerSeriesUniformConstant : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ e : ℕ, ∃ C : ℕ, ∀ (f : PS (Fin e) O) (ν n : ℕ),
  f ∉ maximalIdeal (PS (Fin e) O) ^ ν →
    Module.length (PS (Fin e) O) (PS (Fin e) O ⧸ (Ideal.span {f} ⊔ maximalIdeal (PS (Fin e) O) ^ n)) ≤
      ((C * ν * n ^ e : ℕ) : ℕ∞)

def Og : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (P : ℕ) (L : Submodule O (Fin P → O')) (t : Fin P → L) (n ℓ : ℕ),
  Module.length O (L ⧸ (Submodule.pi Set.univ
      (fun _ : Fin P => (Ideal.span {(2 : O') ^ (2 * n + 1)}).restrictScalars O)).comap L.subtype) ≤
    ((ℓ * n : ℕ) : ℕ∞) → 1 ≤ n →
  (2 : O') ^ (n * (P - ℓ)) ∣ (Matrix.of fun i j => ((t j : Fin P → O') i)).det

def C1 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (D b : ℕ) (c C : ℝ)
  (x : PS σ O ⧸ Q →ₐ[O] O), Q.IsPrime → ringKrullDim (PS σ O ⧸ Q) ≤ ((1 + D : ℕ) : WithBot ℕ∞) →
  1 ≤ D → 1 ≤ b → 0 < c → ∃ c' > (0 : ℝ), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (O'' : Type) [CommRing O''] [IsDomain O''] [IsDiscreteValuationRing O''] [Algebra O O'']
      [Module.Finite O O''] [CharZero O''] (P : ℕ) (ξ : Fin P → (PS σ O ⧸ Q →ₐ[O] O''))
      (t : Fin P → PS σ O ⧸ Q) (ω : ℕ), c * (d : ℝ) ^ D ≤ P →
      (∀ π i, ValuationAtLeast (ξ π) (Ideal.Quotient.mk Q (MvPowerSeries.X i)) 1 b) →
      (ω : ℝ) ≤ C * (d : ℝ) ^ (D + 1) * Real.log d →
      ¬ (2 : O'') ^ ω ∣ (Matrix.of fun π j => ξ π (t j)).det →
      ∀ k : ℕ, (k : ℝ) ≤ c' * d / Real.log d ^ D →
        ∃ pr : (Fin P → O'') →ₗ[O] FractionRing O, ∀ u, ∃ z : O,
          pr (fun π => ξ π u) = algebraMap O (FractionRing O) (x u + 2 ^ k * z)

end MarkedProTwoPresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement
def S0 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W'))
    (St : Finset (Ideal (𝓞 (Fx W')))), RealQuadraticChain W W' ∧ AreOddMaximalIdeals W' St ∧ Even (Module.finrank ℚ (Fx W')) ∧
    Even #St ∧ Lc W' (RingHom.id ℤ_[2]) St (r.comp (Subgroup.inclusion h))

def UnramifiedOffSetKernel (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ (∃ m : ℕ, U.index = 2 ^ m) ∧
    ∀ u, TwoAdicTowerPoints.IsOddPlace u → pu W u ∉ St → ∀ g : W, HE.InertAt g.1 u → g ∈ U), U

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) :
    (UnramifiedOffSetKernel W St).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

def LocalDataAtPlaces (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) {a y : ℕ}
    (ν : ℕ) {Φ : Type} [Group Φ] [TopologicalSpace Φ]
    (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → Φ)
    (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W)))) (π : Φ →* W ⧸ UnramifiedOffSetKernel W St)
    (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → W) : Prop :=
  IsPresented 2 Φ x ∅ ∧ MarkedProTwoPresentation.IsModTwoMarking x e q ∧ MarkedProTwoPresentation.LR (AlgebraicClosure (ZMod 2)) e q r I ν ∧
    40 * (y + 1) ≤ ν ∧ a + #St ≤ y + 1 ∧ Continuous π ∧ Function.Surjective π ∧
    (∀ i, π (x i) = (g i : W ⧸ UnramifiedOffSetKernel W St)) ∧ (∀ j, π (r j) = 1) ∧ (∀ i, TwoAdicTraceWeights.IsComplexConjugation₇ (g (MarkedProTwoPresentation.ci i)).1) ∧
    ∀ v, ∃ u, pu W u ∈ St ∧ IsFrobeniusAtValuationSubring W (g (MarkedProTwoPresentation.ph v)).1 u ∧ HE.InertAt (g (MarkedProTwoPresentation.ta v)).1 u

def LA : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))),
  TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')) (St' : Finset (Ideal (𝓞 (Fx W')))),
    RealQuadraticChain W W' ∧ (∀ 𝔮', 𝔮' ∈ St' ↔ ∃ u, u ≠ ⊤ ∧ pu W u ∈ St ∧ pu W' u = 𝔮') ∧ #St' = #St ∧
    ∃ (a y ν : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
      (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → Φ)
      (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.Z2)
      (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.Z2)
      (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W')))) (π : Φ →* W' ⧸ UnramifiedOffSetKernel W' St')
      (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → W'), LocalDataAtPlaces W' St' ν x e q r I π g

def TwoAdicEmbeddingLevelStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl 2)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ) (M : Ideal (𝓞 (Fx W)) → ℕ)
  (Y : ℕ → Finset (Ideal (𝓞 (Fx W)) → Qb)) (C : ℝ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  (∀ 𝔞, M 𝔞 ≠ 0) → (∀ d, 1 ≤ d → EigensystemSetClause W N M d (Y d)) →
  (∀ d : ℕ, 1 ≤ d → ((Y d).card : ℝ) ≤ C * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W))) →
  ∃ C' : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ X ⊆ Y d, ∃ 𝔫 : X → Ideal (𝓞 (Fx W)),
    (∀ x', IsCoprime (𝔫 x') (Ideal.span {(N : 𝓞 (Fx W))})) ∧
    ‖(2 : PadicAlgCl 2)‖ ^ (C' * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W) + 1) * Real.log d) ≤
      ‖j2 (Matrix.of fun (x'' x' : X) => x''.1 (𝔫 x')).det‖

def TwoAdicRepresentationStatement : Prop := ∀ (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (S : Set (ValuationSubring ℚ))
  (r : W' →* GL (Fin 2) ℤ_[2]) (St : Finset (Ideal (𝓞 (Fx W')))) (Ω : Subfield ℂ)
  (abv : AbsoluteValue Ω ℝ) (hΩ : ∀ (τ : HilbertQuasimodularForms.T (Fx W')) (x : Fx W'), ((τ x : ℝ) : ℂ) ∈ Ω),
  HilbertQuasimodularForms.Dat (Fx W') Ω abv → NP W' S r → AreOddMaximalIdeals W' St → Even (Module.finrank ℚ (Fx W')) → Even #St →
  Lc W' (RingHom.id ℤ_[2]) St r →
  (∃ (a y ν : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
      (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → Φ)
      (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.Z2)
      (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.Z2)
      (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W')))) (π : Φ →* W' ⧸ UnramifiedOffSetKernel W' St)
      (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → W'), LocalDataAtPlaces W' St ν x e q r I π g) →
  ∃ (N N₁ : ℕ) (a : 𝓞 (Fx W') → ℤ) (x : Ideal (𝓞 (Fx W')) → Qb), 4 ∣ N ∧ N ≠ 0 ∧ N₁ ≠ 0 ∧
    HilbertQuasimodularForms.HasHeckeRecurrence N a ∧ HilbertQuasimodularForms.HasAdicSeriesApproximation Ω abv N₁ a ∧ (fun ν => ((a ν : ℤ) : ℂ)) = sr W' x 0 ⊤ N ∧ IsMultiplicativeSystem W' N x ∧
    IsRationalFrobeniusTrace W' W' r N x

abbrev WittVectorsCharTwo : Type := WittVector 2 (AlgebraicClosure (ZMod 2))

def WittVectorBaseProperties : Prop := MarkedProTwoPresentation.IsCompleteUnramifiedTwoAdicDVR WittVectorsCharTwo ∧ Nonempty (IsLocalRing.ResidueField WittVectorsCharTwo ≃+* AlgebraicClosure (ZMod 2)) ∧
  ∃ z : ℤ_[2] →+* WittVectorsCharTwo, ∀ (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E],
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra WittVectorsCharTwo O')
      (_ : Module.Finite WittVectorsCharTwo O') (_ : CharZero O') (ι : E →+* FractionRing O'),
      (∀ c : ℤ_[2], ι (algebraMap ℚ_[2] E (c : ℚ_[2])) =
        algebraMap O' (FractionRing O') (algebraMap WittVectorsCharTwo O' (z c))) ∧
      ∀ y : E, ‖(y : PadicAlgCl 2)‖ ≤ 1 ↔ ι y ∈ Set.range (algebraMap O' (FractionRing O'))

def CompactGroupTwoAdicStatement : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] (r : H →* GL (Fin 2) E),
  Continuous r →
  (∀ g, ‖(((r g : Matrix (Fin 2) (Fin 2) E).trace - 2 : E) : PadicAlgCl 2)‖ < 1 ∧
    ‖(((r g : Matrix (Fin 2) (Fin 2) E).det - 1 : E) : PadicAlgCl 2)‖ < 1) →
  ∃ (E' : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : E ≤ E') (_ : FiniteDimensional ℚ_[2] E')
    (h : GL (Fin 2) E'), ∀ g i j,
    ‖(((h : Matrix (Fin 2) (Fin 2) E').map fun z : E' => (z : PadicAlgCl 2)) *
        ((r g : Matrix (Fin 2) (Fin 2) E).map fun z : E => (z : PadicAlgCl 2)) *
        (((h⁻¹ : GL (Fin 2) E') : Matrix (Fin 2) (Fin 2) E').map fun z : E' => (z : PadicAlgCl 2)) - 1)
      i j‖ < 1

def PresentationPointStatement : Prop := MarkedProTwoPresentation.ForallMarkedProTwoPresentation fun O _ _ _ a d s _ _ Φ _ _ x _ _ _ _ χ N ρ =>
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    [Module.Finite O O'] [CharZero O'] (r' : Φ →* GL (Fin 2) O'), MarkedProTwoPresentation.Un r' →
    (∀ f i j, ((r' f : Matrix (Fin 2) (Fin 2) O') - 1) i j ∈ IsLocalRing.maximalIdeal O') →
    (∃ ξ : MarkedProTwoPresentation.R0 O a d s →ₐ[O] O', ∀ f, (ρ f : MarkedProTwoPresentation.M2 (MarkedProTwoPresentation.R0 O a d s)).map ξ = (r' f : Matrix (Fin 2) (Fin 2) O')) ∧
    (MarkedProTwoPresentation.GeneratorMatrixConditions (fun i => algebraMap O' (FractionRing O') (algebraMap O O' (χ i))) N
        (fun i => (r' (x i) : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' (FractionRing O'))) →
      MarkedProTwoPresentation.GeneratorMatrixConditions (fun i => algebraMap O O' (χ i)) N (fun i => (r' (x i) : Matrix (Fin 2) (Fin 2) O')))

def Mx : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → 4 ∣ N →
  (∃ U : Ideal (𝓞 (Fx W)) → MvPolynomial (Ideal (𝓞 (Fx W))) ℤ,
    (∀ 𝔫, ∀ 𝔭 ∈ (U 𝔫).vars, 𝔭.IsMaximal ∧ (N : 𝓞 (Fx W)) ∉ 𝔭) ∧
    (∀ x, IsMultiplicativeSystem W N x → ∀ 𝔫, x 𝔫 = MvPolynomial.aeval x (U 𝔫) ∧
      ‖((x 𝔫 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ 2) ∧
    ∀ t : Ideal (𝓞 (Fx W)) → Qb, (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ‖((t 𝔭 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔭 : ℝ) + 1) →
      IsMultiplicativeSystem W N (fun 𝔫 => MvPolynomial.aeval t (U 𝔫)) ∧
      ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → U 𝔭 = MvPolynomial.X 𝔭) ∧
  ∀ (x : Ideal (𝓞 (Fx W)) → Qb) (a : 𝓞 (Fx W) → ℤ), IsMultiplicativeSystem W N x → (∀ 𝔫, ∃ z : ℤ, x 𝔫 = z) →
    (fun ν => ((a ν : ℤ) : ℂ)) = sr W x 0 ⊤ N → HilbertQuasimodularForms.HasHeckeRecurrence N a

def ComplexSubfieldLevelStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (Ω : Subfield ℂ)
  (abv : AbsoluteValue Ω ℝ) (N : ℕ) (M : Ideal (𝓞 (Fx W)) → ℕ) (d : ℕ)
  (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)), HilbertQuasimodularForms.Dat (Fx W) Ω abv → N ≠ 0 → 4 ∣ N → (∀ 𝔞, M 𝔞 ≠ 0) → EigensystemSetClause W N M d Y →
  ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ → ∀ n ∈ ({1, N} : Finset ℕ),
    ∃ (m : ℕ) (A : Fin m → 𝓞 (Fx W) → ℤ) (v : Fin m → Y → Qb),
      (∀ i, HilbertQuasimodularForms.BoundedQuasimodularSeries Ω abv (M 𝔞) (fun _ => ((2 + 2 * d : ℕ) : ℤ)) (fun ν => ((A i ν : ℤ) : Ω)) ∧
        ∀ ν, A i ν ≠ 0 → (n : 𝓞 (Fx W)) ∣ ν - 1) ∧
      ∀ (x : Y) (ν : 𝓞 (Fx W)), ((HilbertQuasimodularForms.IntegerNormOfAlgebraicInteger ν : ℤ) : ℂ) ^ d * sr W x.1 0 𝔞 n ν =
        ∑ i, ((A i ν : ℤ) : ℂ) * ((v i x : Qb) : ℂ)

end RealQuadraticModularity
end G
end PadicSections
