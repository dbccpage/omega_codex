import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (ρ : Qb p → k)
def IsConstantResidueMap : Prop := (∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ρ (a + b) = ρ a + ρ b ∧ ρ (a * b) = ρ a * ρ b ∧ (ρ a = 0 ↔ ‖a‖ < 1)) ∧ ∀ z, ∃ a, ‖a‖ ≤ 1 ∧ ρ a = z
def IsResidueFieldOf (d : Derivation k E E) (r : F → E) : Prop := (∀ a ∈ L, ∀ b ∈ L, v a ≤ 1 → v b ≤ 1 → r (a + b) = r a + r b ∧ r (a * b) = r a * r b ∧ (r a = 0 ↔ v a < 1) ∧ d (r a) = r (D a)) ∧
  (∀ c, ‖c‖ ≤ 1 → r (algebraMap _ F c) = algebraMap k E (ρ c)) ∧ ∀ z, ∃ a ∈ L, v a ≤ 1 ∧ r a = z
def ValuationLiesOverPlace (r : F → E) (W : ValuationSubring F) (V : Place k E) : Prop := IsSpecialFibrePoint₂ p v W ∧ ∀ a ∈ L, v a ≤ 1 → (a ∈ W ↔ r a ∈ V.1)
def DividesOrders (n : ℕ) (f : F) : Prop := f ≠ 0 ∧ ∃ h : f ∈ L, DivisorDivisibleBy (Qb p) n (⟨f, h⟩ : L)
def MapsFixNoPoint (L' : IntermediateField (Qb p) F) : Prop := L ≤ L' ∧ ∀ σ : F ≃ₐ[L] F, (∀ a ∈ L', σ a ∈ L' ∧ v (σ a) = v a) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → (∀ a ∈ L', σ a ∈ W ↔ a ∈ W) → ∀ a ∈ L', σ a = a
end
def ForallCurveWithGoodReduction (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → F → Prop) : Prop :=
  F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ g x, IsFunctionFieldOfGenus (Qb p) L g → IsGalois L F → D x = 1 → Gd v D L x → R p g F v D L x
def ForallCurveWithReductionData (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (F k : Type) [Field F] [Algebra (Qb p) F] [Field k] [IsAlgClosed k], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → F → (Qb p → k) →
    ∀ Y : Fn k, Derivation k Y.F Y.F → (F → Y.F) → Dv k Y.F → Prop) : Prop :=
  ForallCurveWithGoodReduction fun p _ g F _ _ v D L x => ∀ (k : Type) [Field k] [IsAlgClosed k] ρ (Y : Fn k) d r K, IsConstantResidueMap ρ → IsResidueFieldOf v D L ρ d r → IsDivisorOfDualForm d K → R p g F k v D L x ρ Y d r K
def ReductionBasicStatement : Prop := ∀ (p : ℕ) [Fact p.Prime], (∃ (k : Type) (_ : Field k) (ρ : Qb p → k), IsConstantResidueMap ρ) ∧ ∀ (k : Type) [Field k] (ρ : Qb p → k), IsConstantResidueMap ρ → IsAlgClosed k ∧ CharP k p ∧ ConstantFieldCondition p k
def ReductionExists : Prop := F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ g x, IsFunctionFieldOfGenus (Qb p) L g → D x = 1 → CurveTowers.F.IsSmoothWithCoordinate v D L x → ∀ (k : Type) [Field k] (ρ : Qb p → k), IsConstantResidueMap ρ → ∃ (Y : Fn k) (d : _) (r : F → Y.F), IsResidueFieldOf v D L ρ d r
def D0 : Prop := ForallCurveWithGoodReduction fun p _ _ F _ _ v D L x => (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ W, IsSpecialFibrePoint₂ p v W ∧ PlaceLiesInResidueDisc L x W V) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → ∀ s₀, IsParameterAt L W s₀ → ∃ (A : Subring F) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set F) = ModelLocalRing L x W ∧ v (s - s₀) < 1 ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c : Qb p, a.1 = algebraMap (Qb p) F c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap (Qb p) F c) < 1) ∧
  (∀ a ∈ L, v a ≤ 1 → (∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) → a ∈ A) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap (Qb p) F c) < 1 → IsParameterAt L V (s - algebraMap (Qb p) F c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap (Qb p) F b) < 1 ∧
    (a.1 - algebraMap (Qb p) F b) / (s.1 - algebraMap (Qb p) F c) ∈ A
def ReductionPointsAndForms : Prop := ForallCurveWithReductionData fun p _ _ _ k _ _ _ _ v D L _ _ Y _ r K => (∀ W, IsSpecialFibrePoint₂ p v W → ∃ V : Place k Y.F, ValuationLiesOverPlace v L r W V) ∧ (∀ V : Place k Y.F, ∃ W, ValuationLiesOverPlace v L r W V) ∧ ∀ ξ ∈ L, ReducesToRegularForm v D L ξ ↔ v ξ ≤ 1 ∧ r ξ ∈ LL K
def ReductionDivisorsAndGenus : Prop := ForallCurveWithReductionData fun p _ g _ k _ _ _ _ v _ L x _ Y _ r _ => IsRiemannGenus k Y.F g ∧ ∃ s : Place (Qb p) L → Place k Y.F, (∀ U W V, V.comap (algebraMap L _) = U.1 → IsPlaceTrivialOnConstants (Qb p) V → IsSpecialFibrePoint₂ p v W → (PlaceLiesInResidueDisc L x W V ↔ ValuationLiesOverPlace v L r W (s U))) ∧ ∀ A : Dv (Qb p) L,
  (∀ f : L, v f = 1 → (∀ U, A U = ord U f) → ∀ V, A.mapDomain s V = ord V (r f)) ∧ (2 * (g : ℤ) - 1 ≤ deg A → ∀ h ∈ LL (A.mapDomain s), ∃ f ∈ LL A, v f.1 ≤ 1 ∧ r f = h)
def ForallUnramifiedInertiaFreeCovering (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → (_ _ : IntermediateField (Qb p) F) → F → Prop) : Prop :=
  ForallCurveWithGoodReduction fun p _ g F _ _ v D L x => ∀ (L' : IntermediateField (Qb p) F) (g' : ℕ), L ≤ L' → IsFunctionFieldOfGenus (Qb p) L' g' → (g' : ℤ) - 1 = relfinrank L L' * (g - 1) →
    (∀ σ : F ≃ₐ[L] F, (∀ a ∈ L', σ a ∈ L') ∧ ((∀ a ∈ L', v a ≤ 1 → v (σ a - a) < 1) → ∀ a ∈ L', σ a = a)) → R p F v D L L' x
def U0 : Prop := ForallCurveWithGoodReduction fun p _ _ F _ _ v _ L _ => ∀ (σ : F ≃ₐ[L] F) (S : Subfield F) n, L.toSubfield ≤ S → ¬ p ∣ n → (∀ a ∈ S, σ a ∈ S ∧ (σ ^ n) a = a ∧ (v a ≤ 1 → v (σ a - a) < 1)) → ∀ a ∈ S, σ a = a
def U1 : Prop := ForallUnramifiedInertiaFreeCovering fun p _ F _ _ v D L L' x => CurveTowers.F.IsSmoothWithCoordinate v D L' x ∧ ∀ U : Submodule (Qb p) F, U ≤ L'.toSubmodule → Module.Finite (Qb p) U → ∃ b : Fin (Module.finrank (Qb p) U) → U, ∀ i,
  (∀ σ : F ≃ₐ[L] F, v (σ (b i)) ≤ 1) ∧ ∀ c : _ → Qb p, ∃ σ : F ≃ₐ[L] F, ‖c i‖ ≤ v (σ (∑ j, c j • (b j).1))
def U2 : Prop := ForallUnramifiedInertiaFreeCovering fun p _ F _ _ v _ L L' x => (∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → IsParameterAt L' W s) ∧ ∀ y, y = x ∨ y = x⁻¹ → ∀ h ∈ L', (∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → h ∈ W) →
  ∃ a ∈ ModelChart L' y, v (a - h) < 1 ∧ ∀ σ : F ≃ₐ[L] F, (∀ b ∈ L', v (σ b) = v b) ∨ v (σ a) < 1
def U3 : Prop := ForallUnramifiedInertiaFreeCovering fun _ _ F _ _ v _ L L' _ => ∀ (σ : F ≃ₐ[L] F), ∀ b ∈ L', v (σ b) = v b
def UnramifiedCoveringsAreGood : Prop := ForallUnramifiedInertiaFreeCovering fun _ _ _ _ _ v D L L' x => Gd v D L' x ∧ MapsFixNoPoint v L L'
def DeckGroupsReduce : Prop := ForallCurveWithReductionData fun p _ _ F k _ _ _ _ v D L x ρ Y d r _ => ∀ (L' : IntermediateField (Qb p) F) (T : Fn k) d' (r' : F → T.F) K' g', IsFunctionFieldOfGenus (Qb p) L' g' → Gd v D L' x → MapsFixNoPoint v L L' → IsResidueFieldOf v D L' ρ d' r' → IsDivisorOfDualForm d' K' →
  ∃ (ψ : Y.F →ₐ[k] T.F) (γ : (F ≃ₐ[L] F) →* T.F ≃ₐ[k] T.F), (∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' a) ∧ DerivationExtends (d := d) ψ d' K' ∧ IsGaloisCovering ψ ∧ (∀ δ, δ ∈ γ.range ↔ ∀ a, δ (ψ a) = ψ a) ∧
    ∀ σ, Fr (γ σ) ∧ (γ σ = 1 ↔ ∀ a ∈ L', σ a = a) ∧ ∀ a ∈ L', v a ≤ 1 → γ σ (r' a) = r' (σ a)
def LevelCoveringReduces : Prop := ForallCurveWithReductionData fun p _ g F k _ _ _ _ v D L x ρ Y _ r _ => ∀ (n : ℕ) (L' : IntermediateField (Qb p) F), ¬ p ∣ n → L' = adjoin _ {y | DividesOrders L n (y ^ n)} → relfinrank L L' = n ^ (2 * g) → Gd v D L' x ∧ MapsFixNoPoint v L L' ∧
  ∀ (T : Fn k) d' (r' : F → T.F) (ψ : Y.F →ₐ[k] T.F), IsResidueFieldOf v D L' ρ d' r' → (∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' a) → CoveringFullnessCondition ψ n
def OfS : Prop := (ReductionBasicStatement → ReductionExists ∧ ReductionPointsAndForms ∧ (ReductionPointsAndForms → DeckGroupsReduce)) ∧ (ReductionBasicStatement → HS → RiemannRochWithForms → D0 → ReductionPointsAndForms → ReductionDivisorsAndGenus) ∧ (ReductionBasicStatement → ReductionExists → HS → RiemannRochWithForms → CurvePullbackStatement → ReductionDivisorsAndGenus → U1 → U2 ∧ (U2 → U3 ∧ (U3 → UnramifiedCoveringsAreGood))) ∧ (ReductionBasicStatement → ReductionExists → HS → ReductionDivisorsAndGenus → U0 → UnramifiedCoveringsAreGood → DeckGroupsReduce → TorsionRank → LevelCoveringReduces)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
