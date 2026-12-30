import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
def HomClassModule : Submodule ℤ_[p] (P → ℤ_[p]) := Submodule.span _ {E | Continuous E ∧ ∀ a b, E (a * b) = E a + E b}
def QuotientIsFreeProP (N : Subgroup P) : Prop := N.Normal ∧ IsClosed (N : Set P) ∧ ProPQuotientKernel p ⊤ ≤ N ∧ ∃ (n : ℕ) (x : Fin n → P), ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ α, ∃! t : P →* G, IsLocallyConstant t ∧ N ≤ t.ker ∧ t ∘ x = α
def OuterActionOrderPrimeToP (A : Subgroup (MulAut P)) : Prop := (∀ e ∈ A, Continuous e) ∧ ∀ B : Subgroup A, (∀ e, e ∈ B ↔ ∃ u, ∀ y, e.1 y * (u * y * u⁻¹)⁻¹ ∈ ProPQuotientKernel p ⊤) → ¬ p ∣ B.index
variable {p}
def CupProductVanishes (E E' : P → ℤ_[p]) : Prop := ∃ f : P → ℤ_[p], Continuous f ∧ ∀ a b, f (a * b) = f a + f b + E a * E' b
def IsSaturatedIsotropic (Λ : Submodule ℤ_[p] (P → ℤ_[p])) : Prop := Λ ≤ HomClassModule p ∧ ∀ E, ((p : ℤ_[p]) • E ∈ Λ → E ∈ Λ) ∧ (E ∈ Λ → ∀ E' ∈ Λ, CupProductVanishes E E')
def IsClassesKilling (N : Subgroup P) (Λ : Submodule ℤ_[p] (P → ℤ_[p])) : Prop := ∀ E, E ∈ Λ ↔ E ∈ HomClassModule p ∧ ∀ d ∈ N, E d = 0
def Lw (V : Subgroup P) (n : ℕ) : Subgroup P := (⨅ (f : V →* Multiplicative (ZMod n)) (_ : IsLocallyConstant f), f.ker).map V.subtype
end
def ForallSurfaceGroupGenerators (R : ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] (g : ℕ), (_ _ : Fin g → P) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] g (a b : Fin g → P), p ≠ 2 → IsProPSurfaceGroup p a b → R p P g a b
def ClassesAndPairing : Prop := ForallSurfaceGroupGenerators fun p _ _ _ _ _ a b => (∀ α β, ∃! E, E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) ∧ ∀ E ∈ HomClassModule p, ∀ E' ∈ HomClassModule p, CupProductVanishes E E' ↔ ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i)) = 0
def ComplementsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] (A : ℕ → Subgroup E), (∀ j, (A j).Normal ∧ A (j + 1) ≤ A j ∧ ∃ e, (A j).relIndex (A 0) = p ^ e) → ¬ p ∣ (A 0).index →
  (∀ x : ℕ → E, (∀ j, (x j)⁻¹ * x (j + 1) ∈ A j) → ∃! y, ∀ j, (x j)⁻¹ * y ∈ A j) → ∃ H : Subgroup E, (A 0).IsComplement' H
def AutomorphismSubgroupCondition (p : ℕ) [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] (A : Subgroup (MulAut P)) : Prop := ∀ (N₀ : Subgroup P) (Λ₀ Λ : Submodule ℤ_[p] (P → ℤ_[p])), QuotientIsFreeProP p N₀ → IsClassesKilling N₀ Λ₀ → Λ₀ ≤ Λ → IsSaturatedIsotropic Λ →
  (∀ e ∈ A, (∀ d ∈ N₀, e d ∈ N₀) ∧ ∀ E ∈ Λ, E ∘ e ∈ Λ) → ∃ N ≤ N₀, QuotientIsFreeProP p N ∧ IsClassesKilling N Λ ∧ ∀ e ∈ A, ∀ d ∈ N, e d ∈ N
def G1 : Prop := ForallSurfaceGroupGenerators fun p _ P _ _ _ _ _ => ProPQuotientKernel p (⊤ : Subgroup P) = ⊥ → ∀ A : Subgroup (MulAut P), (∀ e ∈ A, Continuous e) → ¬ p ∣ Nat.card A → AutomorphismSubgroupCondition p A
def GG : Prop := ForallSurfaceGroupGenerators fun p _ P _ _ _ _ _ => ∀ A : Subgroup (MulAut P), OuterActionOrderPrimeToP p A → AutomorphismSubgroupCondition p A
def NormsInFreeQuotient : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (U : OpenSubgroup P) (N : Subgroup P), N ≤ U → QuotientIsFreeProP p (N.subgroupOf U) →
  EveryKillingClassIsNorm p N U ∧ ∀ V : OpenSubgroup P, (V.toSubgroup ⊔ N = U → QuotientIsFreeProP p (N.subgroupOf V)) ∧ (N ≤ V → V ≤ U → ∀ f : V.toSubgroup →* Multiplicative (ZMod p), IsLocallyConstant f → N.subgroupOf V ≤ f.ker →
    ∃ e : V.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (f d).toAdd)
def StableComplementExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (T Γ : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T] [Group Γ] (ρ : Γ →* Module.End ℤ_[p] T) (ω : LinearMap.BilinForm ℤ_[p] T) (Z : Submodule ℤ_[p] T),
  p ≠ 2 → ¬ p ∣ ρ.ker.index → ω.IsAlt → Function.Bijective ω → (∀ γ x y, ω (ρ γ x) (ρ γ y) = ω x y) → (∀ x, ((p : ℤ_[p]) • x ∈ Z → x ∈ Z) ∧ (x ∈ Z → (∀ γ, ρ γ x ∈ Z) ∧ ∀ y ∈ Z, ω x y = 0)) →
  Module.finrank ℤ_[p] T ≤ 2 * Module.finrank ℤ_[p] Z → ∃ L, IsCompl Z L ∧ ∀ x ∈ L, (∀ γ, ρ γ x ∈ L) ∧ ∀ y ∈ L, ω x y = 0
def O2 : Prop := CurvesPositiveChar.ForallCurveWithReductionData fun p _ _ F k _ _ _ _ v D L x _ Y d r K => ∀ (σ : F ≃ₐ[Qb p] F) (γ : Y.F ≃ₐ[k] Y.F) (l m : ℕ) (U : Set Y.F) (I : Set (F ≃ₐ[L] F)) y, σ x = x → (∀ a, v (σ a) = v a) → (∀ a ∈ L, σ a ∈ L ∧ (σ ^ l) a = a ∧ (v a ≤ 1 → γ (r a) = r (σ a))) →
  (∀ f, CurvesPositiveChar.DividesOrders L p f → ∃ z, z ^ p = f) → U = CurvesPositiveChar.TraceZeroRegularForms K γ l → (∀ a, d a ∈ U → d a = 0) → U ⊆ Submodule.span k {w | ∃ f, CurvesPositiveChar.IsNormZeroClass L σ l f ∧ w = r (D f / f)} → I = {δ | ∀ a, v a ≤ 1 → v (δ a - a) < 1} →
  CurvesPositiveChar.DividesOrders L (p ^ (m + 1)) (y ^ p ^ (m + 1)) → ∏ j ∈ Finset.range l, (σ ^ j) y ∈ L → (∀ δ ∈ I, δ (y ^ p) = y ^ p) → ∃ z, CurvesPositiveChar.IsNormZeroClass L σ l (z ^ p) ∧ ∀ δ ∈ I, δ (y / z) = y / z
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {k : Type} [Field k] (ρ : Qb p → k) (ζ : Qb p) (K : Subgroup X.P) (N₁ : Subfield X.T.KK) (V : Subgroup X.P) (Λ : Submodule ℤ_[p] (V → ℤ_[p]))
def IsFormOfClassModP (E : V → ℤ_[p]) (ξ : X.T.KK) : Prop := ∃ y ≠ 0, (∀ d : V, X.T.af d y = ζ ^ (E d).appr 1 • y) ∧ ξ = p * X.D y / y
def LatticeFormSet : Set X.T.KK := {ξ | ∃ E ∈ Λ, IsFormOfClassModP X ζ V E ξ}
def IsTameInertialActing (θ : RingAut X.T.KK) (c : MulAut X.P) : Prop := (∃ N, N₁ ≤ N ∧ X.IsModelOverPadicField N ∧ X.ActsWithOrderPrimeToP N θ c) ∧ θ (algebraMap _ _ ζ) = algebraMap _ _ ζ ∧ ∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1
def IsLogarithmicClassLattice : Prop := IsSaturatedIsotropic Λ ∧ ∀ E ∈ Λ, (∀ (g : X.P) E', (∀ d d' : V, d'.1 = g * d * g⁻¹ → E' d = E d') → E' ∈ Λ) ∧ (∀ θ c, IsTameInertialActing X ζ N₁ θ c → ∀ d d' : V, d'.1 = c d → E d' = E d) ∧
  ((∀ d : V, d.1 ∈ X.TowerInertiaSet X.v → d.1 ∈ K → (p : ℤ_[p]) ∣ E d) ∨ (∃ ξ, IsFormOfClassModP X ζ V E ξ ∧ X.v ξ < 1) → ∀ d, (p : ℤ_[p]) ∣ E d)
def HoldsOnReduction (R : ∀ Y : CurvesPositiveChar.Fn k, Derivation k Y.F Y.F → (X.T.KK → Y.F) → AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F → Prop) : Prop := ∀ (Y : CurvesPositiveChar.Fn k) d r K, CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af V) ρ d r → CurvesPositiveChar.IsDivisorOfDualForm d K → R Y d r K
def FormsEmbedSpecialFibre : Prop := HoldsOnReduction X ρ V fun Y d r K => ∃ M : AddSubgroup Y.F, M = r '' LatticeFormSet X ζ V Λ ∧ CurvesPositiveChar.FormGroupEmbedsCurve d K M
def ResidueConstantsCondition : Prop := K.Normal ∧ IsClosed (K : Set X.P) ∧ ProPQuotientKernel p ⊤ ≤ K ∧ ∃ N, X.IsModelOverPadicField N
def NormZeroClasses (s : X.P) (l : ℕ) : Set (V → ℤ_[p]) := {E ∈ HomClassModule p | ∀ z : ℕ → V, (∀ j, (z (j + 1)).1 = s * z j * s⁻¹) → ∑ j ∈ Finset.range l, E (z j) = 0}
end
def ForallTowerWithNormalLayer (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), Qb p → OpenNormalSubgroup X.P → Prop) : Prop := T1.ForallSurfaceTower fun p _ X => ∀ ζ (V : OpenNormalSubgroup X.P), IsPrimitiveRoot ζ p → ¬ p ∣ V.toSubgroup.index → R p X ζ V
def ForallTowerResidueData (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (k : Type) [Field k], (Qb p → k) → Qb p → OpenNormalSubgroup X.P → Prop) : Prop := ForallTowerWithNormalLayer fun p _ X ζ V => ∀ (k : Type) [Field k] ρ, CurvesPositiveChar.IsConstantResidueMap ρ → R p X k ρ ζ V
def PadicModelStatement : Prop := T1.ForallSurfaceTower fun p _ X => ∀ N₀ (B : Finset X.T.KK), X.IsModelOverPadicField N₀ → (∀ a ∈ B, a ∈ fx (Qb p) X.T.af ⊤) → ∃ N, X.IsModelOverPadicField N ∧ N₀ ≤ N ∧ ∀ a ∈ B, a ∈ N
def LayerLevelsStatement : Prop := T1.ForallSurfaceTower fun p _ X => ∀ (O : OpenSubgroup X.P) (n : ℕ) L, n ≠ 0 → L = fx (Qb p) X.T.af O → IsOpen (Lw O.toSubgroup n : Set X.P) ∧ (Lw O.toSubgroup n).relIndex O = n ^ (2 * (O.toSubgroup.index * (X.g - 1) + 1)) ∧
  (∃ d ∈ O, ∀ i, d ^ i ∈ Lw O.toSubgroup n ↔ n ∣ i) ∧ (∀ f, CurvesPositiveChar.DividesOrders L n f ↔ f ≠ 0 ∧ f ∈ L ∧ ∃ y, y ^ n = f) ∧ fx (Qb p) X.T.af (Lw O.toSubgroup n) = adjoin (Qb p) {y | CurvesPositiveChar.DividesOrders L n (y ^ n)} ∧ ∀ O' ≤ O, relfinrank L (fx _ X.T.af O') = O'.toSubgroup.relIndex O
def LayersOverTameLayer : Prop := ForallTowerWithNormalLayer fun p _ X _ V => X.TowerInertiaSet X.v ⊆ V ∧ ∀ O : Subgroup X.P, V.toSubgroup ≤ O → Gd X.v X.D (fx _ X.T.af O) X.x ∧ CurvesPositiveChar.MapsFixNoPoint X.v (fx (Qb p) X.T.af O) (fx _ X.T.af V)
def IZ : Prop := ForallTowerWithNormalLayer fun p _ X ζ V => ∀ E ∈ HomClassModule (P := V.toSubgroup) p, (∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) → (∀ N₁ θ c, IsTameInertialActing X ζ N₁ θ c → ∀ d d' : V.toSubgroup, d'.1 = c d → E d' = E d) ∧ ∀ N, X.IsModelOverPadicField N → ∀ E' ∈ HomClassModule p, (∀ d, d.1 ∈ X.TowerInertiaSet X.v → E' d = 0) → CupProductVanishes E E'
def O3 : Prop := ForallTowerResidueData fun p _ X k _ ρ ζ V => ∀ (H : Subgroup X.P) (s : X.P) (l : ℕ), V.toSubgroup ≤ H → l.Prime → s ∈ X.DecompositionSet₂ X.v → s ∈ Subgroup.normalizer (H : Set X.P) → s ∉ H → s ^ l ∈ H → HoldsOnReduction X ρ H fun Y d r K => ∀ γ : Y.F ≃ₐ[k] Y.F,
  (∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) → (∀ a, d a ∈ CurvesPositiveChar.TraceZeroRegularForms K γ l → d a = 0) → l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) = (l - 1) * (H.index * (X.g - 1)) →
  ∀ T Z : Submodule ℤ_[p] (H → ℤ_[p]), T = NormZeroClasses X H s l → (∀ E, E ∈ Z ↔ E ∈ T ∧ ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) →
    Module.finrank ℤ_[p] T ≤ 2 * Module.finrank ℤ_[p] Z ∧ r '' LatticeFormSet X ζ H T ⊆ CurvesPositiveChar.TraceZeroRegularForms K γ l ∩ CurvesPositiveChar.RegularLogarithmicForms d K ∧ CurvesPositiveChar.TraceZeroRegularForms K γ l ⊆ Submodule.span k (r '' LatticeFormSet X ζ H T) ∧
    ∀ E ∈ T, (∀ d, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ∣ E d) ∨ (∃ ξ, IsFormOfClassModP X ζ H E ξ ∧ X.v ξ < 1) → ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d
def RestrictionOfForms : Prop := ForallTowerWithNormalLayer fun p _ X ζ V => ∀ K N₁ (U : OpenNormalSubgroup X.P) (h : V.toSubgroup ≤ U.toSubgroup) Λ, IsLogarithmicClassLattice X ζ K N₁ U.toSubgroup Λ → IsLogarithmicClassLattice X ζ K N₁ V.toSubgroup (Λ.map (LinearMap.funLeft ℤ_[p] _ (Subgroup.inclusion h)))
def NextLayerLatticeEmbeds : Prop := ForallTowerResidueData fun _ _ X _ _ ρ ζ U => U.toSubgroup ≠ ⊤ → ∀ᶠ l : ℕ in atTop, l.Prime → ∀ K N₁ Λ₀ V (h : V ≤ U.toSubgroup), ResidueConstantsCondition X K → IsLogarithmicClassLattice X ζ K N₁ U.toSubgroup Λ₀ → V = Lw U.toSubgroup l → ∃ Λ, IsLogarithmicClassLattice X ζ K N₁ V Λ ∧ FormsEmbedSpecialFibre X ρ ζ V Λ ∧ ∀ E ∈ Λ₀, E ∘ Subgroup.inclusion h ∈ Λ
def FramesStatement : Prop := ForallTowerWithNormalLayer fun p _ X ζ V => ∀ K N₁ (U N₀ : Subgroup X.P) (h : V.toSubgroup ≤ U) Λ₀ Λ θ c, ResidueConstantsCondition X K → N₀ ≤ U → QuotientIsFreeProP p (N₀.subgroupOf U) → IsClassesKilling (N₀.subgroupOf U) Λ₀ → IsLogarithmicClassLattice X ζ K N₁ V.toSubgroup Λ → (∀ E ∈ Λ₀, E ∘ Subgroup.inclusion h ∈ Λ) → IsTameInertialActing X ζ N₁ θ c →
  (∀ d ∈ N₀, c d ∈ N₀) → ∃ N ≤ N₀ ⊓ V.toSubgroup, (N.subgroupOf U).Normal ∧ (∀ d ∈ N, c d ∈ N) ∧ QuotientIsFreeProP p (N.subgroupOf V.toSubgroup) ∧ IsClassesKilling (N.subgroupOf V.toSubgroup) Λ ∧ SetSubgroupPairCondition (X.TowerInertiaSet X.v ∩ K) N V.toSubgroup
def NewBaseStatement : Prop := T1.ForallSurfaceTower fun p _ X => ∀ ζ (k : Type) [Field k] (ρ : Qb p → k) N₁, IsPrimitiveRoot ζ p → CurvesPositiveChar.IsConstantResidueMap ρ → X.IsModelOverPadicField N₁ → ∃ (V : OpenNormalSubgroup X.P) (X' : Fr p) (i : X'.P ≃ₜ* V.toSubgroup) (ι : X'.T.KK ≃ₐ[Qb p] X.T.KK) (Λ : _), ¬ p ∣ V.toSubgroup.index ∧
  (∀ a, (∀ d, ι (X'.T.af d a) = X.T.af (i d) (ι a)) ∧ X'.v a = X.v (ι a) ∧ ι (X'.D a) = X.D (ι a)) ∧ ι X'.x = X.x ∧ X'.g = V.toSubgroup.index * (X.g - 1) + 1 ∧ (∃ N, X'.IsModelOverPadicField N ∧ ∀ a, ι a ∈ N₁ → a ∈ N) ∧
  IsLogarithmicClassLattice X' ζ (((ProPQuotientKernel p ⊤).subgroupOf V.toSubgroup).comap i.toMonoidHom) (N₁.comap ι.toRingEquiv.toRingHom) ⊤ Λ ∧ FormsEmbedSpecialFibre X' ρ ζ ⊤ Λ
def OfX : Prop := (ClassesAndPairing → ComplementsStatement → G1 ∧ (ProPQuotientCocyclesPass → G1 → GG)) ∧ (CurvesPositiveChar.ReductionBasicStatement → CurvesPositiveChar.ReductionExists → CurvesPositiveChar.HS → CurvesPositiveChar.OperatorOnForms → CurvesPositiveChar.ReductionPointsAndForms → CurvesPositiveChar.UnramifiedCoveringsAreGood → CurvesPositiveChar.DeckGroupsReduce → CurvesPositiveChar.LogarithmicFormsIndependent → CurvesPositiveChar.N1 → O2) ∧ (Z.TowerLayersStatement → PadicModelStatement ∧ LayerLevelsStatement ∧ (LayerLevelsStatement → CurvesPositiveChar.U0 → CurvesPositiveChar.UnramifiedCoveringsAreGood → LayersOverTameLayer ∧ InertiaProPTameLayersGood ∧ (ClassesAndPairing → B.ST → PadicModelStatement → LayersOverTameLayer → IZ))) ∧
  (Z.TowerLayersStatement → LayerLevelsStatement → LayersOverTameLayer → ClassesAndPairing → CurvesPositiveChar.ReductionBasicStatement → CurvesPositiveChar.ReductionExists → CurvesPositiveChar.HS → CurvesPositiveChar.RiemannRochWithForms → CurvesPositiveChar.ReductionDivisorsAndGenus → CurvesPositiveChar.DeckGroupsReduce → RestrictionOfForms ∧ (CurvesPositiveChar.NewOrdinaryPart → O2 → O3) ∧ (B.ST → CurvesPositiveChar.LevelCoveringReduces → CurvesPositiveChar.NewOrdinaryPartEmbeds → CurvesPositiveChar.OrdinaryRootCyclicCovering → CurvesPositiveChar.N1 → CurvesPositiveChar.ReductionPointsAndForms → StableComplementExists → IZ → O3 → RestrictionOfForms → InertiaProPTameLayersGood → NextLayerLatticeEmbeds)) ∧ (LayersOverTameLayer → InertiaProPTameLayersGood → GG → NormsInFreeQuotient → FramesStatement) ∧ (Z.TowerLayersStatement → LayerLevelsStatement → LayersOverTameLayer → NextLayerLatticeEmbeds → NewBaseStatement)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
