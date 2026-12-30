import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
section
variable (p : ℕ) [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] (c : MulAut P)
def HasOrderPrimeToP : Prop := Continuous c ∧ ∀ U : OpenSubgroup P, ∃ m, ¬ p ∣ m ∧ ∀ y, (c ^ m) y * y⁻¹ ∈ U
variable {p}
def StabilisesSubgroupJointly (S H : Subgroup P) : Prop := ∀ d ∈ H, c d ∈ H ∧ ∀ s ∈ S, s * d * s⁻¹ ∈ H
variable (p)
def IsTameStep (S O : Subgroup P) : Prop := HasOrderPrimeToP p c ∧ StabilisesSubgroupJointly c ⊥ S ∧ StabilisesSubgroupJointly c S O ∧ O ≤ S ∧ ¬ p ∣ O.relIndex S
variable {p}
def IsStableClassLattice (S : Subgroup P) {O : Subgroup P} (Λ : Submodule ℤ_[p] (O → ℤ_[p])) : Prop := ∀ E ∈ Λ, Continuous E ∧ (∀ a b, E (a * b) = E a + E b) ∧ ∀ k : O → O, ((∀ y, (k y).1 = c y) ∨ ∃ s ∈ S, ∀ y, (k y).1 = s * y * s⁻¹) → E ∘ k ∈ Λ
def IsInjectiveModPOn (J : Set P) {O : Subgroup P} (Λ : Submodule ℤ_[p] (O → ℤ_[p])) : Prop := ∀ E ∈ Λ, (∀ d : O, d.1 ∈ J → (p : ℤ_[p]) ∣ E d) → ∃ E' ∈ Λ, E = p • E'
variable (p)
def IsFreeQuotient (N O : Subgroup P) : Prop := IsClosed (N : Set P) ∧ ProPQuotientKernel p O ≤ N ∧ N ≤ O ∧ StabilisesSubgroupJointly 1 O N ∧ EveryKillingClassIsNorm p N O ∧ ∀ V ≤ O, ∀ f : V →* Multiplicative (ZMod p), IsOpen (V : Set P) → N ≤ V → Continuous f → (∀ d : V, d.1 ∈ N → f d = 1) →
  ∃ e : V →* Multiplicative ℤ_[p], ClassKillsSubgroup N e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (f d).toAdd
def IsInertiaFrame (J : Set P) (S O N : Subgroup P) : Prop := IsTameStep p c S O ∧ StabilisesSubgroupJointly c S N ∧ IsFreeQuotient p N O ∧ SetSubgroupPairCondition J S ⊤ ∧ SetSubgroupPairCondition J N O
variable {p} (τ : P →* Multiplicative ℤ_[p]) (I : Set P) (z : P)
def IsCellAtLevel (n k : ℕ) (O N : Subgroup P) : Prop := IsTameStep p c (LevelSubgroupAt τ k) O ∧ StabilisesSubgroupJointly c (LevelSubgroupAt τ k) N ∧ IsFreeQuotient p N O ∧ N ≤ τ.ker ∧ SetSubgroupPairCondition I N (O ⊓ τ.ker) ∧ τ z = 1 ∧
  (∀ f : P → ZMod p, ContinuousOn f ↑(O ⊓ τ.ker) → (∀ a ∈ O ⊓ τ.ker, (a ∈ N → f a = 0) ∧ f (z * a * z⁻¹) = f a ∧ ∀ b ∈ O ⊓ τ.ker, f (a * b) = f a + f b) → ∀ a ∈ O ⊓ τ.ker, f a = 0) ∧
  ∃ b ∈ O ⊓ τ.ker, ∀ (i : ℕ), ∀ r ∈ τ.ker, (∀ e : O →* Multiplicative ℤ_[p], ClassKillsSubgroup N e → ∀ d : O, d.1 = r * (c ^ i) b * r⁻¹ * b⁻¹ → (p : ℤ_[p]) ∣ (e d).toAdd) → n ∣ i
def HasCyclotomicKilledTower (n k : ℕ) (O N S : Subgroup P) : Prop := N ≤ S ∧ StabilisesSubgroupJointly c (LevelSubgroupAt τ k) (S ⊓ O) ∧ S ⊔ O = LevelSubgroupAt τ k ∧ SetSubgroupPairCondition ↑(O ⊓ τ.ker) (S ⊓ O) O ∧ ∃ g ∈ I, g ∈ O ⊓ τ.ker ∧ IsTameStep p (MulAut.conj g * c) S (S ⊓ O) ∧
  ∃ (σ : S →* Multiplicative ℤ_[p]) (t : S) (e : _) (κ : S →* S), (∀ d, (τ d.1).toAdd = p ^ k * (σ d).toAdd ∧ (κ d).1 = g * c d * g⁻¹) ∧ t.1 ∈ I ∧ T1.H.IsNormCompatibleClasses σ t e ∧ (∃ d : S, d.1 ∈ I ∧ σ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e 0 d) ∧
    ∀ a, ∀ d ∈ LevelSubgroupAt σ a, (d.1 ∈ N → e a d = 0) ∧ (Polynomial.cyclotomic n ℤ).sum (fun i x => x * e a (κ^[i] d)) = 0
end
def ForallTowerAutWithSubgroupPair (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), MulAut X.P → (_ _ : OpenSubgroup X.P) → Prop) : Prop := ForallSurfaceTower fun p _ X => ∀ c (S O : OpenSubgroup X.P), IsTameStep p c S.toSubgroup O.toSubgroup → R p X c S O
def ComplementsStatement₂ : Prop := ForallTowerAutWithSubgroupPair fun p _ X c S O => ∀ O' ≤ O, IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O) → StabilisesSubgroupJointly c S O'.toSubgroup → ∃ S' ≤ S, ∃ g ∈ O, S' ⊓ O = O' ∧ S'.toSubgroup ⊔ O = S ∧ IsTameStep p (MulAut.conj g * c) S'.toSubgroup O'.toSubgroup
def IsotropicLatticesFromFreeQuotients : Prop := ForallTowerAutWithSubgroupPair fun p _ X c S O => ∀ (Λ : Submodule ℤ_[p] (O.toSubgroup → ℤ_[p])) h (a b : Fin h → O.toSubgroup) (m : ℕ), ∀ t ∈ Λ, IsProPSurfaceGroup p a b → IsStableClassLattice c S Λ → IsInjectiveModPOn Set.univ Λ → 2 ≤ Module.finrank ℤ_[p] Λ → IsStableClassLattice c S (ℤ_[p] ∙ t) → m ≠ 0 →
  (∀ E ∈ Λ, ∀ G ∈ Λ, (p : ℤ_[p]) ^ m ∣ ∑ i, (E (a i) * G (b i) - E (b i) * G (a i))) → ∃ N, IsFreeQuotient p N O.toSubgroup ∧ StabilisesSubgroupJointly c S N ∧ (∀ d, d.1 ∈ N → t d = 0) ∧
    (∀ E ∈ Λ, ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N e ∧ ∀ d, (p : ℤ_[p]) ^ m ∣ (e d).toAdd - E d) ∧ ∀ e : O.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N e → ∃ E ∈ Λ, ∀ d, (p : ℤ_[p]) ∣ (e d).toAdd - E d
def TamePartOfMap : Prop := ForallSurfaceTower fun p _ X => ∀ c g, HasOrderPrimeToP p c → ∃ g', HasOrderPrimeToP p (MulAut.conj g' * c) ∧ (∀ H : Subgroup X.P, IsClosed (H : Set X.P) → (StabilisesSubgroupJointly (MulAut.conj g * c) ⊥ H → StabilisesSubgroupJointly (MulAut.conj g' * c) ⊥ H) ∧ (StabilisesSubgroupJointly c ⊥ H → g ∈ H → g' ∈ H)) ∧
  ∀ V : OpenSubgroup X.P, IsTameStep p c ⊤ V.toSubgroup → g' * g⁻¹ ∈ V
def PP : Prop := ForallSurfaceTower fun p _ X => ∀ N θ c, X.IsModelOverPadicField N → X.ActsWithOrderPrimeToP N θ c → HasOrderPrimeToP p c ∧ ∀ g, HasOrderPrimeToP p (MulAut.conj g * c) → X.ActsWithOrderPrimeToP N (X.T.af g * θ) (MulAut.conj g * c)
def FewClassesVanishOnInertia : Prop := ForallSurfaceTower fun p _ X => ∀ (O : OpenSubgroup X.P) (τ : O.toSubgroup →* Multiplicative ℤ_[p]) (t : O.toSubgroup) (I : Subgroup O.toSubgroup), Continuous τ → τ t = ofAdd 1 → t ∈ I →
  (∀ e, T1.H.IsNormCompatibleClasses τ t e → (∃ k d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) → ∃ k, ∃ d ∈ I, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) → {f : τ.ker →* Multiplicative (ZMod p) | Continuous f ∧ ∀ d, d.1 ∈ I → f d = 1}.Finite
def ForallTowerAutWithCharacter (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), MulAut X.P → (X.P →* Multiplicative ℤ_[p]) → Subgroup X.P → ℕ → Prop) : Prop := ForallSurfaceTower fun p _ X => ∀ c (τ : X.P →* Multiplicative ℤ_[p]) (I : Subgroup X.P) n, HasOrderPrimeToP p c → Continuous τ → (∀ d, τ (c d) = τ d) →
  IsClosed (I : Set X.P) → StabilisesSubgroupJointly c ⊥ I → (∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) → (∃ t ∈ I, τ t = ofAdd 1) → ¬ p ∣ n → 1 < n → R p X c τ I n
def TwistAndCycleInQuotient {P : Type} [Group P] [TopologicalSpace P] (c : MulAut P) (U O : Subgroup P) (z : P) (n : ℕ) : Prop := O ≤ U ∧ StabilisesSubgroupJointly c ⊤ O ∧ z ∈ U ∧ z ^ 2 ∉ O ∧ c z * z⁻¹ ∈ O ∧ (∀ u ∈ U, u * z * u⁻¹ * z⁻¹ ∈ O) ∧
  ∀ (i : ℕ), ∀ r ∈ U, (∀ u ∈ U, r * (c ^ i) u * r⁻¹ * u⁻¹ ∈ O) → n ∣ i
def CellTowerStatement : Prop := ForallSurfaceTower fun p _ X => ∀ N θ c U (l n : ℕ), X.IsModelOverPadicField N → X.IsTameGenerator N θ c → X.IsRamifiedLayerDegreeP U → l.Prime → ¬ l ∣ 2 * p * n → ¬ p ∣ n → StabilisesSubgroupJointly c ⊥ U.toSubgroup → (∀ q, q.Prime → q ∣ n → ∀ f : U.toSubgroup →* Multiplicative (ZMod q), Continuous f → ∀ d d' : U.toSubgroup, d'.1 = c d → f d' = f d) →
  ∃ (O : OpenSubgroup X.P) (z : X.P), TwistAndCycleInQuotient c U.toSubgroup O.toSubgroup z n ∧ z ∈ X.DecompositionSet₂ X.v ∧ Tendsto (fun k => z ^ l ^ k) atTop (𝓝 1) ∧ (∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → z ∈ V) ∧
    ∃ Q : ℕ → Subgroup U.toSubgroup, (∀ q, IsOpenNormalOfPrimePowerIndex q (Q q)) ∧ O.toSubgroup.subgroupOf U.toSubgroup = ⨅ q ∈ (l * n).primeFactors, Q q
def CellsExist : Prop := ForallTowerAutWithCharacter fun p _ X c τ I n => ∀ (O : OpenSubgroup X.P) z, TwistAndCycleInQuotient c (LevelSubgroupAt τ 1) O.toSubgroup z n → τ z = 1 → ¬ p ∣ O.toSubgroup.relIndex (LevelSubgroupAt τ 1) →
  {f : ↥(O.toSubgroup ⊓ τ.ker) →* Multiplicative (ZMod p) | Continuous f ∧ ∀ d, d.1 ∈ I → f d = 1}.Finite → ∃ k ≠ 0, ∃ N, IsCellAtLevel c τ I z n k (O.toSubgroup ⊓ LevelSubgroupAt τ k) N
def CellAuxiliaryStatement : Prop := ForallTowerAutWithCharacter fun _ _ X c τ I n => ∀ (O : OpenSubgroup X.P) z k N, IsCellAtLevel c τ I z n k O.toSubgroup N → ∃ S : OpenSubgroup X.P, HasCyclotomicKilledTower c τ I n k O.toSubgroup N S.toSubgroup
def CommonLatticeForCells : Prop := ForallSurfaceTower fun p _ X => ∀ c (I D K N₀ : Subgroup X.P) (V W₀ : OpenSubgroup X.P) (A : Type) [Finite A] (τ : A → X.P →* Multiplicative ℤ_[p]) (z : A → _) n (k : A → ℕ) (O S : A → OpenSubgroup X.P) (N : A → _) a,
  IsClosed (I : Set X.P) → (∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) → StabilisesSubgroupJointly c D I → IsClosed (K : Set X.P) → ProPQuotientKernel p ⊤ ≤ K → StabilisesSubgroupJointly c ⊤ K → IsInertiaFrame p c ↑(I ⊓ K) ⊤ V.toSubgroup N₀ → N₀ ≤ W₀ → W₀ ≤ V →
  (∀ i, Continuous (τ i) ∧ N₀ ≤ (τ i).ker ∧ (∀ d, τ i (c d) = τ i d) ∧ k i ≤ a ∧ z i ∈ D ⊓ ProPQuotientKernel p V.toSubgroup ∧ (∀ j ≠ i, ∀ u, u * z i * u⁻¹ ∈ N j) ∧ IsCellAtLevel c (τ i) I (z i) n (k i) (O i).toSubgroup (N i) ∧ HasCyclotomicKilledTower c (τ i) I n (k i) (O i).toSubgroup (N i) (S i).toSubgroup) →
  ∃ (S' O' : OpenSubgroup X.P) (g : X.P) (Λ : Submodule ℤ_[p] (O'.toSubgroup → ℤ_[p])), IsTameStep p (MulAut.conj g * c) S'.toSubgroup O'.toSubgroup ∧ SetSubgroupPairCondition ↑(I ⊓ K) S'.toSubgroup ⊤ ∧ IsStableClassLattice (MulAut.conj g * c) S'.toSubgroup Λ ∧ IsInjectiveModPOn ↑(I ⊓ K) Λ ∧ g ∈ I ∧
    ProPQuotientKernel p (V.toSubgroup ⊓ ⨅ i, (O i).toSubgroup) ≤ O' ∧ ∀ (W : Subgroup X.P) (e : W →* Multiplicative ℤ_[p]), (W = W₀ ∧ ClassKillsSubgroup N₀ e) ∨ (∃ i, W = (S i ⊓ O i).toSubgroup ⊓ LevelSubgroupAt (τ i) a ∧ ClassKillsSubgroup (N i) e) → ∃ le : O'.toSubgroup ≤ W, (fun d => (e (Subgroup.inclusion le d)).toAdd) ∈ Λ
def OfG : Prop := TamePartOfMap ∧ PP ∧ (TamePartOfMap → ComplementsStatement₂) ∧ (B.ST → IsotropicLatticesFromFreeQuotients ∧ FewClassesVanishOnInertia) ∧ (InertiaProPTameLayersGood → VanishingCycleExists → Z.ZB' → CellTowerStatement) ∧ (B.ST → IsotropicLatticesFromFreeQuotients → CellsExist) ∧ (TamePartOfMap → ComplementsStatement₂ → CellAuxiliaryStatement ∧ CommonLatticeForCells)
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
