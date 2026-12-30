import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Filter
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition)
open scoped Pointwise
section
variable {p r : ℕ} (X : S.CharPTower p) (V : Subgroup X.F) (S : Fin (r + 1) → ValuationSubring X.E) (x : ℕ)
def HasPolesAtMarksOnly (b : ℕ) (m : X.E) : Prop := b ≤ x ∧ m ∈ LogFormsWithPolesInOrbits X V (S ∘ Fin.succ) ⊤ ∧ (b = 0 ∨ m ∉ X.M V)
def MarkedFormSet : Set X.E := {y | ∃ b m, HasPolesAtMarksOnly X V S x b m ∧ ∃ m' ∈ LogFormsWithPolesInOrbits X V ![S 0] ⊤, ∃ η ∈ X.M V, (m' = η ∨ m' ∉ X.M V) ∧ y = (m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * η) ^ p ^ (x - b)}
def MarkedFormLevelSet (k : ℕ) : Set X.E := {y | ∃ b m, HasPolesAtMarksOnly X V S x b m ∧ ∃ η ∈ X.M V, ∃ η' ∈ X.M V, y = (m ^ ((p ^ b - 1) * p ^ (k + 1)) * η ^ (p ^ (k + 1) - 3) * wr X η η') ^ p ^ (x - b)}
def IsTraceWithFactors (k i a : ℕ) (n : ℤ) : Prop := i * p ^ k ≤ p ^ a ∧ ∃ P ∈ AddSubgroup.closure {y | ∃ z ∈ MarkedFormLevelSet X V S x k, ∃ u : Fin (p ^ a - i * p ^ k) → X.E, (∀ i, u i ∈ MarkedFormSet X V S x) ∧ y = z ^ i * ∏ i, u i},
  ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) ((∑ᶠ q : X.F ⧸ V, q.out • P) / X.d s ^ p ^ (x + 1 + a)) n
end
def X9 : Prop := S.ForAllCurvesWithLayer fun p X V => p ≠ 2 → V ≠ ⊤ → V.toSubgroup.Normal → (∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, ∃ m' ∈ X.M V, W.valuation (m * wr X m m' / X.d s ^ 4) = 1) ∧ ∀ a, X.IsFixedBySubgroup₆ V a → a ∈ IntermediateField.adjoin X.k {z | ∃ m ∈ X.M V, ∃ m' ∈ X.M V, z = m / m'}
def ResidueFreeLeads : Prop := ForAllMarkedCharPTowers fun p X r _ S => ∀ (g : ℕ) ω, Nat.card {l : X.F →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ g → X.IsFixedBySubgroup₆ ⊤ ω → (∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → W.valuation (ω / X.d s) = 1) →
  ∃ U : OpenNormalSubgroup X.F, ∀ e, ¬ p ∣ e → ∃ᶠ x in atTop, p ^ x ≡ 1 [MOD e] ∧ ∀ j, ∀ k ≠ 0, ∃ c, ∀ᶠ a in atTop, ∀ i ∈ ({0, j * p ^ c} : Set ℕ), IsTraceWithFactors X U.toSubgroup S x k i a (p ^ (a + 1) * (p ^ x * (2 * g - 2) + (p ^ x - 1) * r))
end ProPGrothendieck.CurveTowers.W.X
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (t : Y.Q →* Y.Q) (B : Subgroup Y.Q) (J : Finset Y.Q)
def CuspIsIndexedIn (i : Fin (r + 1)) (q : Y.Q) : Prop := i = 0 ∧ ∃ z ∈ J, ∃ u ∈ B, ∃ a, q = u * z * S.c 0 a
def CuspidalDiscAuxiliaryCondition : Prop := ∀ z ∈ J, ∀ z' ∈ J, CuspIsIndexedIn S B {z} 0 z' → z' = z
def nb : ℕ := Nat.card (DoubleCoset.Quotient (B : Set Y.Q) (Set.range (S.c 0)))
def Kf (a : ℕ) : Subgroup Y.Q := (Subgroup.closure {d ∈ B | ∃ i q x, ¬ CuspIsIndexedIn S B J i q ∧ d = (q * S.c i x * q⁻¹) ^ if i = 0 then 1 else p ^ a}).topologicalClosure
def Ba : Prop := t.range ≤ B ∧ ∀ (i : Fin r) q, cu S i.succ q ∈ B
variable {B} (e s : B →* Multiplicative ℤ_[p])
def HasUnitResiduesAt : Prop := ClassKillsSubgroup (Kf S B J 0) e ∧ ∀ z ∈ J, ∃ (d : B) (x : _), d = z * S.c 0 x * z⁻¹ ∧ IsUnit (e d).toAdd
def PairingIsUnit (σ : B) : Prop := HasUnitResiduesAt S ∅ e ∧ HasUnitResiduesAt S ∅ s ∧ s σ = ofAdd 1 ∧ ¬ ∃ a, CurveTowers.T.B.IsClassKillingSubgroup (Kf S B ∅ 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) a ∧ ∀ d : B, d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 → (p : ℤ_[p]) ∣ a (σ.1⁻¹ * d * σ) - a d - (e d).toAdd
def NormCongruentModulo {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p]) (c : ℤ_[p]) : Prop := ∃ (h : O ≤ B) (_ : (O.subgroupOf B).FiniteIndex), ∀ d, c ∣ ((l.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer d).toAdd - (e d).toAdd
variable (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (x : T.KK) (C : ℕ) (σ : ℝ)
def HasClassOfRelativeSize (ρ : ℝ) : Prop := CuspidalDiscAuxiliaryCondition S B J ∧ HasUnitResiduesAt S J e ∧ ClassKillsSubgroup t.range e ∧ ∃ y ξ, Km T ζ e 1 y ∧ v y = 1 ∧ v (y ^ p - 1) ≤ ρ ∧ ξ = p * D y / y ∧ IsLeadApproximation T v D ζ e ξ (v ξ) ∧ v ξ = ρ * σ ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W x ξ C (nb S B - p ^ C - J.card)
variable (B) in
def IsRootOfCoordinate (x' : T.KK) : Prop := B.index = p ^ C ∧ x' ∈ fx (Qb p) T.af B ∧ v (x' ^ p ^ C - x) < 1
def IsBaseWithClosedClass (τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) : Prop := Ba S t B ∧ NormCongruentModulo τ s p ∧ HasClassOfRelativeSize S t ∅ s T v D ζ W x C σ 1 ∧ ∃ x', IsRootOfCoordinate B T v x C x' ∧ v (D x') = σ ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W x (D x') C (nb S B - p ^ C)
end
def ForAllSurfaceGroupSubgroups (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (γ r : ℕ), CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Y.Q →* Y.Q) → Subgroup Y.Q → Prop) : Prop := ForAllSurfaceGroupEndomorphisms fun p _ Y γ r S t => ∀ B : OpenSubgroup Y.Q, R p Y γ r S t B.toSubgroup
def UnramifiedClassesPairing : Prop := ForAllSurfaceGroupSubgroups fun p _ Y _ _ S t U => ∀ τ : U →* _, t.ker ≤ U → HasUnitResiduesAt S ∅ τ → (∃ d : U, t d = 1 ∧ IsUnit (τ d).toAdd) → ∃ s σ, ClassKillsSubgroup t.ker s ∧ σ.1 ∈ t.range ∧ PairingIsUnit S τ s σ ∧
  ∀ (B : OpenSubgroup Y.Q) (h : B.toSubgroup ≤ U) τ' σ', Subgroup.inclusion h σ' = σ → HasUnitResiduesAt S ∅ τ' → NormCongruentModulo τ τ' p → PairingIsUnit S τ' (s.comp (Subgroup.inclusion h)) σ'
def ClosedNormsLemma : Prop := ForAllSurfaceGroupSubgroups fun _ _ Y _ _ S _ B => ∀ e : B →* _, HasUnitResiduesAt S ∅ e → (∀ (O : OpenSubgroup Y.Q) i (q : Y.Q), O.toSubgroup ≤ B → (O.toSubgroup.subgroupOf B).Normal → SubgroupPairCondition₂ {d | ∃ x, d = q * S.c i x * q⁻¹} O B → ∃ l : O.toSubgroup →* _, HasUnitResiduesAt S ∅ l ∧ NormCongruentModulo e l 0) ∧
  ∀ τ s σ k, PairingIsUnit S τ s σ → ∃ (a : ℕ) (l : CurveTowers.T.B.CharacterLevelSubgroup₂ τ k →* _), HasUnitResiduesAt S ∅ l ∧ NormCongruentModulo (e * s ^ a) l 0
def K2 : Prop := ForAllSurfaceGroupEndomorphisms fun p _ Y _ _ S _ => ∀ (l : Lw Y) s σ o (f : ℕ) g u (d : l.U.toSubgroup), PairingIsUnit S l.τ s σ → l.K ≤ Kf S l.U {o} 0 → (∀ x, o * S.c 0 (ofAdd x) * o⁻¹ ∈ l.U ↔ (p : ℤ_[p]) ^ f ∣ x) → g = cu S 0 o ^ p ^ f → l.τ d = ofAdd 1 → d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 →
  ∃ e w, l.IsNormCompatibleCuspidalFamily (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) d e w ∧ (∀ b ∈ l.U, (p : ℤ_[p]) ∣ e 0 (b * g * b⁻¹) - u) ∧ ∀ k ≠ 0, ∀ i < p ^ k, w k (d.1 ^ i * g * (d.1 ^ i)⁻¹) = if i = 1 then u else if i = 0 then -u else 0
def FreeLayersOverBase : Prop := ForAllSurfaceGroupSubgroups fun p _ Y γ r S t B => ∀ J a K, Ba S t B → J.Nonempty → CuspidalDiscAuxiliaryCondition S B J → K = Kf S B J a → EveryKillingClassIsNorm p K B ∧ ∃ O : OpenSubgroup Y.Q, K ⊔ t.range ≤ O ∧ O.toSubgroup ≤ B ∧ ∀ H ≤ O, (K ⊔ t.range ≤ H → Fr (K ⊔ t.range) H ⊤) ∧
  ∀ (l : Lw Y) (I : Subgroup Y.Q), l.U = B → l.K = K → l.a = a → l.Nn + p ^ a * (B.index + nb S B) + B.index * r = p ^ a * (B.index * (2 * γ + r) + J.card) → K ≤ H → Function.Surjective l.τ → IsClosed (I : Set Y.Q) → (∀ b, SubgroupPairCondition₂ I (H ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ b) ⊤) → ∃ P : FreeLayerCuspidal S l, P.O = H ∧ P.HasRamifiedCuspidalLayers (I ∩ l.U)
def FT : Prop := K.AV fun p _ _ T v D ζ U s => ∀ (e : U →* _) y ξ, Km T ζ e 1 y → v y = 1 → ξ = p * D y / y → v (y ^ p - 1) * v (D s) ≤ v ξ → ‖ζ 1 - 1‖ ^ p * v (D s) < v ξ → (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1).relIndex U = p ∧ SubgroupPairCondition₂ (DistinguishedElements T v) (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) U ∧ ∀ a ∈ fx (Qb p) T.af U, v a ≤ 1 →
  (∃ a' ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1), v (a' ^ p - a) < 1) ∧ ∀ a' ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1), v (a' ^ p - a) < 1 → v ((p * D a') ^ p - ξ ^ (p - 1) * D a) < v ξ ^ (p - 1) * v (D s)
def NormFormsOnRadicialLayer : Prop := K.AV fun p _ Y T v D ζ U s => ∀ (O : OpenSubgroup Y.Q) C s' (e : U →* _) (l : O.toSubgroup →* _) ξ, O.toSubgroup ≤ U → SubgroupPairCondition₂ (DistinguishedElements T v) O U → O.toSubgroup.relIndex U = p ^ C → s' ∈ fx (Qb p) T.af O → v (s' ^ p ^ C - s) < 1 → IsSmoothWithCoordinate v D (fx _ T.af O) s' ∧
  (∀ a ∈ fx (Qb p) T.af U, ∀ a' ∈ fx (Qb p) T.af O, v a ≤ 1 → v (a' ^ p ^ C - a) < 1 → v ((D a' / D s') ^ p ^ C - D a / D s) < 1) ∧
  (Continuous l → NormCongruentModulo e l p → IsLeadApproximation T v D ζ e (ξ * D s) (v (D s)) → ∃ μ ∈ fx (Qb p) T.af O, IsLeadApproximation T v D ζ l (μ * D s') (v (D s')) ∧ v (μ ^ p ^ C - ξ) < 1)
def ForAllBasesWithClass (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → ∀ γ r, CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Y.Q →* Y.Q) → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → ((⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) → Prop) : Prop :=
  ForAllRetractedTowers fun p _ Y T v D x ζ γ r S V t => ∀ W s τ, CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s → (∀ V', CurveTowers.T.L.PlaceLiesInLocalDisc p W V' ↔ PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W V') → CurveTowers.T.L.PlaceLiesInLocalDisc p W (V 0) → IsBaseWithClosedClass S t τ T v D ζ W s 0 1 τ → R p Y T v D ζ γ r S t W s τ
def CuspidalOneStepLemma : Prop := ForAllBasesWithClass fun p _ Y T v D ζ _ _ S t W x τ => ∀ (B : OpenSubgroup Y.Q) (s e : B.toSubgroup →* _) J C (σ ρ σ' ρ' : ℝ), IsBaseWithClosedClass S t s T v D ζ W x C σ τ → HasClassOfRelativeSize S t J e T v D ζ W x C σ ρ → J.Nonempty ∨ e = s → ‖ζ 1 - 1‖ ^ p < ρ → ρ' ^ p = ρ → σ' = p * ρ' ^ (p - 1) * σ →
  nb S (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) + (p - 1) * J.card = p * nb S B ∧ ∃ s' e' : CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 →* _, IsBaseWithClosedClass S t s' T v D ζ W x (C + 1) σ' τ ∧ HasClassOfRelativeSize S t J e' T v D ζ W x (C + 1) σ' ρ' ∧ (e = s → e' = s') ∧ ∀ (d : B.toSubgroup) d', d'.1 = d.1 → e' d' ^ p = e d
def ClustersLemma : Prop := ForAllBasesWithClass fun p _ Y T v D ζ _ _ S t W x τ => ∀ (B : OpenSubgroup Y.Q) (s : B.toSubgroup →* _) C σ j, ∀ a ≠ 0, IsBaseWithClosedClass S t s T v D ζ W x C σ τ → 2 ≤ j → j ≤ p →
  ∃ (J : _) (e : CurveTowers.T.B.CharacterLevelSubgroup₂ s a →* _), J.card = j ∧ HasClassOfRelativeSize S t J e T v D ζ W x (C + a) (p ^ a * σ) (‖ζ a - 1‖ ^ (j - 1))
def BaseLemma : Prop := ForAllBasesWithClass fun p _ Y T v D ζ γ _ S t W x τ => ∀ m, ¬ p ∣ m → ∃ j, j ≠ 0 ∧ j < p ∧ ∀ a ≠ 0, ∀ k ≠ 0, p ^ a ≡ 1 [MOD m] → ∃ (B : OpenSubgroup Y.Q) (s e : B.toSubgroup →* _) (J : _) (C z : ℕ), J.card = j + 1 ∧ IsBaseWithClosedClass S t s T v D ζ W x C (p ^ z) τ ∧
  HasClassOfRelativeSize S t J e T v D ζ W x C (p ^ z) (‖ζ k - 1‖ ^ j) ∧ (∀ q y, q * S.c 0 (ofAdd y) * q⁻¹ ∈ B → (p : ℤ_[p]) ^ a ∣ y) ∧ IsCoprime (p ^ C * (2 * γ - 1) + (j + 1) - nb S B : ℤ) m
def M3 : Prop := ForAllRetractedTowers fun p _ Y T v D _ ζ _ _ S _ t => ∀ (U : OpenNormalSubgroup Y.Q) m m' η η' R R' a X, ∀ b ≤ a, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m' R' → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η ⊥ → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η' ⊥ →
  (∀ i q, (R' i q → i = 0) ∧ ¬ R 0 q) → b = 0 ∨ R ≠ ⊥ → X = LeadsOfSize T v D ζ ((CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ⊔ t.range ⊓ U.toSubgroup) → (m' = η ∨ R' ≠ ⊥ → ∃ ξ ∈ X 1, v (ξ ^ p ^ (b + 1) - m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * η) < 1) ∧
    ∀ k ≥ 2, ∃ ξ, (ζ k - 1) • ξ ∈ X ‖ζ k - 1‖ ∧ v (ξ ^ p ^ (b + k) - m ^ ((p ^ b - 1) * p ^ k) * η ^ (p ^ k - 3) * (η * D η' - η' * D η)) < 1
def LeadsAtGenericPoint : Prop := ForAllBasesWithClass fun p _ Y T v D ζ γ r S t W x _ => ∀ e, ¬ p ∣ e → ∃ᶠ a in atTop, p ^ a ≡ 1 [MOD e] ∧ ∀ j, ∀ᶠ k in atTop, ∀ (B : OpenSubgroup Y.Q) J, Ba S t B → J.Nonempty → CuspidalDiscAuxiliaryCondition S B J → (∀ q, cu S 0 q ∉ B) → ∀ᶠ C in atTop, ∀ i ∈ ({0, j} : Set ℕ),
  ∃ ξ ∈ LeadsOfSize T v D ζ (Kf S B J a ⊔ t.range) (‖ζ k - 1‖ ^ i), v ξ = ‖ζ k - 1‖ ^ i ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W x ξ (a + C) (p ^ C * (p ^ a * (2 * γ - 2) + (p ^ a - 1) * r))
def ForAllTowersWithDisc₂ (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → CurveTowers.T.L.ResidueDisc₂ T.KK → (_ _ : T.KK) → Subgroup Y.Q → ℕ → Prop) : Prop :=
  ForAllCuspidalDiscData fun p _ Y T v D ζ U _ W x => ∀ (B : OpenSubgroup Y.Q) C x', U = ⊤ → SubgroupPairCondition₂ (DistinguishedElements T v) B ⊤ → IsRootOfCoordinate B T v x C x' → R p Y T v D ζ W x x' B C
def UniformInertiaBound : Prop := ForAllTowersWithDisc₂ fun p _ _ T _ _ _ W x _ B C => ∃ δ < (1 : ℝ), HoldsNearBoundary T W x fun w => (∀ a ∈ fx (Qb p) T.af B, ∀ d, w (T.af d a - a) ≤ δ * w a) ∧ ∀ a ∈ fx (Qb p) T.af ⊤, ∃ a' ∈ fx (Qb p) T.af B, w (a' ^ p ^ C - a) ≤ δ * w a
def C2 : Prop := ForAllTowersWithDisc₂ fun p _ _ T _ D _ W x x' B C => HoldsNearBoundary T W x fun w => ∀ (ϖ : Qb p) X D', ‖ϖ‖ ^ p ^ C = w x → ϖ • X = x' → D' = (D X)⁻¹ • D → w X = 1 ∧ IsSmoothWithCoordinate w D' (fx _ T.af B) X ∧
  ∃ W', CurveTowers.T.L.IsDiscParameter₂ w D' (fx _ T.af B) W' (X - 1) ∧ ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V ↔ CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (x - algebraMap _ _ (ϖ ^ p ^ C * c)) < 1
def DL : Prop := ForAllTowersWithDisc₂ fun p _ _ T v D ζ W x x' B _ => ∀ (τ : (⊤ : Subgroup _) →* _) (s : B →* _) m, Continuous s → NormCongruentModulo τ s p → CurveTowers.T.B.IsUnbranchedOverDisc T (s.ker.map B.subtype) B W → IsLeadApproximation T v D ζ τ m 1 → v m = 1 → v (D x) = 1 → HasPowerOrderAt T v D (fx _ T.af ⊤) W x m 0 0 →
  ∃ κ : Qb p, ‖κ‖ = 1 ∧ HoldsNearBoundary T W x fun w => ∀ k, ∃ y, Km T ζ s k y ∧ w (y ^ p ^ k - 1 - κ • x') < w x'
def RootFixedByCentralMaps : Prop := ForAllTowersWithDisc₂ fun _ _ _ T v _ _ _ x _ B C => ∀ N, IsModelSubfield T N → A.P.CentralizerFixesRootsOfUnity T → x ∈ N → (∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N ∅, ∀ a, v (σ a) = v a) → ∃ x', IsRootOfCoordinate B T v x C x' ∧ ∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N ∅, σ x' = x'
def OfS : Prop := (S.P1 → S.P2 → X.X1 → X.X9 ∧ (X.X2 → X.X3 → X.X5 → X.X6 → X.X7 → X.X8 → X.X9 → X.ResidueFreeLeads)) ∧ (UnramifiedClassesPairing → K2 → K1) ∧ (FreeLayersOverBase → FreeLayersLemma) ∧ (K.SmoothLayersFormModPower → FT ∧ NormFormsOnRadicialLayer ∧ (C1 → PassageToBoundary → UniformInertiaBound ∧ (UniformInertiaBound → C2 ∧ (RootsOnDisc → DL))) ∧ RootFixedByCentralMaps) ∧ (CuspidalFrameLemma → FT → NormFormsOnRadicialLayer → ClosedNormsLemma → UnramifiedClassesPairing →
  CuspidalOneStepLemma ∧ (K2 → CuspidalOneStepLemma → ClustersLemma) ∧ (CuspidalOneStepLemma → ClustersLemma → BaseLemma) ∧ (ClassesWithTwoPoles₂ → M3) ∧ (P0 → FreeLayersOverBase → LeadsFormGroups → (X.ResidueFreeLeads → MeansOfNearSizes → M3 → LeadsAtGenericPoint) ∧ (K2 → D0 → BaseLemma → LeadsAtGenericPoint → C1 → PassageToBoundary → C2 → RootsOnDisc → DL → RootFixedByCentralMaps → SizedCircleLeadLemma → CuspidalLeadingTermExists ⊤)))
end ProPGrothendieck.CurveTowers.W
