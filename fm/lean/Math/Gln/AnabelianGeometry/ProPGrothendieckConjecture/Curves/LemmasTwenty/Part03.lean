import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
def HasIsometricExpansion {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (L : IntermediateField (Qb p) F) (A : Subring F) (s : F) : Prop := (∀ a ∈ A, a ∈ L) ∧
  (∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ A) ∧ (∀ a ∈ L, ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A) ∧ ∃ (h : s ∈ A) (φ : A →+* PowerSeries (Qb p)), φ ⟨s, h⟩ = PowerSeries.X ∧ ∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧
    IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a)))
def ForAllExpansionData (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → F → Prop) : Prop :=
  CurveTowers.F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ s : F, Algebra.IsAlgebraic (Qb p)⟮s⟯ F → D s ≠ 0 → R p F v D L s
def H0 : Prop := ForAllExpansionData fun _ _ _ _ _ v D L s => (∀ W, IsDiscParameter₂ v D L W s → HasIsometricExpansion v L W.A s) ∧ ∀ A, HasIsometricExpansion v L A s → ∃ W, IsDiscParameter₂ v D L W s ∧ A ≤ W.A
def H1 : Prop := ForAllExpansionData fun p _ _ _ _ v D L s => ∀ W (ζ : Qb p) G y, IsSmoothWithCoordinate v D L s → IsDiscParameter₂ v D L W s → IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → (∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∃ g ∈ L, V.valuation (y * g) = 1) →
  ∃ A ≥ W.A, HasIsometricExpansion v (L⟮y⟯.restrictScalars (Qb p)) A s
def OtherParametersLemma : Prop := ForAllExpansionData fun _ _ _ _ _ v D L s => ∀ W : ResidueDisc₂ _, ∀ s' ∈ W.A, IsDiscParameter₂ v D L W s → IsParameterAt L W.W s' → IsDiscParameter₂ v D L W s'
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (N : Subfield T.KK)
def InertialCentralizer (B : Set T.KK) : Subgroup (RingAut T.KK) := Subgroup.centralizer (Set.range T.af) ⊓ fixingSubgroup _ (N ∪ B ∪ algebraMap (Qb p) T.KK '' {c | PadicElementCondition c})
def InertialCentralizerPResidual (B : Set T.KK) : Subgroup (RingAut T.KK) := sInf {H | H ≤ InertialCentralizer T N B ∧ (H.subgroupOf (InertialCentralizer T N B)).Normal ∧ (∃ e, H.relIndex (InertialCentralizer T N B) = p ^ e) ∧ ∃ B' : Finset T.KK, InertialCentralizer T N (B ∪ B') ≤ H}
def IsUnbranchedOverDisc (K U : Subgroup Y.Q) (W : ResidueDisc₂ T.KK) : Prop := ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∀ d ∈ U, (∀ a, T.af d a ∈ V ↔ a ∈ V) → d ∈ K
end
def ForAllUnbranchedDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (_ _ : Subgroup Y.Q) → ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  K.AV fun p _ Y T v D _ U s => ∀ (K I : Subgroup Y.Q) W, K ≤ U → IsClosed (K : Set Y.Q) → (K.subgroupOf U).Normal → I = DistinguishedElements T v ∩ U → IsDiscParameter₂ v D (fx _ T.af U) W s → IsUnbranchedOverDisc T K U W → R p Y T v D U (I ⊔ K) W s
def DiscOverInertiaField : Prop := ForAllUnbranchedDiscData fun _ _ _ T v D _ J W s => IsSmoothWithCoordinate v D (fx _ T.af J) s ∧ ∃ W', IsDiscParameter₂ v D (fx _ T.af J) W' s ∧ W.A ≤ W'.A
def UniqueUpToLayer : Prop := ForAllUnbranchedDiscData fun p _ _ T v D U J W s => ∀ (σ : RingAut T.KK) (g : padicAbsGaloisGroup p), (∀ q, Commute σ (T.af q)) → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ fx (Qb p) T.af U, v (σ a) = v a) →
  (∃ d ∈ U, ∀ a, v (σ a) = v (T.af d a)) ∧ ∀ W', IsDiscParameter₂ v D (fx _ T.af J) W' s → W.A ≤ W'.A → σ s = s → σ '' W.A = W.A → ∃ d ∈ U, σ '' W'.A = T.af d '' W'.A
def ForAllTowersWithSubfield (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), Subfield T.KK → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) N, IsModelSubfield T N → R p Y T N
def InertialCentralizerLemma : Prop := ForAllTowersWithSubfield fun p _ _ T N => ∀ B, (∀ σ ∈ InertialCentralizer T N B, ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c) ∧ (‖c‖ ≤ 1 → ‖g c - c‖ < 1)) ∧ (∀ B', B ⊆ B' → InertialCentralizerPResidual T N B' ≤ InertialCentralizerPResidual T N B) ∧
  ∀ R : Set T.KK, (∀ σ ∈ InertialCentralizer T N B, ∃ d, σ '' R = T.af d '' R) → ∀ σ ∈ InertialCentralizerPResidual T N B, σ '' R = R
def C4 : Prop := ForAllTowersWithSubfield fun p _ _ T N => ∀ (B : Finset T.KK) (K₀ : IntermediateField ℚ_[p] (Qb p)), FiniteDimensional ℚ_[p] K₀ → ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK))
  (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ Z ≤ InertialCentralizerPResidual T N B ∧ ∀ (σ : Z) c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
def TameMapLemma : Prop := ForAllTowersWithSubfield fun p _ _ T N => ∃ e ≠ 0, ∀ (n g : ℕ) (x : ℤ) (c : Qb p), n.Coprime (p * e * g) → g ≠ 0 → IsCoprime x n → ‖c‖ ^ (n * g) = (p : ℝ) ^ x →
  ∃ Φ ∈ InertialCentralizerPResidual T N ∅, ∃ c' ω, Φ (algebraMap _ _ c) = algebraMap _ _ c' ∧ IsPrimitiveRoot ω n ∧ ‖c' / c - ω‖ < 1
def OfH : Prop := (H0 → OtherParametersLemma) ∧ (K.SmoothLayersFormModPower → H0 → (H1 → DiscOverInertiaField) ∧ UniqueUpToLayer) ∧ (C4 → TameMapLemma)
end ProPGrothendieck.CurveTowers.T.B
