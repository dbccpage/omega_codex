import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F)
variable (p) in
def IsSpecialFibrePoint₂ (W : ValuationSubring F) : Prop := (∀ a ∈ W, v a ≤ 1) ∧ (∀ a, v a < 1 → a ∈ W) ∧ (∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) ∧ ∃ a, v a ≤ 1 ∧ a ∉ W
def ModelChart (y : F) : Set F := {a | a ∈ L ∧ IsIntegral (Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))) a}
def ModelLocalRing (x : F) (W : ValuationSubring F) : Set F := {a | ∃ y ∈ W, (y = x ∨ y = x⁻¹) ∧ ∃ b ∈ ModelChart L y, W.valuation b = 1 ∧ a * b ∈ ModelChart L y}
def Gd (x : F) : Prop := IsSmoothWithCoordinate v D L x ∧ (∀ y, y = x ∨ y = x⁻¹ → ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → ∀ a ∈ L, a ∈ W → ∃ b ∈ ModelLocalRing L x W, v (a - b) < 1
def IsParameterAt (W : ValuationSubring F) (s : F) : Prop := s ∈ L ∧ W.valuation s < 1 ∧ ∀ a ∈ L, W.valuation a < 1 → W.valuation a ≤ W.valuation s
def ReducesToRegularForm (ξ : F) : Prop := ξ ∈ L ∧ ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → ξ / D s ∈ W
def HasNoExactRegularForm : Prop := ∀ G ∈ L, v G ≤ 1 → ReducesToRegularForm v D L (D G) → v (D G) < 1
def PlaceLiesInResidueDisc (x : F) (W V : ValuationSubring F) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ ∀ a ∈ ModelLocalRing L x W, ∃ c : Qb p, V.valuation (a - algebraMap _ F c) < 1 ∧ (W.valuation a < 1 → ‖c‖ < 1)
end
def ForAllValuedTowersWithCoordinate (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x,
  T.IsFreeOnPlacesWithGenus Y.g → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → x ∈ fx (Qb p) T.af ⊤ → D x = 1 → R p Y T v D x
def ForAllTowerLayers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subgroup Y.Q → IntermediateField (Qb p) T.KK → Prop) : Prop :=
  ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ O : OpenSubgroup Y.Q, Gd v D (fx _ T.af O) x → R p Y T v D x O.toSubgroup (fx _ T.af O)
def ResidueDiscLemma : Prop := ForAllTowerLayers fun p _ _ T v D x _ L => (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ W, IsSpecialFibrePoint₂ p v W ∧ PlaceLiesInResidueDisc L x W V) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → ∃ (A : Subring T.KK) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set T.KK) = ModelLocalRing L x W ∧ IsParameterAt L W s ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s.1 - algebraMap _ _ c) ∈ A
def ForAllKummerStepData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subgroup Y.Q → IntermediateField (Qb p) T.KK → (_ _ : Qb p) → (_ _ : T.KK) → Prop) : Prop :=
  ForAllTowerLayers fun p _ Y T v D x O L => ∀ (ζ η : Qb p) G y, IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + η ^ p • G → R p Y T v D x O L ζ η G y
def A0 : Prop := ForAllTowerLayers fun p _ _ _ v _ x _ L => ∀ (ζ : Qb p) y W, IsPrimitiveRoot ζ p → y ≠ 0 → y ^ p ∈ L → IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, ∃ η : Qb p, y ^ p = g ^ p * (1 + η ^ p • G) ∧ W.valuation (1 + η ^ p • G) = 1 ∧
  (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G)
def A1 : Prop := ForAllKummerStepData fun p _ _ T v D x O L ζ η G y => (‖ζ - 1‖ < ‖η‖ → ‖η‖ ≤ 1 → ResidueNotPthPower v L G → ReducesToRegularForm v D L (D G / y ^ p)) ∧ (η = ζ - 1 → ∀ W, IsSpecialFibrePoint₂ p v W → (∃ g ∈ L, ∃ G' ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + η ^ p • G')) ∧
  ∀ d ∈ O, PreservesValuationSubring₃ (T.af d) W → T.af d y = y)
def A3 : Prop := ForAllKummerStepData fun _ _ _ T v _ _ O L ζ η _ y => η = ζ - 1 → ∀ d ∈ O, ∀ a ∈ L⟮y⟯, v (T.af d a) = v a
def A4 : Prop := ForAllKummerStepData fun p _ _ _ v D x _ L ζ η _ y => η = ζ - 1 → ∀ L', L' = L⟮y⟯.restrictScalars (Qb p) → Gd v D L' x ∧ (HasNoExactRegularForm v D L → HasNoExactRegularForm v D L')
def IsIndependentModMaximalIdeal {p : ℕ} [Fact p.Prime] {F I : Type} [Field F] [Algebra (Qb p) F] [Fintype I] (v : AbsoluteValue F ℝ) (ξ : I → F) : Prop := ∀ (c : I → Qb p) i, ‖c i‖ ≤ v (∑ j, c j • ξ j)
def D1 : Prop := ForAllTowerLayers fun p _ Y T v D x O L => ∀ n, n = O.index * (Y.g - 1) + 2 → (∀ ξ : Fin n → T.KK, (∀ i, ReducesToRegularForm v D L (ξ i)) → ¬ IsIndependentModMaximalIdeal (p := p) v ξ) ∧
  ∀ (a : Fin n → T.KK) (k : ℕ), (∀ i, x ^ k * a i ∈ ModelChart L x) → ∃ (c : Fin n → Qb p) (i : _), ‖c i‖ = 1 ∧ (∀ j, ‖c j‖ ≤ 1) ∧ ∃ b ∈ ModelChart L x, ∃ b' ∈ ModelChart L x⁻¹, v (∑ j, c j • a j - b - b') < 1
def LogarithmicFormsLemma : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ s n (f : Fin n → F), IsSmoothWithCoordinate v D L s → D s = 1 → (∀ i, f i ∈ L) → (∀ c : Fin n → ℤ, v (∑ i, c i * (D (f i) / f i)) < 1 → ∀ i, (p : ℤ) ∣ c i) → IsIndependentModMaximalIdeal (p := p) v fun i => D (f i) / f i
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def HasGenusManyLogForms (O : Subgroup Y.Q) : Prop := ∃ y : Fin (O.index * (Y.g - 1) + 1) → T.KK, (∀ i, y i ^ p ∈ fx (Qb p) T.af O) ∧ IsIndependentModMaximalIdeal (p := p) v fun i => p * D (y i) / y i
def IsTowerFrame (x : T.KK) (O : Subgroup Y.Q) : Prop := Gd v D (fx _ T.af O) x ∧ HasNoExactRegularForm v D (fx _ T.af O)
def AuxiliaryGroupSubset : Set Y.Q := {d | ∀ a, v a ≤ 1 → v (T.af d a - a) < 1}
end
def D3 : Prop := ForAllTowerLayers fun p _ Y T v _ _ O _ => (∀ d a, v (T.af d a) = v a) → Nat.card {l : O →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O, d.1 ∈ AuxiliaryGroupSubset T v → l d = 1} ≤ p ^ (O.index * (Y.g - 1) + 1)
def A5 : Prop := ForAllValuedTowersWithCoordinate fun p _ Y T v D x => IsTowerFrame T v D x ⊤ → (∀ d a, v (T.af d a) = v a) ∧ ∀ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O → IsTowerFrame T v D x O ∧ HasGenusManyLogForms T v D O ∧
  Nat.card {l : O.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O.toSubgroup, d.1 ∈ AuxiliaryGroupSubset T v → l d = 1} = p ^ (O.toSubgroup.index * (Y.g - 1) + 1)
def A6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (I : Subgroup Y.Q), I.Normal → IsClosed (I : Set Y.Q) → (∀ O : OpenSubgroup Y.Q, I ≤ O →
  Nat.card {l : O.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O.toSubgroup, d.1 ∈ I → l d = 1} = p ^ (O.toSubgroup.index * (Y.g - 1) + 1)) →
  ∀ S : OpenSubgroup Y.Q, S.toSubgroup ⊔ I = ⊤ → ∃ t, IsRetractionOfRank Y.g t ∧ t.ker = I ∧ t.range ≤ S
def TowerFrameLemma : Prop := ForAllValuedTowersWithCoordinate fun _ _ Y T v D x => IsTowerFrame T v D x ⊤ → (∀ d a, v (T.af d a) = v a) ∧ (∀ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O → IsTowerFrame T v D x O ∧ HasGenusManyLogForms T v D O) ∧
  ∀ S : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ AuxiliaryGroupSubset T v) → ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = AuxiliaryGroupSubset T v ∧ t.range ≤ S
def OfG : Prop := (S0 → ResidueDiscLemma ∧ LogarithmicFormsLemma ∧ D1) ∧ (S0 → ResidueDiscLemma → A0 ∧ (A0 → A1)) ∧ (ResidueDiscLemma → A1 → A3) ∧ (S0 → UnramifiedStepLemma → ResidueDiscLemma → A1 → A3 → A4) ∧ (S0 → F.KummerNormalForm → ST → ResidueDiscLemma → A1 → A4 → D1 → D3) ∧ (S0 → F.KummerNormalForm → ST → A1 → A3 → A4 → D1 → D3 → LogarithmicFormsLemma → A5) ∧ (A5 → A6 → TowerFrameLemma)
end ProPGrothendieck.CurveTowers.G
