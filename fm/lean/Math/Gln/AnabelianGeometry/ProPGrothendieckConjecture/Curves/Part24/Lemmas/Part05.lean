import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.P
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
def HasThreeLogForms {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (s : T.KK) (n : ℕ) : Prop := (∃ x, IsTowerFrame T v D x ⊤) ∧ ∃ W, IsSpecialFibrePoint₂ p v W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W s ∧
  ∀ i ∈ ({0, 1, n} : Set ℕ), ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ W.valuation (lg T D y) = W.valuation s ^ i
def ForallNumericalParameters (R : ℕ → ℕ → (_ _ _ : Prop) → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D s => ∀ (K κ E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  N ι (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ)), Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → M.IsNormalFormOfCurve T N → M.Lc T N ι j π →
    R p Y.g (HasLogFormOfOrderOnDisc T v D N s (2 * Y.g - 2)) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) (HasThreeLogForms T v D s (2 * Y.g - 2))
def GenusThreeUnramifiedMembers : Prop := ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 12] → ¬ ForallNumericalParameters fun p g f c a => p = q → g = 3 → f → a → ¬ c
def om {F : Type} [Field F] (t w : F) : Fin 3 → F := ![t / w ^ 3, w / w ^ 3, 1 / w ^ 3]
def CurveTowerSecondAuxProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (t w : M), IsFunctionFieldOfGenus k M 3 ∧ Transcendental k t ∧ w ^ 4 = t ^ 3 + 1 ∧ k⟮t, w⟯ = ⊤
def FrameProperty : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (t w : T.KK) (κ E : Type) (_ : Field κ) (_ : Algebra ℚ κ) (_ : IsAlgClosure ℚ κ) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
  (N : _) (ι : _) (j : Y.Q →* E) (π : E →* (κ ≃ₐ[ℚ] κ)), Y.g = 3 ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ Transcendental (Qb p) t ∧ w ^ 4 = t ^ 3 + 1 ∧ fx (Qb p) T.af ⊤ = (Qb p)⟮t, w⟯ ∧ N = Subfield.closure ({t, w} ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)) ∧
    Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ M.IsNormalFormOfCurve T N ∧ M.Lc T N ι j π ∧ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def ForAllPlaneCharts (R : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → E → Prop) : Prop := ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] (y w : E) (f : Polynomial k), (2 : k) ≠ 0 → f.Separable → ¬ IsUnit f → Transcendental k y → w ^ 4 = f.aeval y → R k E y w
def BasisWithoutPerfectElement : Prop := ForAllPlaneCharts fun k E _ _ _ y w => (LinearIndependent k fun i : ℕ × Fin 4 => y ^ i.1 * w ^ i.2.1) ∧ ∀ q > 1, ∀ a : E, (∀ n, ∃ b ∈ k⟮y, w⟯, a = b ^ q ^ n) → ∃ c, a = algebraMap k E c
def ChartIsSmooth : Prop := ForAllPlaneCharts fun k E _ _ _ y w => ∀ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) → y ∈ V → ∀ a ∈ k⟮y, w⟯, a ∈ V → ∃ b ∈ Algebra.adjoin k {y, w}, V.valuation b = 1 ∧ a * b ∈ Algebra.adjoin k {y, w}
def P2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (t w : F) L, 3 < p → Transcendental (Qb p) t → Algebra.IsAlgebraic (Qb p)⟮t⟯ F → w ^ 4 = t ^ 3 + 1 → L = (Qb p)⟮t, w⟯ →
  ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D t = 1 ∧ Gd v D L t ∧ V.IsUnramifiedSubfield p v (Subfield.closure ({t, w} ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)))
def ForAllPadicPlaneCharts (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → F → F → Prop) : Prop :=
  F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ t w, 3 < p → w ^ 4 = t ^ 3 + 1 → L = (Qb p)⟮t, w⟯ → D t = 1 → Gd v D L t → R p F v D L t w
def P3 : Prop := ForAllPadicPlaneCharts fun p _ _ _ _ v D L t w => (∀ i, ReducesToRegularForm v D L (om t w i)) ∧ ∃ W, IsSpecialFibrePoint₂ p v W ∧ w / t ∈ ModelLocalRing L t W ∧ IsParameterAt L W (w / t) ∧ (∀ i, W.valuation (om t w i / D (w / t)) = W.valuation (w / t) ^ i.1 ^ 2) ∧ t ∉ W ∧ ∀ W', IsSpecialFibrePoint₂ p v W' → t ∉ W' → ModelLocalRing L t W' = ModelLocalRing L t W
def FormNumbersLemma : Prop := ForAllPadicPlaneCharts fun p _ _ _ _ v D _ t w => p ≡ 1 [MOD 12] → ∀ i, ∃ a : ℕ, ¬ p ∣ a ∧ v (D^[p - 1] (om t w i) + a * om t w i ^ p) < 1
def EigenformsAreLogarithmic : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ (ω : Fin Y.g → T.KK) L, L = fx (Qb p) T.af ⊤ → Gd v D L x → IsIndependentModMaximalIdeal (p := p) v ω → (∀ i, ReducesToRegularForm v D L (ω i) ∧ ∃ a : ℕ, ¬ p ∣ a ∧ v (D^[p - 1] (ω i) + a * ω i ^ p) < 1) →
  G.HasNoExactRegularForm v D L ∧ ∀ i, ∃ (y : _) (c : Qb p), ‖c‖ = 1 ∧ y ^ p ∈ L ∧ v (lg T D y - c • ω i) < 1
def ForallTowerDerivationData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subfield T.KK → Prop) : Prop :=
  G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ N, IsTowerFrame T v D x ⊤ → M.IsNormalFormOfCurve T N → V.IsUnramifiedSubfield p v N → x ∈ N → R p Y T v D x N
def OrdinaryIndexIsPrimePower : Prop := ForallTowerDerivationData fun p _ _ T _ _ _ N => ∀ n, ¬ p ∣ n → HasClassFieldIndexCoprime T N n
def DiscOfPole : Prop := ForallTowerDerivationData fun p _ _ T v D x N => ∀ L W₀, ∀ s ∈ N, L = fx (Qb p) T.af ⊤ → IsSpecialFibrePoint₂ p v W₀ → s ∈ ModelLocalRing L x W₀ → IsParameterAt L W₀ s → x ∉ W₀ → (∀ W', IsSpecialFibrePoint₂ p v W' → x ∉ W' → ModelLocalRing L x W' = ModelLocalRing L x W₀) →
  ∃ W : CurveTowers.T.L.ResidueDisc₂ T.KK, W.W = W₀ ∧ CurveTowers.T.L.IsDiscParameter₂ v D L W s ∧ IsUnramifiedKeepingDisc T v N W s
def OfM : Prop := (CurveTowerSecondAuxProperty → FrameProperty) ∧ (BasisWithoutPerfectElement → ChartIsSmooth → P2) ∧ (FrameProperty → P2 → P3 → FormNumbersLemma → EigenformsAreLogarithmic → OrdinaryIndexIsPrimePower → DiscOfPole → GenusThreeUnramifiedMembers)
end ProPGrothendieck.CurveTowers.X.P
