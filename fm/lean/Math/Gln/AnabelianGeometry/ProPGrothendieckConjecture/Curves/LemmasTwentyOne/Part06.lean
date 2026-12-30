import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q)
def mv (d : Y.Q) (V : ValuationSubring T.KK) : ValuationSubring T.KK := V.comap (T.af d).symm.toRingHom
def PlaceRelationOverLayer (U : Subgroup Y.Q) (V V' : ValuationSubring T.KK) : Prop := ∃ d ∈ U, mv T d V = V'
def IsUnramifiedAtPlace (y : T.KK) (V : ValuationSubring T.KK) : Prop := ∀ d, mv T d V = V → T.af d y = y
def EllipticElementCondition (a : T.KK) : Prop := ∃ c, a = algebraMap (Qb p) _ c
variable (t t' : Y.Q →* Multiplicative ℤ_[p])
def IsUnramifiedClassBasis : Prop := IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1 ∧ Continuous t ∧ Continuous t' ∧ Function.Surjective (t.prod t') ∧ t.ker ⊓ t'.ker = (Subgroup.closure {d | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ mv T d V = V}).topologicalClosure
def TowerLevelSubgroup (a k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup.comap t ⊓ (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap t'
structure El where
  D : Derivation (Qb p) T.KK T.KK
  O : ValuationSubring T.KK
  E : Fin 3 → ValuationSubring T.KK
  x : Subgroup Y.Q → T.KK
  (u w : Subgroup Y.Q → ValuationSubring T.KK → Qb p)
variable {T} (e : El T) (U : Subgroup Y.Q)
def El.y : T.KK := e.D (e.x U) / 2
def El.f : Cubic (Qb p) := ⟨1, -e.u U (e.E 1) - e.u U (e.E 2), e.u U (e.E 1) * e.u U (e.E 2), 0⟩
open Classical in
def El.φ (V : ValuationSubring T.KK) : T.KK := if PlaceRelationOverLayer T U e.O V then 0 else ph (e.x U) (e.y U) (algebraMap _ _ (e.u U V)) (algebraMap _ _ (e.w U V))
def El.EllipticSubgroupCondition (K : Subgroup Y.Q) : Prop := IsPlaceTrivialOnConstants (Qb p) e.O ∧ (∀ d a, e.D (T.af d a) = T.af d (e.D a)) ∧ ∀ U : OpenSubgroup Y.Q, K ≤ U → adjoin (Qb p) {e.x U, e.y U} = fx (Qb p) T.af U ∧ LiesOnCubicCurve ((e.f U).map (algebraMap _ _)) (e.x U) (e.y U) ∧
  e.x U ∉ e.O ∧ e.u U (e.E 0) = 0 ∧ (∀ i, IsPlaceTrivialOnConstants (Qb p) (e.E i) ∧ ¬ PlaceRelationOverLayer T U e.O (e.E i)) ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → V.valuation (e.x U - algebraMap _ _ (e.u U V)) < 1 ∧ V.valuation (e.y U - algebraMap _ _ (e.w U V)) < 1
end
def W1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) t t' O, IsUnramifiedClassBasis T t t' → IsPlaceTrivialOnConstants (Qb p) O → ∃ e : El T, e.O = O ∧ e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)
def ForAllEllipticLayerModels (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), (_ _ : Y.Q →* Multiplicative ℤ_[p]) → El T → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) t t' (e : El T), IsUnramifiedClassBasis T t t' → e.EllipticSubgroupCondition (t.ker ⊓ t'.ker) → R p Y T t t' e
def ForAllEllipticModels (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), El T → Subgroup Y.Q → Prop) : Prop := ForAllEllipticLayerModels fun p _ Y T t t' e => ∀ U : OpenSubgroup Y.Q, t.ker ⊓ t'.ker ≤ U → R p Y T e U.toSubgroup
def W2 : Prop := ForAllEllipticModels fun p _ _ T e U => (∀ u w, LiesOnCubicCurve (e.f U) u w ↔ ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ ¬ PlaceRelationOverLayer T U e.O V ∧ e.u U V = u ∧ e.w U V = w) ∧
  (∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → ¬ PlaceRelationOverLayer T U e.O V → ¬ PlaceRelationOverLayer T U e.O V' → (PlaceRelationOverLayer T U V V' ↔ e.u U V = e.u U V' ∧ e.w U V = e.w U V')) ∧ ∀ d, (∀ V, IsPlaceTrivialOnConstants (Qb p) V → (PlaceRelationOverLayer T U V (mv T d V) ↔ d ∈ U) ∧ EllipticElementCondition T (T.af d (e.φ U V) - e.φ U (mv T d V) + e.φ U (mv T d e.O))) ∧
    (d ∉ U → ∀ V, V = mv T d e.O → e.u U (mv T d⁻¹ e.O) = e.u U V ∧ e.w U (mv T d⁻¹ e.O) = -e.w U V ∧ T.af d (e.x U) = e.φ U V ^ 2 - e.x U - algebraMap _ _ (e.u U V + (e.f U).b) ∧ T.af d (e.y U) = -e.y U - e.φ U V * (T.af d (e.x U) - e.x U))
def W3 : Prop := ForAllEllipticModels fun p _ _ T e U => ∀ d n U', n ≠ 0 → (∀ i, d ^ i ∈ U ↔ n ∣ i) → U' = U ⊔ Subgroup.zpowers d → EllipticElementCondition T (∑ i ∈ range n, T.af (d ^ i) (e.x U) - e.x U') ∧
  ∏ i ∈ range n, T.af (d ^ i) (e.y U) = (∏ i ∈ Ico 1 n, e.w U (mv T (d ^ i) e.O)) • e.y U' ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → EllipticElementCondition T (∑ i ∈ range n, T.af (d ^ i) (e.φ U V) - e.φ U' V) ∧ (¬ PlaceRelationOverLayer T U' e.O V →
    ∏ i ∈ range n, (T.af (d ^ i) (e.x U) - algebraMap _ _ (e.u U V)) = (∏ i ∈ Ico 1 n, (e.u U (mv T (d ^ i) e.O) - e.u U V)) • (e.x U' - algebraMap _ _ (e.u U' V)))
def W4 : Prop := ForAllEllipticLayerModels fun p _ _ T t t' e => ∀ a k U U', U = TowerLevelSubgroup t t' a k → U' = TowerLevelSubgroup t t' (a + 1) (k + 1) → (∀ i, e.u U (e.E i) = p ^ 2 * e.u U' (e.E i)) ∧
  ∀ d ∉ U, e.u U (mv T d e.O) = p ^ 2 * e.u U' (mv T (d ^ p) e.O) ∧ e.w U (mv T d e.O) = p ^ 3 * e.w U' (mv T (d ^ p) e.O)
def W5 : Prop := ForAllEllipticModels fun p _ _ T e U => ∀ m, ∀ y ≠ 0, y ^ p ^ m ∈ fx (Qb p) T.af U → ∃ (n : ℕ) (V : Fin n → ValuationSubring T.KK) (k : Fin n → ℤ), ∑ i, k i = 0 ∧ EllipticElementCondition T (p ^ m * e.D y / y - ∑ i, k i * e.φ U (V i)) ∧
  (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ((p : ℤ) ^ m ∣ k i ↔ IsUnramifiedAtPlace T y (V i)) ∧ ∀ j, PlaceRelationOverLayer T U (V i) (V j) → i = j) ∧ ∀ W, IsPlaceTrivialOnConstants (Qb p) W → IsUnramifiedAtPlace T y W ∨ ∃ i, PlaceRelationOverLayer T U (V i) W
def W6 : Prop := ForAllEllipticModels fun p _ _ T e U => ∀ γ : RingAut T.KK, (∀ a, EllipticElementCondition T (γ a) ↔ EllipticElementCondition T a) → γ (e.x ⊤) = e.x ⊤ → γ (e.y ⊤) = e.y ⊤ → (∀ a, γ a ∈ fx (Qb p) T.af U ↔ a ∈ fx (Qb p) T.af U) → γ (e.x U) ∉ e.O → γ (e.x U) = e.x U ∧ γ (e.y U) = e.y U
def SizesInStep : Prop := F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (ζ : Qb p) (y : F) (w : ℝ) L' (σ : F ≃ₐ[L] F), σ y = ζ • y → IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → y ≠ 0 → y ^ p ∈ L → w * v (D s) = v (p * D y / y) → L' = L⟮y⟯.restrictScalars (Qb p) → ∃ s', IsSmoothWithCoordinate v D L' s' ∧
  (w * p ≤ 1 → v (D s') ^ p ≤ p * v (D s) ^ p) ∧ (1 < w * p → v (D y / y) ^ p = w * v (D s') ^ p ∧ ∀ a ∈ L', v (σ a - a - (ζ - 1) • D a / (D y / y)) * w ^ 2 ≤ ‖ζ - 1‖ ^ 2 * v a)
def BestShiftCoordinate : Prop := F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (f : Cubic (Qb p)) (x y : F), IsSmoothWithCoordinate v D L s → LiesOnCubicCurve (f.map (algebraMap _ _)) x y → adjoin (Qb p) {x, y} = L → ∃ a b : Qb p, IsSmoothWithCoordinate v D L (b⁻¹ • (x - algebraMap (Qb p) F a)) ∧ (∀ c : Qb p, ‖b‖ ≤ v (x - algebraMap (Qb p) F c)) ∧
  ∀ (B : ℝ) u w, 1 ≤ B → v x ≤ B → ‖f.b‖ ≤ B → ‖f.c‖ ≤ B → ‖f.d‖ ≤ B → LiesOnCubicCurve f u w → ∃ c : Qb p, v (ph x y (algebraMap _ _ u) (algebraMap _ _ w) - algebraMap _ _ c) * ‖b‖ ≤ B ^ 2
def SmallTranslationNearOrigin : Prop := F.ForAllDerivationFields fun p _ F _ _ v _ _ => ∀ (f : Cubic (Qb p)) (x y : F) (ξ η δ : Qb p) (ε : ℝ), LiesOnCubicCurve (f.map (algebraMap _ _)) x y → LiesOnCubicCurve f ξ η → x ≠ 0 → (∀ c : Qb p, v (x - algebraMap (Qb p) F c) = max (v x) ‖c‖) → ε < 1 → δ ≠ 0 → ‖δ‖ * v y ≤ ε * v x →
  (∀ i : ℤˣ, v (ph x y (algebraMap (Qb p) F ξ) (algebraMap (Qb p) F (i • η)) ^ 2 - 2 * x - algebraMap (Qb p) F (ξ + f.b) - i • (2 * δ) • y) ≤ ε * ‖δ‖ * v y) → v x * ‖δ‖ ^ 2 ≤ ε → ‖ξ * δ ^ 2 - 1‖ ≤ ε ∧ ‖η * δ ^ 3 - 1‖ ≤ ε
def DerivationPthPower : Prop := F.ForAllDerivationFields fun p _ _ _ _ v D L => ∀ s, ∀ f ∈ L, ∀ (ε B : ℝ), IsSmoothWithCoordinate v D L s → 1 ≤ B → v (D s) ≤ B → (p : ℝ)⁻¹ ≤ ε → ε < 1 → v (D f / f - 1) ≤ ε → ∀ a ∈ L, v (D^[p] a - D a) ≤ ε * B ^ (2 * p) * v a
def ForAllValuedEllipticModels (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), (_ _ : Y.Q →* Multiplicative ℤ_[p]) → El T → AbsoluteValue T.KK ℝ → (ℕ → Qb p) → Prop) : Prop := ForAllEllipticLayerModels fun p _ Y T t t' e => ∀ (v : AbsoluteValue T.KK ℝ) (ζ : ℕ → Qb p),
  IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T t t' e v ζ
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} (t t' : Y.Q →* Multiplicative ℤ_[p]) (e : El T) (v : AbsoluteValue T.KK ℝ) (ζ α : ℕ → Qb p)
def PeriodApproximationCondition (c : Qb p) (r : ℝ) : Prop := IsLeadApproximation T v e.D ζ (t.comp (⊤ : Subgroup _).subtype) (algebraMap _ _ c) r
def TendsToPeriod : Prop := (∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s) ∧ α 0 ≠ 0 ∧ ∀ a, ‖α a‖ = ‖α 0‖ * p ^ a ∧ PeriodApproximationCondition t e v ζ (p ^ a * α a) (‖α 0‖ / p ^ (a + 1))
def us (k : ℕ) (V : ValuationSubring T.KK) (a : ℕ) : Qb p := e.u (TowerLevelSubgroup t t' a k) V / α a ^ 2
def ws (k : ℕ) (V : ValuationSubring T.KK) (a : ℕ) : Qb p := e.w (TowerLevelSubgroup t t' a k) V / α a ^ 3
def AreApartOnHighLevels (k : ℕ) (V V' : ValuationSubring T.KK) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ IsPlaceTrivialOnConstants (Qb p) V' ∧ ∀ᶠ a in atTop, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) V V'
end
def EllipticPeriodsLemma : Prop := ForAllValuedEllipticModels fun _ _ _ T t t' e v ζ => ∀ s, IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s → (∀ r > 0, ∃ c, PeriodApproximationCondition t e v ζ c r) ∧ ¬ ∀ r > 0, PeriodApproximationCondition t e v ζ 0 r ∧ PeriodApproximationCondition t' e v ζ 0 r
def SizesBecomeSmall : Prop := ForAllValuedEllipticModels fun _ _ _ T t t' e v ζ => ∀ α k, TendsToPeriod t e v ζ α → ∀ β > (1 : ℝ), ∀ᶠ a in atTop, ∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s ∧ v (e.D s) ≤ β * ‖α a‖
def OneStepIsFrobenius : Prop := ∀ q : ℕ, ∃ β > (1 : ℝ), ∃ c : ℝ, ForAllValuedEllipticModels fun p _ _ T t t' e v ζ => p = q → (p : ℝ)⁻¹ ≤ c ∧ c < ‖ζ 2 - 1‖ ∧ ∀ α k a s u w, TendsToPeriod t e v ζ α → IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s → v (e.D s) ^ 2 ≤ β * ‖α a‖ ^ 2 → u = us t t' e α k → w = ws t t' e α k →
  (∃ s', IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' (a + 1) k)) s' ∧ (v (e.D s') / ‖α (a + 1)‖) ^ p = v (e.D s) / ‖α a‖) ∧ (∀ i, ‖u (e.E i) a‖ ≤ β) ∧ (∀ d ∈ TowerLevelSubgroup t t' a k, d ∉ TowerLevelSubgroup t t' (a + 1) k → ‖u (mv T d e.O) (a + 1)‖ * ‖ζ 1 - 1‖ ^ 2 = 1) ∧
  ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V → (β < ‖u V a‖ → ‖u V (a + 1)‖ ^ p = ‖u V a‖ ∨ p ^ 2 * ‖u V (a + 1)‖ ≤ ‖u V a‖ ∧ p ^ 2 ≤ ‖u V a‖) ∧ (‖u V a‖ ≤ β → ‖u V (a + 1) ^ p - u V a‖ ≤ c ∧ ‖w V (a + 1) ^ p - w V a‖ ≤ c ∧
    ∀ V' δ, IsPlaceTrivialOnConstants (Qb p) V' → ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V' → ‖u V' a‖ ≤ β → δ = ‖u V (a + 1) - u V' (a + 1)‖ → ‖u V a - u V' a‖ ≤ δ * max δ c ^ (p - 1))
def L1 : Prop := ForAllValuedEllipticModels fun p _ _ T t t' e v ζ => ∀ α k u w, TendsToPeriod t e v ζ α → u = us t t' e α k → w = ws t t' e α k → (∀ V, AreApartOnHighLevels t t' k e.O V → IsCompatibleSequence (u V) ∧ IsCompatibleSequence (w V) ∧ ∀ V', AreApartOnHighLevels t t' k e.O V' → AreApartOnHighLevels t t' k V V' →
  ∃ δ > (0 : ℝ), ∀ᶠ a in atTop, δ ≤ max ‖u V a - u V' a‖ ‖w V a - w V' a‖ ^ p ^ a) ∧ ∀ d, t d = ofAdd 1 → t' d = 1 → ∀ᶠ s in atTop, ∀ a > s, ‖u (mv T (d ^ p ^ s) e.O) a‖ * ‖ζ (a - s) - 1‖ ^ 2 = 1
def TowerWithMovingConstants : Prop := ForAllValuedEllipticModels fun p _ Y T t t' e v ζ => ∀ s n (V : Fin n → ValuationSubring T.KK), IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s → (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ∀ j, PlaceRelationOverLayer T (t.ker ⊓ t'.ker) (V i) (V j) → i = j) →
  ∃ (τ τ' : Y.Q →* Multiplicative ℤ_[p]) (α : ℕ → Qb p) (σ : Y.Q), IsUnramifiedClassBasis T τ τ' ∧ TendsToPeriod τ e v ζ α ∧ τ σ = 1 ∧ τ' σ = ofAdd 1 ∧ (∀ i j, i ≠ j → AreApartOnHighLevels τ τ' 0 (V i) (V j)) ∧
    ¬ ∃ m ≠ 0, ∀ W ∈ insert (mv T σ e.O) (Set.range e.E), Tendsto (fun a => ‖us τ τ' e α 2 W a ^ p ^ m - us τ τ' e α 2 W a‖ ^ p ^ a) atTop (nhds 0)
def FieldsOfDefinitionLemma : Prop := ForAllEllipticLayerModels fun p _ _ T t t' e => ∀ N σ, IsModelSubfield T N → t σ = 1 → t' σ = ofAdd 1 → ∃ H, LimitFieldCondition H ∧ (∀ a ≥ 2, ∀ g ∈ H a, ∀ W ∈ Set.range (fun j : ℕ => mv T (σ ^ j) e.O) ∪ Set.range e.E, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 2) e.O W → g (e.u (TowerLevelSubgroup t t' a 2) W) = e.u (TowerLevelSubgroup t t' a 2) W) ∧
  ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ (J : ℕ → OpenSubgroup _) (C : ℕ), Antitone J ∧ (∀ s n, s ≤ n → (J s).toSubgroup.relIndex (H n).toSubgroup ≤ C * p ^ s) ∧ ∀ a ≥ 2, ∀ g ∈ H a ⊓ J a, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 2) e.O V → g (e.u (TowerLevelSubgroup t t' a 2) V) = e.u (TowerLevelSubgroup t t' a 2) V
def OfW : Prop := (W2 → W3 ∧ W4 ∧ W5 ∧ (W3 → W6 ∧ (W6 → FieldsOfDefinitionLemma))) ∧ (T.K.SL → SizesInStep) ∧ (T.K.SmoothLayersFormModPower → SizesInStep → BestShiftCoordinate → SizesBecomeSmall ∧ (W2 → W4 → W5 → EllipticPeriodsLemma) ∧ (W2 → W3 → SmallTranslationNearOrigin → OneStepIsFrobenius)) ∧ (W2 → SizesBecomeSmall → OneStepIsFrobenius → L1 ∧ (EllipticPeriodsLemma → L1 → TowerWithMovingConstants))
end ProPGrothendieck.CurveTowers.U.W
