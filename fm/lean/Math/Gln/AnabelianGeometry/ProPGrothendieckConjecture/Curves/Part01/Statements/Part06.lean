import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.M (HasConjugateTails)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
structure Su (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  g : ℕ
  nn : Subgroup Q → ℕ
  odd : p ≠ 2
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : (∀ O, 2 ≤ nn O) ∧ Subgroup.center Q = ⊥ ∧ ∃ s : Finset Q, Dense (Subgroup.closure (s : Set Q) : Set Q)
attribute [instance] Su.q1 Su.q2 Su.q3 Su.q4 Su.q5 Su.q6
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def CentralizerFixesRootsOfUnity : Prop := ∀ σ : RingAut T.KK, (∀ q, Commute σ (T.af q)) → ∀ (c : T.KK) k, c ^ p ^ k = 1 → σ c = c
def DistinguishedElements : Set Y.Q := {d | ∀ a, v a ≤ 1 → v (T.af d a - a) < 1}
def IsOrdinaryFrame (x : T.KK) (O : Subgroup Y.Q) : Prop := Gd v D (fx (Qb p) T.af O) x ∧ (∀ d a, v (T.af d a) = v a) ∧ (∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Gd v D (fx (Qb p) T.af U) x) ∧
  (∀ S : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ DistinguishedElements T v) → ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = DistinguishedElements T v ∧ t.range ≤ S) ∧ (∀ W d, IsSpecialFibrePoint₂ p v W → (∀ a, T.af d a ∈ W ↔ a ∈ W) → d ∈ DistinguishedElements T v) ∧
  ∀ (σ : RingAut T.KK) f, (∀ q, Commute σ (T.af q)) → (∀ a, v (σ a) = v a) → (∀ a, v a ≤ 1 → v (σ a - T.af f a) < 1) → f ∈ DistinguishedElements T v
def IsModelSubfield (N : Subfield T.KK) : Prop := (∃ B : Finset T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤ ∧ Normal N T.KK
end
def CoverCharacterCondition {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (N : Subfield T.KK) (O : Subgroup Y.Q) (ψ : O →* ℂ_[p]) : Prop := ∃ (d : O) (m : ℕ), IsPrimitiveRoot (ψ d) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧
  HasConjugateTails {τ | (∀ a ∈ N, τ a = a) ∧ ∀ q, Commute τ (T.af q)} (fx (Qb p) T.af (ψ.ker.map O.subtype)) (T.af d) m (Y.nn O)
def ForAllCoversWithEndomorphism (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) t x, IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    IsRetractionOfRank Y.g t → (∀ d a, v (T.af d a) = v a) → (∀ d, t d = 1 ↔ ∀ a, v a ≤ 1 → v (T.af d a - a) < 1) → IsSmoothWithCoordinate v D (fx _ T.af ⊤) x → D x = 1 → R p Y T v D ζ t
def LayersAreSmooth : Prop := ForAllCoversWithEndomorphism fun _ _ Y T v D _ t => (∀ d a, D (T.af d a) = T.af d (D a)) ∧ ∀ O : OpenSubgroup Y.Q, (∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s) ∧ ∀ O' ≤ O, O.toSubgroup ⊓ t.ker ≤ O' → ∀ s, IsSmoothWithCoordinate v D (fx _ T.af O) s → IsSmoothWithCoordinate v D (fx _ T.af O') s
def OrdinaryKummerFormExists : Prop := ForAllCoversWithEndomorphism fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) s m, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af O) s → (∃ y, Km T ζ e m y) ∧ ∀ r, (∀ y, Km T ζ e m y → v (p ^ m * D s) < r → IsLeadApproximation T v D ζ e (p ^ m * D y / y) r) ∧
  ((∀ d : O.toSubgroup, t d = 1 → e d = 1) → 0 < r → IsLeadApproximation T v D ζ e 0 r)
def OrdinaryDivisionLemma : Prop := ForAllCoversWithEndomorphism fun p _ Y T v D ζ _ => ∀ (O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ξ', IsLeadApproximation T v D ζ e ξ 1 → IsLeadApproximation T v D ζ e' ξ' 1 → (∀ a b : ℤ, v (a * ξ + b * ξ') = max (v (a : T.KK)) (v (b : T.KK))) →
  ∀ᶠ j in atTop, ∀ (V : Subgroup Y.Q) s, (∀ d, d ∈ V ↔ ∃ o : O.toSubgroup, o = d ∧ (p : ℤ_[p]) ^ j ∣ (e o).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' o).toAdd) → IsSmoothWithCoordinate v D (fx _ T.af V) s → ‖ζ 1 - 1‖ ^ p * v (p ^ j * D s) ^ 2 < 1
def LeadingTermsFormGroup : Prop := ForAllCoversWithEndomorphism fun _ _ _ T v D ζ t => 0 ∈ LeadSet T v D ζ t ∧ ∀ ξ ∈ LeadSet T v D ζ t, (∀ μ, v (μ - ξ) < 1 → μ ∈ LeadSet T v D ζ t) ∧ ∀ ξ' ∈ LeadSet T v D ζ t, ξ - ξ' ∈ LeadSet T v D ζ t
def TracesStatement : Prop := ForAllCoversWithEndomorphism fun p _ Y T v D ζ t => ∀ (H : Subgroup t.range) (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ, H.Normal → IsOpen (H : Set t.range) → (∀ d ∈ H, d.1 ∈ O) → v ξ ≤ 1 → IsLeadApproximation T v D ζ e ξ 1 →
  ∑ᶠ q : t.range ⧸ H, T.af q.out ξ ∈ LeadSet T v D ζ t
def ForAllCoversWithDerivation (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x,
  CentralizerFixesRootsOfUnity T → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → x ∈ fx (Qb p) T.af ⊤ → D x = 1 → R p Y T v D x
def ForAllCoverLayers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subgroup Y.Q → IntermediateField (Qb p) T.KK → Prop) : Prop :=
  ForAllCoversWithDerivation fun p _ Y T v D x => ∀ O : OpenSubgroup Y.Q, Gd v D (fx _ T.af O) x → R p Y T v D x O.toSubgroup (fx _ T.af O)
def OrdinaryDiscs : Prop := ForAllCoverLayers fun p _ _ T v D x _ L => (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ W, IsSpecialFibrePoint₂ p v W ∧ PlaceLiesInResidueDisc L x W V) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → ∃ (A : Subring T.KK) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set T.KK) = ModelLocalRing L x W ∧ IsParameterAt L W s ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s.1 - algebraMap _ _ c) ∈ A
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (W : ValuationSubring T.KK) (s : T.KK)
def OrdinaryDiscRegularFunctions : Set T.KK := {a | ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (c • a)}
def IsOrdinaryDiscPoint (z : T.KK → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ b ∈ OrdinaryDiscRegularFunctions T x W, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, W.valuation a < 1 → ‖z a‖ < 1
structure IsUnbranchedDiscParameter : Prop where
  pt : IsSpecialFibrePoint₂ p v W
  pa : s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W s
  ur : ∀ V d, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → (∀ a, T.af d a ∈ V ↔ a ∈ V) → d = 1
def ty (z : T.KK → ℂ_[p]) (a : T.KK) (n : ℕ) : ℂ_[p] := z ((fun b => D b / D s)^[n] a) / n.factorial
variable {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p])
variable (O) in
def LiesOnSameSheet (z z' : T.KK → ℂ_[p]) : Prop := IsOrdinaryDiscPoint T x W z ∧ IsOrdinaryDiscPoint T x W z' ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → HasSum (fun n => ty T D s z a n * (z' s - z s) ^ n) (z' a)
def IsOrdinaryFormApproximation (a : T.KK) (r : ℝ) : Prop := a ∈ OrdinaryDiscRegularFunctions T x W ∧ a ∈ fx (Qb p) T.af O ∧ IsLeadApproximation T v D ζ l (a * D s) r
def IsOrdinarySimpleZero (z : T.KK → ℂ_[p]) : Prop := IsUnbranchedDiscParameter T v x W s ∧ IsOrdinaryDiscPoint T x W z ∧ (∀ a r, IsOrdinaryFormApproximation T v D x ζ W s l a r → ‖z a‖ ≤ r) ∧ ∃ δ > 0, ∃ r, ∀ a, 0 < r ∧ (IsOrdinaryFormApproximation T v D x ζ W s l a r → δ ≤ ‖z (D a / D s)‖)
def MovesPointTo (σ : RingAut T.KK) (z z' : T.KK → ℂ_[p]) : Prop := ∃ g : padicAbsGaloisGroup p, (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z' (σ a) = g • z a
def OrdinaryTowerAutomorphisms (N : Subfield T.KK) : Set (RingAut T.KK) := {τ | (∀ a ∈ N, τ a = a) ∧ (∀ q, Commute τ (T.af q)) ∧ ∀ a, v (τ a) = v a}
def OrdinaryAutomorphismCondition (σ : RingAut T.KK) : Prop := ∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1
def HasOrdinaryZeroOrbit (N : Subfield T.KK) (R : O → O → Prop) : Prop := Continuous l ∧ ∃ (W : Fin (Y.nn O) → _) (s : _ → _) (z : _ → _), ∀ i, IsOrdinarySimpleZero T v D x ζ (W i) (s i) l (z i) ∧ ∀ k,
  (∃ σ ∈ OrdinaryTowerAutomorphisms T v N, ∃ κ : O, σ '' OrdinaryDiscRegularFunctions T x (W i) = OrdinaryDiscRegularFunctions T x (W k) ∧ MovesPointTo T x (W i) σ (z i) (z k ∘ T.af κ)) ∧ (i ≠ k → ∃ σ ∈ OrdinaryTowerAutomorphisms T v N, OrdinaryAutomorphismCondition T v σ ∧ ∃ κ : _ → O, (∀ j, σ '' OrdinaryDiscRegularFunctions T x (W j) = OrdinaryDiscRegularFunctions T x (W j) ∧ MovesPointTo T x (W j) σ (z j) (z j ∘ T.af (κ j))) ∧ R (κ i) (κ k))
end
def AW (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop := ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q),
  Gd v D (fx _ T.af ⊤) x → (∀ d a, v (T.af d a) = v a) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D x ζ O.toSubgroup
def OrdinaryDiscPointsLemma : Prop := AW fun p _ _ T v D x _ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, D a / D s ∈ OrdinaryDiscRegularFunctions T x W) ∧ (∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsOrdinaryDiscPoint T x W z ∧ z s = c) ∧ (∀ a, a ∈ OrdinaryDiscRegularFunctions T x W ↔ ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → a ∈ V) ∧
  ∀ z, IsOrdinaryDiscPoint T x W z → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, ‖z a‖ ≤ v a) ∧ (∀ d, (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O) ∧ ∀ z', IsOrdinaryDiscPoint T x W z' → (z' s = z s → ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, z' a = z a) ∧
    ((∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → z' a = z a) → ∃ d ∈ O, ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z' a = z (T.af d a))
def SheetsOfOneRadius : Prop := AW fun p _ _ T v D x _ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ ρ > (0 : ℝ), ∀ z, IsOrdinaryDiscPoint T x W z → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) ∧
  ∀ c : ℂ_[p], ‖c‖ < ρ → ∃ z', LiesOnSameSheet T D x W s O z z' ∧ z' s = z s + c
def RemovalOfPoles : Prop := AW fun p _ _ T v D x ζ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ (l : O →* Multiplicative ℤ_[p]) m y, Continuous l → Km T ζ l m y → ∃ a, IsOrdinaryFormApproximation T v D x ζ W s l a (C / p ^ m) ∧ v a ≤ C ∧ ∀ z, IsOrdinaryDiscPoint T x W z →
  ∃ g ∈ fx (Qb p) T.af O, ∀ f, f = (g * y) ^ p ^ m → f ∈ OrdinaryDiscRegularFunctions T x W ∧ z f ≠ 0 ∧ ∀ n, ‖PowerSeries.coeff n (PowerSeries.mk (ty T D s z (D f / D s)) * (PowerSeries.mk (ty T D s z f))⁻¹) - ty T D s z a n‖ * ρ ^ n ≤ C / p ^ m
def OrdinaryKummerRootsExist : Prop := AW fun p _ _ T v _ _ ζ O => ∀ m, (∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∃ y, Km T ζ l m y) ∧ ∀ N, ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, σ (algebraMap _ _ (ζ m)) = algebraMap _ _ (ζ m)
def OrdinaryDiscEquivariance : Prop := AW fun p _ _ T v D x ζ O => ∀ N W s (g : padicAbsGaloisGroup p), ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, IsUnbranchedDiscParameter T v x W s → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∃ W', IsUnbranchedDiscParameter T v x W' (σ s) ∧ σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' ∧ ∀ a, σ a ∈ W' ↔ a ∈ W) ∧
  ∀ W' s' z, IsUnbranchedDiscParameter T v x W' s' → σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' → IsOrdinaryDiscPoint T x W z → (∃ z', IsOrdinaryDiscPoint T x W' z' ∧ MovesPointTo T x W σ z z') ∧ ∀ z', MovesPointTo T x W σ z z' → (∀ c : Qb p, z' (algebraMap _ _ c) = c) → IsOrdinaryDiscPoint T x W' z' ∧
    (∀ l : O →* Multiplicative ℤ_[p], Continuous l → IsOrdinarySimpleZero T v D x ζ W s l z → IsOrdinarySimpleZero T v D x ζ W' s' l z') ∧ ∀ u u', IsOrdinaryDiscPoint T x W u → MovesPointTo T x W σ u u' → ‖u' s' - z' s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameSheet T D x W s O z u → LiesOnSameSheet T D x W' s' O z' u'
def OrdinaryZerosMoveWithClass : Prop := AW fun p _ _ T v D x ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z, Continuous l → IsOrdinarySimpleZero T v D x ζ W s l z → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ e : O →* Multiplicative ℤ_[p], Continuous e →
  ∃ z', LiesOnSameSheet T D x W s O z z' ∧ ‖z' s - z s‖ ≤ C / p ^ k ∧ IsOrdinarySimpleZero T v D x ζ W s (l * e ^ p ^ k) z' ∧ ∀ z'', LiesOnSameSheet T D x W s O z z'' → ‖z'' s - z s‖ < ρ → IsOrdinarySimpleZero T v D x ζ W s (l * e ^ p ^ k) z'' → z'' s = z' s
def N7 : Prop := AW fun p _ _ T v D x ζ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ C : ℕ, ∀ N (l : O →* Multiplicative ℤ_[p]) z z' (k : ℕ) (κ κ' : O), ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, Continuous l → LiesOnSameSheet T D x W s O z z' → ‖z' s - z s‖ * p ^ (k + C) ≤ 1 → σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W →
  MovesPointTo T x W σ z (z ∘ T.af κ) → MovesPointTo T x W σ z' (z' ∘ T.af κ') → (p : ℤ_[p]) ^ k ∣ (l κ').toAdd - (l κ).toAdd ∧ (IsOrdinarySimpleZero T v D x ζ W s l z → (p : ℤ_[p]) ^ (2 * k) ∣ (l κ').toAdd - (l κ).toAdd)
def OrdinaryDiscAuxiliaryLemma : Prop := AW fun p _ _ T v D x ζ O => ∀ N (l : O →* Multiplicative ℤ_[p]), (HasOrdinaryZeroOrbit T v D x ζ l N fun a b => ∃ e : O →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ e b) → ∃ (l₀ : O →* Multiplicative ℤ_[p]) (k : ℕ), Continuous l₀ ∧
  ∀ e : O →* Multiplicative ℤ_[p], Continuous e → (∀ y, (p : ℤ_[p]) ^ k ∣ (e y).toAdd - (l₀ y).toAdd) → HasOrdinaryZeroOrbit T v D x ζ e N fun a b => e a ≠ e b
def OrdinaryTailsAtZeros : Prop := AW fun p _ _ T v D x ζ O => ∀ N (l : O →* Multiplicative ℤ_[p]), (HasOrdinaryZeroOrbit T v D x ζ l N fun a b => l a ≠ l b) → ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) ψ, IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → CoverCharacterCondition T N O ψ
open Polynomial
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def OrdinaryCyclicTowerLevel (k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ
def OrdinaryLevelSet (k : ℕ) : Set Y.Q := DistinguishedElements T v ∩ OrdinaryCyclicTowerLevel τ k
def OrdinaryFunctionCondition (m : T.KK) : Prop := v m = 1 ∧ ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ m = p * D y / y
def IsOrdinaryPointOver (z : T.KK → ℂ_[p]) : Prop := IsOrdinaryDiscPoint T x W z ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, (∀ d ∈ DistinguishedElements T v, T.af d a = a) → W.valuation a < 1 → ‖z a‖ < 1
def IsOrdinaryLevelParameter (k : ℕ) (u : T.KK) : Prop := k ≠ 0 ∧ Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k u ∧ u ∈ OrdinaryDiscRegularFunctions T x W ∧ u⁻¹ ∈ OrdinaryDiscRegularFunctions T x W ∧ W.valuation (u - 1) < 1
def th (u a : T.KK) : T.KK := u * D a / D u
def OrdinaryPointRelation (z z' : T.KK → ℂ_[p]) : Prop := ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z a = z' a
def KeepsOrdinaryDiscAndPoints (σ : RingAut T.KK) : Prop := σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W ∧ ∀ z, IsOrdinaryPointOver T v x W z → ∃ z', IsOrdinaryPointOver T v x W z' ∧ MovesPointTo T x W σ z z'
def HasOrdinarySheetsOfRadius (N : Subfield T.KK) (P : Subgroup Y.Q) (b : ℕ) (u : T.KK) (η : ℝ) (r : (T.KK → ℂ_[p]) → (T.KK → ℂ_[p]) → Prop) : Prop := ∀ z, IsOrdinaryPointOver T v x W z → (∀ z', IsOrdinaryPointOver T v x W z' → OrdinaryPointRelation T x W z z' → r z z') ∧
  (∀ c, ‖c - z u‖ ≤ (p : ℝ) ^ (-η) → ∃ z', r z z' ∧ z' u = c) ∧ (∀ d ∈ OrdinaryLevelSet T v τ b, r z (z ∘ T.af d) ↔ d ∈ P) ∧ (∀ a ∈ OrdinaryDiscRegularFunctions T x W, (∀ d ∈ OrdinaryLevelSet T v τ b, d ∈ P → T.af d a = a) →
    ∃ c : ℕ → ℂ_[p], c 1 * z u = z (th T D u a) ∧ (∀ n, ‖c n‖ * (p : ℝ) ^ (-(η - 1 / p ^ b) * n) ≤ v a) ∧ ∀ z', r z z' → HasSum (fun n => c n * (z' u - z u) ^ n) (z' a)) ∧
  ∀ z', r z z' → IsOrdinaryPointOver T v x W z' ∧ r z' z ∧ (∀ z'', r z' z'' → r z z'') ∧ ‖z' u - z u‖ ≤ (p : ℝ) ^ (-η) ∧ (∀ d ∈ DistinguishedElements T v, r (z ∘ T.af d) (z' ∘ T.af d)) ∧
    ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, KeepsOrdinaryDiscAndPoints T v x W σ → ∀ y y', IsOrdinaryPointOver T v x W y → IsOrdinaryPointOver T v x W y' → MovesPointTo T x W σ z y → MovesPointTo T x W σ z' y' → r y y'
def IsOrdinaryCoordinateRoot (n : ℕ) (u : T.KK) (z : T.KK → ℂ_[p]) (ρ : Qb p) : Prop := ‖(ρ : ℂ_[p]) ^ p ^ n - (z u - 1)‖ ≤ (p : ℝ)⁻¹
def OrdinaryPointValueCondition (n : ℕ) (u : T.KK) (η : ℝ) (z : T.KK → ℂ_[p]) (w : Qb p) : Prop := IsOrdinaryPointOver T v x W z ∧ ∀ ρ, IsOrdinaryCoordinateRoot T n u z ρ → ValuationAtLeast₂ (ρ - w) η
def IsOrdinaryArtinSchreierCovering (j : ℕ) (u : T.KK) (ε : Y.Q → ℕ) (y : T.KK) (g a : ℕ → Qb p) (c : Qb p) : Prop := y ∈ OrdinaryDiscRegularFunctions T x W ∧ (∀ d ∈ OrdinaryLevelSet T v τ j, T.af d y = ζ 1 ^ ε d • y) ∧ 1 < ‖c‖ ∧ (∀ n, ‖a n‖ ≤ ‖c‖ ∧ ‖g n‖ ≤ 1) ∧ ‖g 0‖ = 1 ∧
  FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range g ∪ Set.range a)) ∧ ∀ z (A : ℂ_[p]), IsOrdinaryPointOver T v x W z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ 1 - 1) * A) → ‖A ^ p - A - ∑' n, a n * (z u - 1) ^ n‖ < 1
def OrdinaryPointActionCondition (r : (T.KK → ℂ_[p]) → (T.KK → ℂ_[p]) → Prop) (b : ℕ) (σ : RingAut T.KK) (z : T.KK → ℂ_[p]) (κ : Y.Q) : Prop := κ ∈ OrdinaryLevelSet T v τ b ∧ ∃ z', IsOrdinaryPointOver T v x W z' ∧ MovesPointTo T x W σ z z' ∧ r z' (z ∘ T.af κ)
def OrdinarySubgroupMapCondition (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b
end
def ForAllCoversWithCharacter (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → Prop) : Prop :=
  AW fun p _ Y T v D x ζ _ => ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) T₀ m, IsOrdinaryFrame T v D x ⊤ → OrdinaryFunctionCondition T v D m → IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1 → T₀ ∈ DistinguishedElements T v → τ T₀ = ofAdd 1 → R p Y T v D x ζ τ T₀ m
def ForAllOrdinaryCyclicData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → ValuationSubring T.KK → T.KK → Prop) : Prop :=
  ForAllCoversWithCharacter fun p _ Y T v D x ζ τ T₀ m => ∀ W s, IsUnbranchedDiscParameter T v x W s → W.valuation (m / D s) = 1 → R p Y T v D x ζ τ T₀ m W s
def C2 : Prop := ForAllCoversWithCharacter fun p _ Y T v D _ ζ τ T₀ _ => ∀ (U : OpenSubgroup Y.Q) (u : ℕ → T.KK) b, DistinguishedElements T v ⊆ U → b ≠ 0 → (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1) → (∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ b ⊓ U), v (th T D (u b) a) ≤ v a ∧ ∀ i < b,
    v (T.af (T₀ ^ p ^ i) a - a - (ζ (b - i) - 1) • th T D (u b) a) ≤ ‖ζ (b - i) - 1‖ ^ 2 * v a)
def C3 : Prop := ForAllOrdinaryCyclicData fun p _ _ T v D x ζ τ _ _ W s => (∀ z, IsOrdinaryDiscPoint T x W z → (∃ d, IsOrdinaryPointOver T v x W (z ∘ T.af d)) ∧ (IsOrdinaryPointOver T v x W z → ∀ d, IsOrdinaryPointOver T v x W (z ∘ T.af d) ↔ d ∈ DistinguishedElements T v)) ∧ ∀ k ≠ 0, (∃ u, IsOrdinaryLevelParameter T x ζ τ W k u) ∧ ∀ u, IsOrdinaryLevelParameter T x ζ τ W k u →
  v u = 1 ∧ D s / D u ∈ OrdinaryDiscRegularFunctions T x W ∧ v (p ^ k * D u) = 1 ∧ (∀ c : ℂ_[p], ‖c - 1‖ < 1 ↔ ∃ z, IsOrdinaryPointOver T v x W z ∧ z u = c) ∧ (∀ z z', IsOrdinaryPointOver T v x W z → IsOrdinaryPointOver T v x W z' → ‖z s - z' s‖ = ‖z u ^ p ^ k - z' u ^ p ^ k‖ ∧
    (z u = z' u → ∃ d ∈ OrdinaryLevelSet T v τ k, OrdinaryPointRelation T x W z' (z ∘ T.af d))) ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, (∀ d ∈ OrdinaryLevelSet T v τ k, T.af d a = a) → ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧
      (v a ≤ 1 → W.valuation (a - algebraMap _ _ (c 0)) < 1) ∧ ∀ z, IsOrdinaryPointOver T v x W z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u))
def OrdinaryDiscAuxStatement : Prop := ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ _ _ W _ => ∀ P : OpenNormalSubgroup Y.Q, ∀ᶠ n : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ u N, IsOrdinaryLevelParameter T x ζ τ W b u → ∃ r, HasOrdinarySheetsOfRadius T v D x τ W N P.toSubgroup b u (n / p ^ b) r
def C4 : Prop := AW fun p _ _ T v D x _ _ => ∀ N (B : Finset T.KK) (S : Finset (ValuationSubring T.KK)) (K₀ : IntermediateField ℚ_[p] (Qb p)), IsModelSubfield T N → IsOrdinaryFrame T v D x ⊤ → (∀ W ∈ S, ∃ s, IsUnbranchedDiscParameter T v x W s) → FiniteDimensional ℚ_[p] K₀ →
  ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK)) (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ ∀ σ : Z, σ.1 ∈ OrdinaryTowerAutomorphisms T v N ∧ OrdinaryAutomorphismCondition T v σ ∧ (∀ a ∈ B, σ.1 a = a) ∧
    (∀ W ∈ S, KeepsOrdinaryDiscAndPoints T v x W σ) ∧ ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
def C7 : Prop := ForAllOrdinaryCyclicData fun p _ Y T v _ x ζ τ _ _ W _ => ∀ (P : OpenNormalSubgroup Y.Q) k j u (ε : Y.Q → ℕ), k + 3 ≤ j → IsOrdinaryLevelParameter T x ζ τ W j u → (∀ a ∈ OrdinaryLevelSet T v τ k, (a ∈ P → p ∣ ε a) ∧ ∀ b ∈ OrdinaryLevelSet T v τ k, ε (a * b) ≡ ε a + ε b [MOD p]) →
  (∃ a ∈ DistinguishedElements T v, τ a = 1 ∧ ¬ p ∣ ε a) → ∃ y g a n, IsOrdinaryArtinSchreierCovering T v x ζ τ W j u ε y g a (a n) ∧ ¬ p ∣ n ∧ ‖a n‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)
def OrdinaryCharacterAtRoot : Prop := ForAllOrdinaryCyclicData fun p _ _ T v D x ζ τ _ _ W _ => ∀ N P (j b n e M : ℕ) u U r K₁ K ϖ ε y g a c (μ : ℝ), j ≤ b → IsOrdinaryLevelParameter T x ζ τ W j u → IsOrdinaryLevelParameter T x ζ τ W b U → HasOrdinarySheetsOfRadius T v D x τ W N P b U (n / p ^ b) r → LocalFieldPairCondition K₁ K e (b - j) ϖ → IsOrdinaryArtinSchreierCovering T v x ζ τ W j u ε y g a c →
  (∀ d ∈ OrdinaryLevelSet T v τ b, d ∈ P → p ∣ ε d) → (∀ i, g i ∈ K₁ ∧ a i ∈ K₁) → HasValuationEq c (-(M / e)) → M * p ^ j < n * e → (n + 3) * p < p ^ j → 0 < μ → ∃ (A : (Qb p)[X]) (t : ℕ → Qb p), (∀ i, A.coeff i ∈ K ∧ PadicElementCondition (t i) ∧
    ValuationAtLeast₂ (ϖ ^ M * A.coeff i - t i) (1 / (e * p ^ (b - j))) ∧ (i * μ ≤ 1 → ‖t i ^ p ^ (b - j) - ϖ ^ (M * p ^ (b - j)) * a i‖ < 1)) ∧ ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, ∀ (h : Qb p ≃ₐ[K] Qb p) z w κ Y', (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (h c)) →
      σ u = u → σ y = y → ValuationAtLeast₂ w μ → OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z w → h w = w → OrdinaryPointActionCondition T v x τ W r b σ z κ → Y' ^ p - Y' = A.eval w → ‖h Y' - Y' - ε κ‖ < 1
def OrdinarySheetsToOrbit : Prop := ForAllCoversWithCharacter fun p _ Y T v D x ζ τ _ m => ∀ N (H : OpenSubgroup Y.Q) (P : OpenNormalSubgroup Y.Q) (b A n : ℕ) (J : Type) [Finite J] (l : ↥(H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) →* Multiplicative ℤ_[p]) (W : J → _) (s U : _ → T.KK) (η : ℝ)
  (r : _ → _ → _ → Prop) (Z : Subgroup (RingAut T.KK)) (ρ : Z →* Equiv.Perm (Qb p)) (R : _ → Set (Qb p)) (a : _ → _ → Qb p → Prop) (𝓔 : Set (Y.Q → ℤ_[p])), Continuous l → P.toSubgroup ≤ H →
  (∀ q, ∃ o ∈ H.toSubgroup ⊓ τ.ker, o⁻¹ * q ∈ DistinguishedElements T v) → (∀ d ∈ OrdinaryLevelSet T v τ b, ∃ d' ∈ DistinguishedElements T v, τ d' = 1 ∧ d⁻¹ * d' ∈ P) → (∀ q : Y.Q, q ^ p ^ A ∈ H) → Y.nn (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) * p ^ b = Nat.card J * n * (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b).index →
  (∀ j k, ∃ Φ ∈ OrdinaryTowerAutomorphisms T v N, Φ '' OrdinaryDiscRegularFunctions T x (W j) = OrdinaryDiscRegularFunctions T x (W k) ∧ ∃ z z', ∃ w ∈ R j, ∃ w' ∈ R k, ∃ κ ∈ H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b, a j z w ∧ a k z' w' ∧ IsOrdinarySimpleZero T v D x ζ (W j) (s j) l z ∧ IsOrdinarySimpleZero T v D x ζ (W k) (s k) l z' ∧ MovesPointTo T x (W j) Φ z (z' ∘ T.af κ)) →
  1 < n → (∀ E ∈ 𝓔, OrdinarySubgroupMapCondition (OrdinaryCyclicTowerLevel τ b) E ∧ ∀ d ∈ P, d ∈ OrdinaryCyclicTowerLevel τ b → (p : ℤ_[p]) ^ (A + 2) ∣ E d) → (∃ E ∈ 𝓔, ∃ d ∈ OrdinaryLevelSet T v τ b, ¬ (p : ℤ_[p]) ∣ E d) →
  (∀ γ ∈ DistinguishedElements T v, τ γ = 1 → γ ∉ H → ∃ (E : _) (k : ℕ), ∃ o ∈ OrdinaryLevelSet T v τ b, OrdinarySubgroupMapCondition (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) E ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o ∧ ∀ d ∈ P, d ∈ OrdinaryCyclicTowerLevel τ b → (p : ℤ_[p]) ^ k ∣ E d) →
  (∀ j, IsUnbranchedDiscParameter T v x (W j) (s j) ∧ (W j).valuation (m / D (s j)) = 1 ∧ IsOrdinaryLevelParameter T x ζ τ (W j) b (U j) ∧ HasOrdinarySheetsOfRadius T v D x τ (W j) N P.toSubgroup b (U j) η (r j) ∧ (R j).ncard = n ∧
    (∀ σ : Z, σ.1 ∈ OrdinaryTowerAutomorphisms T v N ∧ OrdinaryAutomorphismCondition T v σ ∧ KeepsOrdinaryDiscAndPoints T v x (W j) σ ∧ ∀ k, (∀ w ∈ R j, ρ σ w = w) → ∀ w ∈ R k, ρ (σ ^ p) w = w) ∧ ∀ w ∈ R j, (∃ z, a j z w) ∧ (∀ w', w' ∈ R j ↔ ∃ σ, ρ σ w = w') ∧
      (∀ z, a j z w → IsOrdinaryPointOver T v x (W j) z ∧ (∀ w' ∈ R j, ∀ z', a j z' w' → (w' = w ↔ ∃ κ ∈ OrdinaryLevelSet T v τ b, r j z' (z ∘ T.af κ))) ∧ (∀ κ ∈ OrdinaryLevelSet T v τ b, a j (z ∘ T.af κ) w) ∧
        (∀ (σ : Z) z', IsOrdinaryPointOver T v x (W j) z' → MovesPointTo T x (W j) σ z z' → a j z' (ρ σ w)) ∧ ∃ z', r j z z' ∧ a j z' w ∧ IsOrdinarySimpleZero T v D x ζ (W j) (s j) l z' ∧ ∀ z'', r j z z'' → IsOrdinarySimpleZero T v D x ζ (W j) (s j) l z'' → z'' (U j) = z' (U j)) ∧
      (∀ ε : Y.Q → ZMod p, (∀ d ∈ OrdinaryLevelSet T v τ b, (d ∈ P → ε d = 0) ∧ ∀ d' ∈ OrdinaryLevelSet T v τ b, ε (d * d') = ε d + ε d') → (∃ d ∈ OrdinaryLevelSet T v τ b, ε d ≠ 0) → ∀ w' ∈ R j, w' ≠ w → ∃ σ : Z, (∀ y ∈ R j, ρ σ y = y) ∧
        ∀ z z' κ κ', a j z w → a j z' w' → OrdinaryPointActionCondition T v x τ (W j) (r j) b σ z κ → OrdinaryPointActionCondition T v x τ (W j) (r j) b σ z' κ' → ε κ ≠ ε κ') ∧ ∀ k ≠ j, ∀ y ∈ R k, (∀ σ, ρ σ w = w ↔ ρ σ y = y) → ∃ E ∈ 𝓔, ∃ σ₀ σ : Z,
        (∀ c ∈ R j ∪ R k, ρ σ c = c) ∧ ∀ (z : Fin 4 → _) (κ : Fin 4 → _), (∀ i, a (![j, j, k, k] i) (z i) (![ρ σ₀ w, w, ρ σ₀ y, y] i) ∧ OrdinaryPointActionCondition T v x τ (W (![j, j, k, k] i)) (r (![j, j, k, k] i)) b σ (z i) (κ i)) →
          ¬ (p : ℤ_[p]) ∣ E (κ 0) - E (κ 1) - E (κ 2) + E (κ 3)) → HasOrdinaryZeroOrbit T v D x ζ l N fun c d => ∃ e : ↥(H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) →* Multiplicative ℤ_[p], Continuous e ∧ e c ≠ e d
def EveryClassIsNormBelow {p : ℕ} [Fact p.Prime] {Y : Su p} (P : OpenSubgroup Y.Q) : Prop := ∀ V ≤ P, ∀ (W : Subgroup V.toSubgroup) [W.FiniteIndex] (e : V.toSubgroup →* Multiplicative ℤ_[p]), IsOpen (W : Set V.toSubgroup) → Continuous e →
  ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e
def LeadSumsAndMeansUnramified : Prop := ForAllCoversWithEndomorphism fun p _ Y T v D ζ t => ∀ (P U : OpenSubgroup Y.Q) (X : Set T.KK), EveryClassIsNormBelow P → t.range ⊓ U ≤ P → X = {ξ | v ξ ≤ 1 ∧ ∃ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), t.range ⊓ U ≤ O ∧ IsLeadApproximation T v D ζ e ξ 1} →
  0 ∈ X ∧ (∀ ξ ∈ X, ∀ ξ' ∈ X, ξ - ξ' ∈ X) ∧ ∀ (a : ℕ) (ξ : Fin (p ^ a) → T.KK), (∀ i, ξ i ∈ X) → ∃ μ ∈ X, v (μ ^ p ^ a - ∏ i, ξ i) < 1
def OrdinaryAssemblyLemma : Prop := (LayersAreSmooth → OrdinaryKummerFormExists) ∧ (LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDivisionLemma ∧ LeadingTermsFormGroup ∧ TracesStatement ∧ (OrdinaryDivisionLemma → LeadSumsAndMeansUnramified)) ∧ (OrdinaryDiscs → OrdinaryDiscPointsLemma ∧ (OrdinaryDiscPointsLemma → SheetsOfOneRadius ∧ (SheetsOfOneRadius → RemovalOfPoles))) ∧ (OrdinaryDiscs → OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryDiscEquivariance) ∧ (OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryZerosMoveWithClass ∧ (OrdinaryDiscEquivariance → N7 ∧ OrdinaryTailsAtZeros ∧ (OrdinaryZerosMoveWithClass → N7 → OrdinaryDiscAuxiliaryLemma))) ∧
  (LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDiscs → OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryDiscEquivariance → C2 ∧ C3 ∧ C4 ∧ (C2 → C3 → OrdinaryDiscAuxStatement ∧ C7 ∧ OrdinaryCharacterAtRoot ∧ OrdinarySheetsToOrbit))
end ProPGrothendieck.CurveTowers.A.P
