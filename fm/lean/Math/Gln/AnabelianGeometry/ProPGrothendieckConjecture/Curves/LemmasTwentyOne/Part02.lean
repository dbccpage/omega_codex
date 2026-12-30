import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield cu)
open ProPGrothendieck.CurveTowers.T.B (Lw)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ)
def CircleCoordinateCondition (X : F) : Prop := ∀ c : Qb p, v (X - algebraMap _ F c) = max 1 ‖c‖
def IsCircleAboutOrigin (f : Cubic (Qb p)) (x y X : F) (ϖ : Qb p) (ρ : ℝ) : Prop := ϖ • X = -x / y ∧ CircleCoordinateCondition (p := p) v X ∧ v x * ‖ϖ‖ ^ 2 = 1 ∧ ρ ≤ 1 ∧ ‖f.b‖ * ‖ϖ‖ ^ 2 < ρ ∧ ‖f.c‖ * ‖ϖ‖ ^ 4 < ρ ^ 2 ∧ f.d = 0
end
def ForAllCubicCircles (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → Cubic (Qb p) → (_ _ _ : F) → Qb p → ℝ → Prop) : Prop :=
  F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ (f : Cubic (Qb p)) x y X ϖ ρ, LiesOnCubicCurve (f.map (algebraMap _ _)) x y → adjoin (Qb p) {x, y} = L → Algebra.IsAlgebraic L F → D x ≠ 0 → IsCircleAboutOrigin v f x y X ϖ ρ → R p F v D L f x y X ϖ ρ
def CircleSmoothUnique : Prop := ForAllCubicCircles fun p _ F _ _ v D L f x y X ϖ _ => IsSmoothWithCoordinate v D L X ∧ v (ϖ • D X * (2 * y) / D x - 1) < 1 ∧ ∀ v' : AbsoluteValue F ℝ, IsNonarchimedean v' → (∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) → IsCircleAboutOrigin v' f x y X ϖ 1 → ∀ a ∈ L, v' a = v a
def CircleDiscsLemma : Prop := ForAllCubicCircles fun p _ F _ _ v D L _ x _ X ϖ _ => ∀ ω : Qb p, ‖ω‖ ≤ 1 → ∃ W, T.L.IsDiscParameter₂ v D L W (X - algebraMap _ F ω) ∧ ∀ V, T.L.PlaceLiesInLocalDisc p W V ↔ IsPlaceTrivialOnConstants (Qb p) V ∧ ∃ c c' : Qb p, ‖c - ω‖ < 1 ∧ ‖c'‖ = ‖ϖ * c‖ ^ 2 ∧
  V.valuation (X - algebraMap _ F c) < 1 ∧ V.valuation (x⁻¹ - algebraMap _ F c') < 1
def UnramifiedRootsLemma : Prop := ForAllCubicCircles fun p _ _ _ _ v D L _ _ _ X _ ρ => ∀ (ϱ : Qb p) k, ∀ g ∈ L, ‖ϱ‖ = ρ → (p : ℝ)⁻¹ < ρ → k ≠ 0 → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ h ∈ L, V.valuation (g * h ^ p ^ k) = 1) → v (D g / g / D X - algebraMap _ _ ϱ) < ρ →
  ∃ h ∈ L, v (g * h ^ p ^ k - 1 - ϱ • X) < ρ
def CirclesExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (v : AbsoluteValue Ω ℝ), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ Ω c) = ‖c‖) ∧
  ∀ (f : Cubic (Qb p)) (x y : F) (ϖ : Qb p) (ρ : ℝ), LiesOnCubicCurve (f.map (algebraMap _ _)) x y → Transcendental (Qb p) x → Algebra.IsAlgebraic (Qb p)⟮x⟯ F → ϖ ≠ 0 → ρ ≤ 1 → ‖f.b‖ * ‖ϖ‖ ^ 2 < ρ → ‖f.c‖ * ‖ϖ‖ ^ 4 < ρ ^ 2 → f.d = 0 →
    ∃ ι : F →ₐ[Qb p] Ω, IsCircleAboutOrigin (v.comp ι.injective) f x y (ϖ⁻¹ • (-x / y)) ϖ ρ
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} (t t' : Y.Q →* Multiplicative ℤ_[p]) (e : El T)
variable (T) in
def HasRootsUnramifiedOffOrbits (U U' : Subgroup Y.Q) (R : Set (ValuationSubring T.KK)) (y : T.KK) : Prop := y ≠ 0 ∧ y ^ p ∈ fx (Qb p) T.af U ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsUnramifiedAtPlace T y V ∨ ∃ W ∈ R, PlaceRelationOverLayer T U' W V
variable (T) in
def HasTwoBranchPointRoots (K : Subgroup Y.Q) (R : Set (ValuationSubring T.KK)) : Prop := ∀ U : OpenSubgroup Y.Q, K ≤ U → ∀ V ∈ R, ∀ V' ∈ R, ∀ d, ¬ PlaceRelationOverLayer T U V (mv T d V') → ∃ y, HasRootsUnramifiedOffOrbits T U U {V, mv T d V'} y ∧ ¬ IsUnramifiedAtPlace T y V
variable (α : ℕ → Qb p) {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} (L : LimitField₂ p v) (ι : ℕ → T.KK →ₐ[Qb p] Ω)
def IsTowerLimit (f : ℕ → T.KK) (k : L.K) : Prop := L.HasLimitInField (fun a => ι a (f a)) k
def xs (k a : ℕ) : T.KK := (α a ^ 2)⁻¹ • e.x (TowerLevelSubgroup t t' a k)
def ys (k a : ℕ) : T.KK := (α a ^ 3)⁻¹ • e.y (TowerLevelSubgroup t t' a k)
def fs (k : ℕ) (V : ValuationSubring T.KK) (a : ℕ) : T.KK := (α a)⁻¹ • e.φ (TowerLevelSubgroup t t' a k) V
def lf (y : ℕ → T.KK) (a : ℕ) : T.KK := (α a)⁻¹ • (p * e.D (y a) / y a)
def IsGenericPointOfLimitCurve (k : ℕ) : Prop := (∃ X, IsTowerLimit L ι (xs t t' e α k) X ∧ ∀ a, ¬ L.Lc a X) ∧ ∀ᶠ a in L.F, ∃ s, IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s
def FamilyLimitCondition (f : ℕ → T.KK) (b : L.K) : Prop := (∃ a, L.Lc a b) ∧ ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsTowerLimit L ι f b
end
def ForAllTowersWithLimitField (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (_ _ : Y.Q →* Multiplicative ℤ_[p]) (_ : El T) (_ _ : ℕ → Qb p) (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] (v : AbsoluteValue Ω ℝ), LimitField₂ p v → Prop) : Prop :=
  N.AV fun p _ Ω _ _ v => ∀ (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) t t' (e : El T) (ζ α : ℕ → Qb p) (L : LimitField₂ p v) (ι : T.KK →ₐ[Qb p] Ω), IsUnramifiedClassBasis T t t' → e.EllipticSubgroupCondition (t.ker ⊓ t'.ker) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    TendsToPeriod t e (v.comp ι.injective) ζ α → R p Y T t t' e ζ α Ω v L
def L2 : Prop := ForAllTowersWithLimitField fun p _ _ T t t' e ζ α Ω _ _ v L => (∀ ι : T.KK →ₐ[Qb p] Ω, TendsToPeriod t e (v.comp ι.injective) ζ α → IsGenericPointOfLimitCurve t t' e α L (fun _ => ι) 0) ∧ ∀ ι k, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsGenericPointOfLimitCurve t t' e α L ι k ∧ ∃ C, ∀ᶠ a in L.F, (∀ s, IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s → (v (ι a (e.D s)) / ‖α a‖) ^ p ^ a ≤ C) ∧
  ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ c : Qb p, v (ι a (fs t t' e α k V a - algebraMap _ _ c)) ^ p ^ a ≤ C ∧
    (PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V ∨ c = if ‖us t t' e α k V a‖ ≤ 1 then 0 else -ws t t' e α k V a / us t t' e α k V a)
def L3 : Prop := ForAllTowersWithLimitField fun p _ _ T t t' e ζ α _ _ _ v L => ∀ k (y : ℕ → T.KK), ((∀ a, Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) (y a)) → FamilyLimitCondition t t' e α L (lf e α y) 1 ∧
    ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ᶠ a in L.F, v (ι a (lf e α y a - 1)) ^ 2 * p ≤ 1) ∧ ((∀ a, Km T ζ (t'.comp (⊤ : Subgroup _).subtype) (k + 1) (y a)) → FamilyLimitCondition t t' e α L (lf e α y) 0) ∧
  ∀ n (V : Fin n → ValuationSubring T.KK), (∀ i, AreApartOnHighLevels t t' k e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' k (V i) (V j)) → (∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a k) (insert e.O (Set.range V)) (y a)) → ∃ (m : Fin n → ℤ) (b : L.K),
    FamilyLimitCondition t t' e α L (lf e α y - ∑ i, m i • fs t t' e α k (V i)) b ∧ (∀ᶠ a in L.F, ((p : ℤ) ∣ ∑ i, m i ↔ IsUnramifiedAtPlace T (y a) e.O) ∧ ∀ i, (p : ℤ) ∣ m i ↔ IsUnramifiedAtPlace T (y a) (V i)) ∧
      ((∀ i, (p : ℤ) ∣ m i) → ∃ j : ℤ, b = j ∧ (b = 0 → ∀ᶠ a in L.F, ∀ d ∈ TowerLevelSubgroup t t' a k, t' d = 1 → T.af d (y a) = y a))
def L6 : Prop := ForAllTowersWithLimitField fun p _ _ T t t' e _ α _ _ _ _ L => ∀ k (ε : Fin 3 → L.K), (∀ i, L.Lc (us t t' e α k (e.E i)) (ε i)) → IsAlgebraic (Subfield.closure {ε 2 / ε 1}) (ε 1) ∧ ∃ C : ℝ, ∀ V (y : ℕ → T.KK) u w b, AreApartOnHighLevels t t' k e.O V →
  (∀ᶠ a in L.F, y a ≠ 0 ∧ y a ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)) → L.Lc (us t t' e α k V) u → L.Lc (ws t t' e α k V) w → FamilyLimitCondition t t' e α L (lf e α y - fs t t' e α k V) b →
    IsAlgebraic (Subfield.closure (Set.range fun i => u - ε i)) b ∧ (C < ‖u‖ → ∃ j : ℤ, ‖b - j - w / u‖ ≤ C * ‖u / w‖)
def T3 : Prop := V.ForAllNormedFields fun p _ _ π => ∀ E x a b, V.SubfieldClosureCondition p E → π ∈ E → IsAlgebraic E a → IsAlgebraic E b → V.IsThinOver E x → V.IsThinOver E (a * x + b)
def R1 : Prop := ∀ p c : ℕ, p.Prime → p ≠ 2 → ∃ G : Fin 4 → MvPolynomial ℤ ℤ, ∀ (K : Type) [Field K] [CharP K p] f (ξ η ζ : ℕ → K) x y z, TorsionTranslatesData p f ξ η ζ c x y z → ∀ i, MvPolynomial.aeval z (G i) = ![ξ 1, η 1, f.c, f.d] i
def LeadDataAndPoints : Prop := ForAllTowersWithLimitField fun p _ Y T t t' e _ α _ _ _ _ L => ∀ N (σ ε : Y.Q) r (V : Fin r → ValuationSubring T.KK) R, IsModelSubfield T N → t σ = 1 → t' σ = ofAdd 1 → t ε = ofAdd 1 → t' ε = 1 → (∀ i, AreApartOnHighLevels t t' 0 e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' 0 (V i) (V j)) → R = insert e.O (Set.range V) →
  HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) R → (¬ ∃ m ≠ 0, ∀ W ∈ insert (mv T σ e.O) (Set.range e.E), Tendsto (fun a => ‖us t t' e α 2 W a ^ p ^ m - us t t' e α 2 W a‖ ^ p ^ a) atTop (nhds 0)) →
  ∃ (d : U.V.CubicLevelConstants L.K r) (π la κ κ₀ : L.K) (A : ℚ) (C₁ : ℝ) (z g : ℕ → ℕ → T.KK) (h : Fin r → ℕ → T.KK), (la = π ∨ la = π⁻¹) ∧ ‖π‖ < 1 ∧ ‖π‖ = (p : ℝ) ^ (-A : ℝ) ∧ d.CubicConstantsCondition p π ∧ (∀ k ∈ ({π, κ, κ₀} : Set L.K), ∃ a, L.Lc a k) ∧
    (∀ᶠ s in atTop, L.Lc (us t t' e α 2 (mv T (ε ^ p ^ s) e.O)) (d.U s - κ) ∧ L.Lc (ws t t' e α 2 (mv T (ε ^ p ^ s) e.O)) (d.W s) ∧ LiesOnCubicCurve d.f (d.U s) (d.W s) ∧ ‖d.B s - d.W s / d.U s‖ ≤ C₁ * ‖d.U s / d.W s‖ ∧
      ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) {e.O, mv T (ε ^ p ^ s) e.O} (g s a)) ∧ (∀ s, ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a (s + 2)) (TowerLevelSubgroup t t' a 0) {e.O} (z s a) ∧ ∀ l, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) R (h l a)) ∧
    ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ (x y : ℤ → L.K) (Z : ℕ → ℤ → L.K), d.IsPointFamily p x y (Z 0) ∧ HigherLevelCondition p Z la ∧ IsTowerLimit L ι (xs t t' e α 0) (tr p 2 x - κ₀) ∧ IsTowerLimit L ι (ys t t' e α 0) (tr p 2 y) ∧ ∀ i : ℤ, (∀ s, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (z s)) (Z s i)) ∧
      (∀ l, x i ≠ d.u l ∧ IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (h l)) (d.ga x y l i)) ∧ ∀ s, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (g s)) (ph (x i) (y i) (d.U s) (d.W s) + d.B s)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} (t t' : Y.Q →* Multiplicative ℤ_[p]) (e : El T) (v : AbsoluteValue T.KK ℝ) (ζ : ℕ → Qb p) (σ : Y.Q) (a k : ℕ) (α ϖ : Qb p) (β : ℝ) (R : Set (ValuationSubring T.KK))
def Lo : Set T.KK := {ξ | ∃ y, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R y ∧ T.af (σ ^ p ^ k) y = y ∧ ξ = α⁻¹ • (p * e.D y / y)}
def SmallSizesOverCircle : Prop := ∀ (j : ℕ) w, w = v.comp (T.af (σ ^ j)).toRingHom.injective → (∃ s, IsSmoothWithCoordinate w e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s ∧ w (e.D s) ≤ β * ‖α‖) ∧ (∀ y, Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) y → w (α⁻¹ • (p * e.D y / y) - 1) ^ 2 * p ≤ 1) ∧
  ∀ y, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R y → T.af (σ ^ p ^ k) y = y → w (α⁻¹ • (p * e.D y / y)) ^ 2 * p ≤ 1 → y ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)
def CircleSplitsWithKeptCusp (X : T.KK) : Prop := IsCircleAboutOrigin v (e.f (TowerLevelSubgroup t t' a 0)) (e.x (TowerLevelSubgroup t t' a 0)) (e.y (TowerLevelSubgroup t t' a 0)) X ϖ ‖α * ϖ‖ ∧ β⁻¹ ≤ ‖α * ϖ‖ ∧ ‖α * ϖ‖ < 1 ∧ (∀ V ∈ R, V = e.O ∨ ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) e.O V ∧ ‖e.u (TowerLevelSubgroup t t' a 0) V‖ * ‖ϖ‖ ^ 2 ≠ 1 ∧ ∀ V' ∈ R, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) V V' → V = V') ∧
  (∀ d ∈ TowerLevelSubgroup t t' a 0, (∀ b, v (T.af d b) = v b) → d ∈ TowerLevelSubgroup t t' a 1) ∧ ∃ i : ℕ, ∀ y, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 1) (TowerLevelSubgroup t t' a 0) {e.O} y → ∃ m : ℤ, v (ϖ • X * (p * e.D y / y) - m) < 1 ∧ ((p : ℤ) ∣ m ↔ IsUnramifiedAtPlace T y (mv T (σ ^ i) e.O))
def LevelElementCondition (X : T.KK) (n N J : ℕ) : Prop := ∃ (c : Qb p) (g : ℕ), β⁻¹ ≤ ‖c‖ ∧ ‖c‖ ≤ 1 ∧ ∃ Ψ ∈ SumsOfProducts₂ (V.GeneratorPowers p n (Lo t t' e σ a k α {e.O}) (Lo t t' e σ a k α R) (Lo t t' e σ a k α R)) (p ^ J),
  v ((α * ϖ / c) ^ (n * p ^ J) • (∑ j ∈ range (p ^ k), T.af (σ ^ j) Ψ) * X ^ g - (X ^ N - 1) ^ p ^ J) < 1
end
def L7 : Prop := ForAllTowersWithLimitField fun p _ Y T t t' e ζ α _ _ _ v L => ∀ (σ : Y.Q) (R : Set (ValuationSubring T.KK)), t σ = 1 → t' σ = ofAdd 1 → R.Finite → (∀ V ∈ insert e.O R, ∀ V' ∈ insert e.O R, V ≠ V' → AreApartOnHighLevels t t' 0 V V') →
  (∀ ι k, ∀ β > 1, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ᶠ a in L.F, SmallSizesOverCircle t t' e (v.comp (ι a).injective) ζ σ a k (α a) β R) ∧ ∀ᶠ ρ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ (ϖ : ℕ → Qb p) c, L.Lc (α * ϖ) c → ‖c‖ = ρ →
    (∀ᶠ a in L.F, ‖(e.f (TowerLevelSubgroup t t' a 0)).b‖ * ‖ϖ a‖ ^ 2 < ‖α a * ϖ a‖ ∧ ‖(e.f (TowerLevelSubgroup t t' a 0)).c‖ * ‖ϖ a‖ ^ 4 < ‖α a * ϖ a‖ ^ 2) ∧ ∀ ι (X : ℕ → T.KK),
      (∀ᶠ a in L.F, IsCircleAboutOrigin (v.comp (ι a).injective) (e.f (TowerLevelSubgroup t t' a 0)) (e.x (TowerLevelSubgroup t t' a 0)) (e.y (TowerLevelSubgroup t t' a 0)) (X a) (ϖ a) ‖α a * ϖ a‖) → IsGenericPointOfLimitCurve t t' e α L ι 0 ∧ ∀ β > 1, ∀ᶠ a in L.F, CircleSplitsWithKeptCusp t t' e (v.comp (ι a).injective) σ a (α a) (ϖ a) β ∅ (X a)
def LeadInFunctionFields : Prop := W.ForAllEllipticLayerModels fun p _ Y T t t' e => ∀ (ζ : ℕ → Qb p) N (R : Finset (ValuationSubring T.KK)) m, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsModelSubfield T N → e.O ∈ R → (∀ V ∈ R, IsPlaceTrivialOnConstants (Qb p) V ∧ ∀ V' ∈ R, PlaceRelationOverLayer T (t.ker ⊓ t'.ker) V V' → V = V') →
  HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) R → m ≠ 0 → ∃ (τ τ' : Y.Q →* Multiplicative ℤ_[p]) (σ d : Y.Q), IsUnramifiedClassBasis T τ τ' ∧ τ σ = 1 ∧ τ' σ = ofAdd 1 ∧ mv T d e.O ∉ R ∧ ∃ᶠ x in atTop, ∃ k J n u : ℕ, k ≠ 0 ∧ n * p ^ u = p ^ x + (p ^ x - 1) * R.card ∧ n.Coprime (p * m) ∧
    ∀ β > (1 : ℝ), ∃ (a g : ℕ) (z : ℤ) (v : AbsoluteValue T.KK ℝ) (α ϖ : Qb p) (X : T.KK), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ n.Coprime g ∧ g ≠ 0 ∧ IsCoprime z n ∧ ‖ϖ‖ ^ (n * g) = (p : ℝ) ^ z ∧
      ∀ R', R' = insert (mv T d e.O) ↑R → SmallSizesOverCircle τ τ' e v ζ σ a k α β R' ∧ CircleSplitsWithKeptCusp τ τ' e v σ a α ϖ β R' X ∧ LevelElementCondition τ τ' e v σ a k α ϖ β R' X (p ^ x) (n * p ^ u) J
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (V : Fin (r + 1) → ValuationSubring T.KK)
def EllipticCuspCondition : Prop := (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ∀ d, mv T d (V i) = V i ↔ d ∈ Set.range (S.c i)) ∧ ∀ W d, IsPlaceTrivialOnConstants (Qb p) W → d ≠ 1 → mv T d W = W → ∃ i q, mv T q (V i) = W
variable {S}
def IsMarkedLevelLayer (l : Lw S) (t t' : Y.Q →* Multiplicative ℤ_[p]) (a : ℕ) (R : Set (ValuationSubring T.KK)) : Prop := l.U.toSubgroup = TowerLevelSubgroup t t' a 0 ∧ (∀ d, (t d.1).toAdd = p ^ a * (l.τ d).toAdd ∧ t' d.1 = l.s d) ∧ l.G 0 = (0, 1) ∧
  R = insert (V 0) {W | ∃ m ∈ l.𝓜, W = mv T (l.G m.succ).2 (V (l.G m.succ).1)}
end
def LimitCurveAuxiliaryStatement : Prop := T.B.ForAllGenusOneTowers fun _ _ _ T _ S _ => (∃ t t' V, IsUnramifiedClassBasis T t t' ∧ EllipticCuspCondition T S V) ∧ ∀ t t' V, IsUnramifiedClassBasis T t t' → EllipticCuspCondition T S V → t.ker ⊓ t'.ker = (Subgroup.normalClosure (Set.range fun i => cu S i 1)).topologicalClosure ∧
  HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) {W | ∃ i q, W = mv T q (V i)} ∧ ∀ U ≥ t.ker ⊓ t'.ker, ∀ i q j o, PlaceRelationOverLayer T U (mv T o (V j)) (mv T q (V i)) ↔ CurveTowers.T.B.CuspRelationOverLayer U (i, q) (j, o)
def ForAllEllipticCircleData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (r : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q), (Fin (r + 1) → ValuationSubring T.KK) → (_ _ : Y.Q →* Multiplicative ℤ_[p]) → El T → Subfield T.KK → Prop) : Prop :=
  T.B.ForAllGenusOneTowers fun p _ Y T r S N => ∀ V t t' (e : El T), EllipticCuspCondition T S V → IsUnramifiedClassBasis T t t' → e.EllipticSubgroupCondition (t.ker ⊓ t'.ker) → e.O = V 0 → R p Y T r S V t t' e N
def EllipticLayerLemma : Prop := ForAllEllipticCircleData fun _ _ _ T _ S V t t' _ _ => ∀ σ a (R : Finset (ValuationSubring T.KK)), ∀ x ≠ 0, ∀ k ≠ 0, t σ = 1 → t' σ = ofAdd 1 → R.Nonempty → (∀ W ∈ R, (∃ i q, W = mv T q (V i)) ∧ ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) (V 0) W ∧ ∀ W' ∈ R, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W W' → W = W') →
  ∃ l : Lw S, l.a = x ∧ l.k = k ∧ l.x 1 = σ ∧ l.𝓜.card = R.card ∧ IsMarkedLevelLayer T V l t t' a (insert (V 0) ↑R)
def CharactersLift₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (U : OpenSubgroup Y.Q) r (x : Fin (r + 2) → U.toSubgroup) (s : U.toSubgroup →* Multiplicative ℤ_[p]) (n : Fin (r + 2) → ℕ) k (χ : T.B.CharacterLevelSubgroup₂ s k →* Multiplicative (ZMod p)), A.IsFreeProPOn₂ p x → Continuous s →
  (∀ i, s (x i) = 1 ∧ n i ≤ 1 ∨ s (x i) = ofAdd 1 ∧ n i = p ^ k) → IsLocallyConstant χ → (∀ d, d.1 ∈ T.K.Kx x n → χ d = 1) → ∃ e : T.B.CharacterLevelSubgroup₂ s k →* Multiplicative ℤ_[p], T.K.ClassKillsSubgroup (T.K.Kx x n) e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (χ d).toAdd
def ForAllTowersWithConstants (q : ℕ) (β : ℝ) (P : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (r : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q), Lw S → Subfield T.KK → AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → T.KK → (_ _ : Qb p) → (ℕ → ℕ → Prop) → Prop) : Prop :=
  ForAllEllipticCircleData fun p _ Y T r S V t t' e N => ∀ (l : Lw S) (v : AbsoluteValue T.KK ℝ) (ζ : ℕ → Qb p) a α ϖ R X, p = q → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → e.x ⊤ ∈ N → e.y ⊤ ∈ N →
    IsMarkedLevelLayer T V l t t' a R → SmallSizesOverCircle t t' e v ζ (l.x 1) a l.k α β R → CircleSplitsWithKeptCusp t t' e v (l.x 1) a α ϖ β R X → P p Y T r S l N v ((e.D X)⁻¹ • e.D) ζ X α ϖ (LevelElementCondition t t' e v (l.x 1) a l.k α ϖ β R X (p ^ l.a))
def EllipticCircleLemma : Prop := ∀ q, ∀ᶠ β in nhdsWithin 1 (Set.Ioi 1), ForAllTowersWithConstants q β fun p _ _ T _ _ l _ v D ζ X α ϖ _ => IsSmoothWithCoordinate v D (fx _ T.af l.U) X ∧ ∀ ϱ : ℕ → Qb p, ϱ 0 = α * ϖ → (∀ k, ϱ (k + 1) ^ p = ϱ k) → CurveTowers.T.B.GenusOneCircleCondition T l v D ζ ϱ X
def EllipticDiscLemma : Prop := ∀ q β, ForAllTowersWithConstants q β fun p _ _ T _ _ l N v D _ X _ ϖ _ => ∀ (n g : ℕ) (z : ℤ), n.Coprime g → g ≠ 0 → IsCoprime z n → ‖ϖ‖ ^ (n * g) = (p : ℝ) ^ z → CurveTowers.T.B.GenusOneDiscCondition T l N v D X n
def EllipticLeadLemma : Prop := ∀ q x J, ∀ᶠ β in nhdsWithin 1 (Set.Ioi 1), ForAllTowersWithConstants q β fun p _ _ T _ _ l _ v D ζ X _ _ Λ => ∀ n u, l.a = x → n * p ^ u = l.GenusOneAuxiliaryNumber → Λ (n * p ^ u) J → CurveTowers.T.B.GenusOneLeadCondition T l v D ζ X n
def OfM : Prop := (V.T0 → T3) ∧ (T.B.H0 → CircleSmoothUnique → CircleDiscsLemma ∧ (CircleDiscsLemma → CirclesExist → UnramifiedRootsLemma)) ∧ (T.K.SmoothLayersFormModPower → W.W2 → W.W3 → W.W5 → W.BestShiftCoordinate → W.EllipticPeriodsLemma → W.SizesBecomeSmall → W.OneStepIsFrobenius → W.L1 → N.ConstantsAndShiftsAreRoots → L2 ∧ (L2 → L3 ∧ (L3 → (W.DerivationPthPower → V.NormedFieldAuxiliaryLemma → L6) ∧ (CircleSmoothUnique → L7) ∧ (W.W4 → W.FieldsOfDefinitionLemma → N.O2 → N.LF → V.T2 → T3 → R1 → V.NormedFieldAuxiliaryLemma → L6 → LeadDataAndPoints)))) ∧
  (W.W2 → N.LimitFieldStatement → N.ConstantsAndShiftsAreRoots → CirclesExist → CircleSmoothUnique → W.TowerWithMovingConstants → W.L1 → L2 → L3 → L7 → LeadDataAndPoints → V.LeadInCharP → LeadInFunctionFields) ∧ (A.P.ClassesWithTwoPoles → LimitCurveAuxiliaryStatement) ∧ (LimitCurveAuxiliaryStatement → EllipticLayerLemma) ∧ (T.B.GenusOneAuxiliaryLemma → T.K.SmoothLayersFormModPower → T.K.SmallSizesGiveTotalInertia → LimitCurveAuxiliaryStatement → CircleSmoothUnique → (UnramifiedRootsLemma → EllipticCircleLemma) ∧ (W.W2 → W.W6 → T.B.InertialCentralizerLemma → CircleDiscsLemma → EllipticDiscLemma) ∧
    (T.K.KillingClassNormLemma → T.K.M2 → T.K.RootsOfClassForms → T.K.TowerAuxiliaryStatement → T.K.TowerTracesLemma → CharactersLift₂ → EllipticLeadLemma)) ∧ (W.W1 → LimitCurveAuxiliaryStatement → LeadInFunctionFields → EllipticLayerLemma → EllipticCircleLemma → EllipticDiscLemma → EllipticLeadLemma → T.B.LeadingTermExists)
end ProPGrothendieck.CurveTowers.U.M
