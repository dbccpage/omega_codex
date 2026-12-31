import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.NonscalarStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.C
open Module IntermediateField Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter ProPGrothendieck.FourPuncturedLine.A ProPGrothendieck.FourPuncturedLine.K
open ProPGrothendieck.AbsoluteGenusZero.N (ConstantPreservingAutomorphisms CarriesFunctionTo Cy RationalSubfieldOfPadics IndependenceExtendsToPadics)
open scoped commutatorElement
section
variable (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) (W : ValuationSubring Ω)
def Kw (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) : Prop := ∃ n ∈ ThricePuncturedProPKernel p t, ∀ y ∈ W, (γ * n) y ∈ W
end
def SatisfiesComponentEquations {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (n β : ℕ) (w ζ : Ω) (u y : F) (d : RingAut F) : Prop := adjoin Ω {u, y} = ⊤ ∧ Transcendental Ω u ∧ IsPrimitiveRoot ζ n ∧
  (∀ c, d (algebraMap Ω F c) = algebraMap Ω F c) ∧ d u = u ∧ d y = ζ • y ∧ w • y ^ n * (u - 1) = u ^ (β + 1)
variable (p : ℕ) [Fact p.Prime]
def ForAllSectionsAndValuations (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω), Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) → ValuationSubring Ω → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] S (W : ValuationSubring Ω) (e : W →+* PadicAlgCl p), p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsAlmostUnramifiedSectionPreimage p t S → (∀ y, e y = 0 ↔ W.valuation y < 1) →
    (∀ γ ∈ S, ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ c c' : W, IsAlgebraic ℚ c.1 → c'.1 = γ c → e c' = σ (e c)) → Kw p t W γ) → T Ω t S W
def SectionCuspidalAtPIsCusp : Prop := ForAllSectionsAndValuations p fun _ _ _ t S W => W.valuation (t * (1 - t)) ≠ 1 → ∀ γ ∈ S, Kw p t W γ
def SectionValuationMembers : Prop := p ≠ 2 → ¬ ForAllSectionsAndValuations p fun _ _ _ t _ W => W.valuation (t * (1 - t)) = 1
def C0 : Prop := ForAllSectionsAndValuations p fun _ _ _ t S W => W.valuation t < 1 → ∀ γ ∈ S, Kw p t W γ
def SectionNearZeroMapsInto : Prop := ForAllSectionsAndValuations p fun Ω _ _ t S W => W.valuation t < 1 → ∀ [CharZero Ω] [IsAlgClosed Ω] X j, ArisesFromFunctionField (p := p) (t := t) X j → G.ArisesFromTower X j → ∃ᶠ β in atTop, ∀ᶠ m in atTop, ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m →
  (∀ g ∈ S, ∀ h ∈ S, cy p ℚ _ (X.M.π (j g)) = 1 → cy p ℚ _ (X.M.π (j h)) = 1 → ¬ X.SquaresOfActionsDoNotCommute ψ (j g) (j h)) ∧ ∃ h ∈ S, Kw p t W h ∧ cy p ℚ _ (X.M.π (j h)) = 1 ∧ ∀ c : ℂ_[p], ¬ X.LiftActsBy ψ (j h) (c • 1)
def CuspStabiliserSubgroupStatement : Prop := ForallMovingPointData fun p _ _ _ _ χ X => ∀ (Δ : Subgroup X.E) q x, x = X.M.j (q * X.Φ.x (ofAdd 1) * q⁻¹) → (∀ e ∈ Δ, χ (X.M.π e) = 1) →
  (∃ᶠ β in atTop, ∃ᶠ m in atTop, ∃ ψ, X.IsCharacterOfSlopeAndLevel ψ β m ∧ (∀ g ∈ Δ, ∀ h ∈ Δ, ¬ X.SquaresOfActionsDoNotCommute ψ g h) ∧ ∃ h ∈ Δ, Commute h x ∧ ∀ c : ℂ_[p], ¬ X.LiftActsBy ψ h (c • 1)) → ∀ g ∈ Δ, ⁅g, x⁆ ∈ X.K2
def KummerClassOfParameter : Prop := ForAllSectionsAndValuations p fun Ω _ _ t S _ => ∃ᶠ β : ℕ in atTop, p ∣ β ∧ ∀ᶠ m in atTop, ∃ (q : ℚ) (τ : Ω), q • τ ^ p ^ m = t ∧ (∀ γ ∈ S, γ τ = τ) ∧ ∀ c : ℕ, 2 * c ≡ β + 1 [MOD p ^ m] → ¬ (p : ℤ) ^ m ∣ padicValRat p (q ^ c * β ^ β)
def CyclotomicNewPart {V : Type} [AddCommGroup V] [Module ℚ_[p] V] (m : ℕ) (d : End ℚ_[p] V) : Submodule ℚ_[p] V := LinearMap.ker (∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k)
def TowerOverComponent : Prop := G.ForallTranscendentalFourPlaceTowers fun p _ Ω Q _ _ _ _ _ _ S T t u _ => ∀ (W : ValuationSubring Ω) (e : W →+* PadicAlgCl p) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (v : F), (∀ y, e y = 0 ↔ W.valuation y < 1) → W.valuation t < 1 →
  Cv (PadicAlgCl p)⟮v⟯ ∅ → ∃ (R : ValuationSubring T.KK) (r : R →+* F) (h : Ge (PadicAlgCl p)⟮v⟯ →* Q), SurfaceActionWeightCriterion.LiesOverGaussPoint W u R ∧ (∀ z : R, (r z = 0 ↔ R.valuation z < 1) ∧ (z.1 = u → r z = v) ∧ (∀ c : W, z.1 = algebraMap Ω _ c.1 → r z = algebraMap _ F (e c)) ∧
    ∀ s, ∃ m, r ⟨T.af (h s) z, m⟩ = s.1 (r z)) ∧ Continuous h ∧ MaxProPUnramifiedKernel _ {V | V.valuation (AdjoinSimple.gen _ v * (1 - AdjoinSimple.gen _ v)) ≠ 1} p ≤ h.ker ∧ (∀ d, (∀ z : R, ∃ m, r ⟨T.af d z, m⟩ = r z) → d = 1) ∧
    (∀ i ∈ ({1, 2} : Set (Fin 4)), ∀ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V → V.valuation (cu v 0 i) < 1 → ∃ q, h '' {s | ∀ z ∈ V, s.1 z ∈ V} = Set.range fun a => q * S.c i a * q⁻¹) ∧
    ∀ (γ : Ω ≃+* Ω) (a : ConstantPreservingAutomorphisms (PadicAlgCl p) F), γ t = t → (∀ z : W, ∃ m : γ z ∈ W, e ⟨_, m⟩ = a.1.2 (e z)) → a.1.1 v = v → ∃ τ κ, T.LiesOverWithActionFixing γ τ κ {u} ∧ ∀ z : R, ∃ m, r ⟨τ z, m⟩ = a.1.1 (r z)
def CoveringDegeneration : Prop := ∀ (Ω F : Type) [Field Ω] [Algebra ℚ Ω] (t τ : Ω) [CharZero Ω] [IsAlgClosed Ω] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) j (W : ValuationSubring Ω) (e : W →+* PadicAlgCl p) (u : F) (q : ℚ) β m ψ,
  p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → G.ArisesFromTower (t := t) X j → (∀ y, e y = 0 ↔ W.valuation y < 1) → W.valuation t < 1 → Cv (PadicAlgCl p)⟮u⟯ ∅ → q • τ ^ p ^ (m + 1) = t → p ∣ β → X.IsCharacterOfSlopeAndLevel ψ β (m + 1) → ¬ p ^ (m + 1) ∣ β →
  ∃ (ζ : PadicAlgCl p) (y : F) (c : ℕ) (d : Ge (PadicAlgCl p)⟮u⟯) (o : X.Q) (δ ι : End ℚ_[p] (CuspKillingMapsOnCovering X ψ)) (ω : CuspKillingMapsOnCovering X ψ →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicH1OfSubfield p (PadicAlgCl p)⟮u, y⟯), IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ Cv (PadicAlgCl p)⟮u, y⟯ ∅ ∧ d.1 y = ζ • y ∧
    2 * c ≡ β + 1 [MOD p ^ (m + 1)] ∧ (q : PadicAlgCl p) ^ c • y ^ p ^ (m + 1) * (u - 1) = u ^ (β + 1) ∧ (∃ l ∈ CyclotomicNewPart p m δ, ι l = l ∧ ω l ≠ 0) ∧
    (∀ l, CarriesClassTo (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) l (δ l) ∧ CarriesClassTo (fun y z => z = o * X.io y * o⁻¹) l (ι l) ∧ CarriesFunctionTo d.1 (ω l).1 (ω (δ l)).1) ∧
    ∀ (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) (a : ConstantPreservingAutomorphisms (PadicAlgCl p) F), γ τ = τ → (∀ z : W, ∃ h : γ z ∈ W, e ⟨_, h⟩ = a.1.2 (e z)) → a.1.1 u = u → a.1.1 y = y → ∃ b T, X.A.N.π b = j γ ∧ Commute T ι ∧
      ∀ l, CarriesClassTo (fun y z => X.A.N.j z = b * X.A.N.j y * b⁻¹) l (T l) ∧ CarriesFunctionTo a.1.1 (ω l).1 (ω (T l)).1
def RankOnComponent : Prop := ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u y : F) (w ζ : PadicAlgCl p) β m (d : Ge (PadicAlgCl p)⟮u⟯) (δ : End ℚ_[p] (AbsoluteGenusZero.N.PadicH1OfSubfield p (PadicAlgCl p)⟮u, y⟯)), p ≠ 2 → Cv (PadicAlgCl p)⟮u⟯ ∅ →
  IsPrimitiveRoot ζ (p ^ (m + 1)) → d.1 y = ζ • y → w • y ^ p ^ (m + 1) * (u - 1) = u ^ (β + 1) → (∀ l, CarriesFunctionTo d.1 l.1 (δ l).1) → Module.rank ℚ_[p] (CyclotomicNewPart p m δ) ≤ (p ^ m * (p - 1) : ℕ)
def TailComponentStatement : Prop := ∀ β : ℕ, p ≠ 2 → β ≠ 0 → p ∣ β → ∀ᶠ m in atTop, ∀ (w : ℚ) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] ζ (u y : F) d (n : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → RingAut F) (P : F → ValuationSubring F → Prop),
  ¬ (p : ℤ) ^ (m + 1) ∣ padicValRat p (w * β ^ β) → SatisfiesComponentEquations (p ^ (m + 1)) β (w : PadicAlgCl p) ζ u y d → (∀ σ, n σ u = u ∧ n σ y = y ∧ ∀ c, n σ (algebraMap _ F c) = algebraMap _ F (σ c)) →
    (∀ r U, P r U ↔ ∀ c : PadicAlgCl p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) → ∃ r s : F, Transcendental (PadicAlgCl p) r ∧ d r = r ∧
      (∃ c : PadicAlgCl p, ‖c‖ < 1 ∧ (d ^ p ^ m) s = 1 + s + c • s) ∧ (∃ U, P r U ∧ s ∈ U) ∧ (∀ U, P r U → s ∈ U → U.valuation (s ^ p - s - r ^ 2) < 1) ∧ ∃ (σ σ' : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (c : ℕ), σ ζ = ζ ∧ σ' ζ = ζ⁻¹ ∧
        (∀ e, ‖e‖ ≤ 1 → ‖σ e - e‖ < 1 ∧ ‖σ' e - e‖ < 1) ∧ ¬ p ^ (m + 1) ∣ c ∧ (d ^ c * n σ ^ 2) r = r ∧ (d ^ c * n σ ^ 2) s = s
def A5 : Prop := ∀ (w m : ℕ) (B G Z : Type) [Group B] [Group G] [AddCommGroup Z] [Module ℚ_[p] Z] (C : Cy p B Z) (π : G →* B) (ρ : G →* End ℚ_[p] (Fin w → ℚ_[p])) (n : B → G) (d s g : G) (E : Subfield ℂ_[p]) (a : E →ₙ+* _) θ
  (U : Submodule ℚ_[p] _) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] Z)) (c : ℕ), p ≠ 2 → π d = 1 → d ^ p ^ (m + 1) = 1 → HasRankTwoOverNumberField a → ActsThroughTraceOnNewPart a m θ (ρ d) 1 → π.ker ≤ Subgroup.zpowers d →
  (∀ σ ∈ (C.H : Set B) ∪ C.I, π (n σ) = σ ∧ (Commute (n σ) d ∨ σ ∉ C.H ∧ n σ * d = d⁻¹ * n σ)) → (∀ σ ∈ C.H, ∀ σ' ∈ C.H, n (σ * σ') = n σ * n σ') → IndependenceExtendsToPadics L → (∀ j ∈ L, ∀ k, C.q k ∘ₗ j ∈ L) →
  (∀ σ ∈ C.H, ∃ f : End ℚ_[p] U, (∀ v, (f v).1 = ρ (n σ) v) ∧ ∀ j ∈ L, j ∘ₗ f = C.t σ ∘ₗ j) → (∀ δ, π δ ∈ C.I → ∃ f : End ℚ_[p] U, (∀ v, (f v).1 = ρ δ v) ∧ ∀ j ∈ L, C.t (π δ)⁻¹ ∘ₗ j ∘ₗ f ∈ L) →
  π s ∈ C.I → π g ∈ C.I → n (π s) = s → Commute s d → g * d = d⁻¹ * g → ¬ p ^ (m + 1) ∣ c → ∀ j ∈ L, j ≠ 0 → (∀ v : U, ρ (d ^ p ^ m) v = v → j v = 0) →
  (∀ v v' : U, v'.1 = ρ (d ^ c * s ^ 2) v → j v' = C.t (π s ^ 2) (j v)) → IsEndomorphismLatticeOnPart C (fun σ => ρ (n σ) * a 1) a L ∧ IsFullAndSimpleLattice C (fun σ => ρ (n σ) * a 1) a L
def ProPStabiliserImplications : Prop := (TowerOverComponent → CoveringDegeneration p) ∧ (CuspStabiliserSubgroupStatement → SectionNearZeroMapsInto p → C0 p) ∧ (C0 p → SectionCuspidalAtPIsCusp p)
end ProPGrothendieck.FourPuncturedLine.C
