import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (N : Subfield T.KK)
def IsNormalFormOfCurve : Prop := (∃ B : Finset T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤ ∧ Normal N T.KK
def HasGenericSimpleZeros : Prop := ∃ (n : ℕ) (y m : Fin (n + 2) → T.KK) (c : Fin (n + 2) → Qb p) (W : ZMod (2 * Y.g - 2) → ValuationSubring T.KK) (Φ : T.KK ≃ₐ[N] T.KK) (δ : T.KK → T.KK), (∀ i, y i ^ p ∈ fx (Qb p) T.af ⊤ ∧ m i = p * D (y i) / y i ∧ S.K0 T v D (c i)) ∧
  (∀ d a, Φ (T.af d a) = T.af d (Φ a) ∧ v (Φ a) = v a ∧ δ a = D a / m 0) ∧ ∀ j, IsSpecialFibrePoint₂ p v (W j) ∧ (∀ a ∈ fx (Qb p) T.af ⊤, Φ a ∈ W (j + 1) ↔ a ∈ W j) ∧ (∀ s, IsParameterAt (fx (Qb p) T.af ⊤) (W j) s → (W j).valuation ((∑ i, c i • m i) / D s) = (W j).valuation s ∧
    (W j).valuation (m 0 / D s) = 1) ∧ (W j).valuation (δ (m 1 / m 0)) = 1 ∧ (W j).valuation (δ (δ (m 1 / m 0))) = 1 ∧ ∀ k ≠ j, ∃ (a : T.KK) (b : Qb p), (a = δ (m 1 / m 0) ∨ ∃ i, a = m i / m 0) ∧
      (W j).valuation (δ a / δ (m 1 / m 0) - algebraMap _ _ b) < 1 ∧ (W k).valuation (δ a / δ (m 1 / m 0) - algebraMap _ _ b) = 1
variable {K κ E : Type} [Field K] [Field κ] [Algebra K κ] [Group E] [TopologicalSpace E] (ι : κ →+* Qb p) (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def Lc : Prop := ∀ τ : T.KK ≃ₐ[N] T.KK, ∃ e, (∀ y, algebraMap _ T.KK (ι (π e y)) = τ (algebraMap _ _ (ι y))) ∧ ∀ d d', j d' = e * j d * e⁻¹ → ∀ a, τ (T.af d a) = T.af d' (τ a)
def CyclicLayersMotivic : Prop := ∀ (O : OpenSubgroup Y.Q) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) →
  (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) → (∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ →
  Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => π e) η (Subfield.closure (Set.range ψ))
end
def ForAllMotivicCurves (R : ℕ → (_ _ _ : Prop) → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ (K κ E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  N ι (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ)), Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → IsNormalFormOfCurve T N → Lc T N ι j π → IsTowerFrame T v D x ⊤ → R p (HasGenericSimpleZeros T v D N) (CyclicLayersMotivic j π) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def ClosedCurvesGoodOrdinary : Prop := ForAllMotivicCurves fun _ f m c => f → (c ↔ m)
def MembersWithoutFormClause : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllMotivicCurves fun p _ _ c => p = q → ¬ c
def HasConjugateTails {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (Γ : Set (RingAut F)) (C : IntermediateField (Qb p) F) (d : RingAut F) (m n : ℕ) : Prop := ∃ r ∈ C, ∃ w ∈ C, ∃ U : ValuationSubring F,
  (∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ d r = r ∧ U.valuation ((d ^ p ^ m) w - w - 1) < 1 ∧
  (∀ a ∈ C, a ∈ U → (d ^ p ^ m) a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
  ∃ γ : Fin n → Γ, ∀ i k, i ≠ k → ∃ σ ∈ Γ, ∃ a : Fin n → ℕ, ¬ a i ≡ a k [MOD p ^ (m + 1)] ∧ ∀ s, ∀ z ∈ C, z ∈ U → U.valuation ((d ^ a s * (γ s * σ * (γ s).1⁻¹)) z - z) < 1
def LC : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (L : Subfield F) (B₀ : Finset F) (Y : Fin 1 → IntermediateField (Qb p) F) (y : F) (ζ : L) (d : F ≃ₐ[L] F) (m n : ℕ) (θ : ℂ_[p])
  (π : (F ≃ₐ[L] F) → _ → _) (τ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p Y)) (η : (F ≃ₐ[L] F) →* End ℂ_[p] ((τ d).eigenspace θ)), p ≠ 2 → L = Subfield.closure (B₀ ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) F (algebraMap _ _ c)) →
  Y 0 = adjoin _ (insert y L) → Cv (Y 0) ∅ → y ≠ 0 → y ^ p ^ (m + 1) ∈ L → IsPrimitiveRoot ζ (p ^ (m + 1)) → IsPrimitiveRoot θ (p ^ (m + 1)) → π d = id → d y = ζ * y →
  (∀ γ, AbsoluteGenusZero.IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l) → n ≠ 0 → finrank ℂ_[p] ((τ d).eigenspace θ) ≤ n → HasConjugateTails (Set.range fun γ : F ≃ₐ[L] F => γ.toRingEquiv) (Y 0) d.toRingEquiv m n →
  Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧ ∀ (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω) ε B, AbsoluteGenusZero.IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
    ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω), ∀ g s ρ s' ρ', AbsoluteGenusZero.IsCurvePermutingAction Y g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ∀ l l', l'.1 = ρ l.1 → A l' = ρ' (A l)
def CharacterHasAllTails {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (N : Subfield T.KK) (O : Subgroup Y.Q) (ψ : O →* ℂ_[p]) : Prop := ∃ (d : O) (m : ℕ), IsPrimitiveRoot (ψ d) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧
  HasConjugateTails {τ | (∀ a ∈ N, τ a = a) ∧ ∀ q, Commute τ (T.af q)} (fx (Qb p) T.af (ψ.ker.map O.subtype)) (T.af d) m (O.index * (2 * Y.g - 2))
def OneOrbitDistinctCharacters : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ N, IsNormalFormOfCurve T N → IsTowerFrame T v D x ⊤ → HasGenericSimpleZeros T v D N → ∀ S : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ AuxiliaryGroupSubset T v) → ∃ O ≤ S, ContainsCharacterBall p (CharacterHasAllTails T N O.toSubgroup)
def TailsGiveRigidCharacters : Prop := ForAllMotivicCurves fun _ f m c => f → m → c
def ClosedCurveAuxiliaryStatement : Prop := ForAllMotivicCurves fun _ _ m c => c → m
def OfM : Prop := (CurveOfCurveAtOnePlace → TowerFrameLemma → OneOrbitDistinctCharacters → LC → TailsGiveRigidCharacters) ∧ (TailsGiveRigidCharacters → ClosedCurveAuxiliaryStatement → ClosedCurvesGoodOrdinary)
end ProPGrothendieck.CurveTowers.M
