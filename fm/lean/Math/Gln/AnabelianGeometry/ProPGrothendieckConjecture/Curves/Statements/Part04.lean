import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F)
def ResidueNotPthPower (s : F) : Prop := s ∈ L ∧ v s ≤ 1 ∧ ∀ b ∈ L, 1 ≤ v (s - b ^ p)
def IsSmoothWithCoordinate (s : F) : Prop := ResidueNotPthPower v L s ∧ (∀ A : Finset L, ∃ (N : Subfield F) (ϖ : Qb p), N ≤ L.toSubfield ∧ (∀ a ∈ A, a.1 ∈ N) ∧ algebraMap _ F ϖ ∈ N ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧
    (v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1)) ∧ (∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap (Qb p) F c) < 1) ∧ D s ≠ 0 ∧ ∀ a ∈ L, D a ∈ L ∧ v (D a) ≤ v a * v (D s)
def IsRadicialStep (ζ η : Qb p) (G y z : F) (σ : F ≃ₐ[L] F) : Prop := IsPrimitiveRoot ζ p ∧ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ IsSmoothWithCoordinate v D L G ∧ y ^ p = 1 + η ^ p • G ∧ y = 1 + η • z ∧ σ y = ζ • y
end
def ForAllDerivationFields (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) D L, p ≠ 2 → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) → T p F v D L
def S0 : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ s, IsSmoothWithCoordinate v D L s → (∀ (b : Fin p → L) j, v (b j) ^ p ≤ v (∑ i, s ^ i.1 * (b i).1 ^ p)) ∧ ∀ a ∈ L, (∃ b : Fin p → L, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ v a * v (p : F)) ∧
  (v a ≤ 1 → (ResidueNotPthPower v L a ↔ v (D a) = v (D s))) ∧ (ResidueNotPthPower v L a → IsSmoothWithCoordinate v D L a)
def KummerNormalForm : Prop := ForAllDerivationFields fun p _ _ _ _ v D L => ∀ s (ζ : Qb p), IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → ∀ f ∈ L, f ≠ 0 → ∃ g ∈ L, ∃ G ∈ L, ∃ η : Qb p, f = g ^ p * (1 + η ^ p • G) ∧ v G ≤ 1 ∧ (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G)
def ST : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ ζ η G y z σ L' δ, IsRadicialStep v D L ζ η G y z σ → L' = L⟮y⟯.restrictScalars (Qb p) → δ = v (p : F) / ‖η‖ ^ (p - 1) → IsSmoothWithCoordinate v D L' z ∧ v (z ^ p - G) ≤ δ ∧ v (D G) = δ * v (D z) ∧
  ∀ a ∈ L', (∃ b : Fin p → L, a = ∑ i, (b i).1 * z ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (σ a - a) * ‖η‖ ≤ ‖ζ - 1‖ * v a ∧ v (∑ i ∈ Finset.range p, (σ ^ i) a) ≤ δ * v a
def UnramifiedStepLemma : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (ζ : Qb p) G (y : F) (σ : F ≃ₐ[L] F), IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → σ y = ζ • y → (∀ a, v (σ a) = v a) →
  IsSmoothWithCoordinate v D (L⟮y⟯.restrictScalars (Qb p)) s
def MeanOfTwoLeadingTerms : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ ζ η G y z σ, IsRadicialStep v D L ζ η G y z σ → ‖ζ - 1‖ < ‖η‖ ^ 2 → ∀ f ∈ L⟮y⟯, ∀ n : F, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) = v (p * D y / y) →
  v ((D f / f / (D y / y)) ^ p - D n / n / (p * D y / y)) < 1
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (t : Q →* Q)
def Km {O : Subgroup Q} (e : O →* Multiplicative ℤ_[p]) (m : ℕ) (y : T.KK) : Prop := y ≠ 0 ∧ ∀ d : O, T.af d y = ζ m ^ (e d).toAdd.appr m • y
def IsLeadApproximation {O : Subgroup Q} (e : O →* Multiplicative ℤ_[p]) (ξ : T.KK) (r : ℝ) : Prop := Continuous e ∧ ∀ᶠ m in atTop, ∀ y, Km T ζ e m y → v (p ^ m * D y / y - ξ) < r
def LeadSet : Set T.KK := {ξ | v ξ ≤ 1 ∧ ∃ (O : OpenSubgroup Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), t.range ≤ O ∧ (∀ d : O.toSubgroup, d.1 ∈ t.range → e d = 1) ∧ IsLeadApproximation T v D ζ e ξ 1}
end
def ForAllSmoothInertialTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) t x, IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    IsRetractionOfRank Y.g t → (∀ d a, v (T.af d a) = v a) → (∀ d, t d = 1 ↔ ∀ a, v a ≤ 1 → v (T.af d a - a) < 1) → IsSmoothWithCoordinate v D (fx _ T.af ⊤) x → D x = 1 → R p Y T v D ζ t
def AllLayersSmoothWithCoordinate : Prop := ForAllSmoothInertialTowers fun _ _ Y T v D _ t => (∀ d a, D (T.af d a) = T.af d (D a)) ∧ ∀ O : OpenSubgroup Y.Q, (∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s) ∧ ∀ O' ≤ O, O.toSubgroup ⊓ t.ker ≤ O' → ∀ s, IsSmoothWithCoordinate v D (fx _ T.af O) s → IsSmoothWithCoordinate v D (fx _ T.af O') s
def KummerFormExists : Prop := ForAllSmoothInertialTowers fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) s m, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af O) s → (∃ y, Km T ζ e m y) ∧ ∀ r, (∀ y, Km T ζ e m y → v (p ^ m * D s) < r → IsLeadApproximation T v D ζ e (p ^ m * D y / y) r) ∧
  ((∀ d : O.toSubgroup, t d = 1 → e d = 1) → 0 < r → IsLeadApproximation T v D ζ e 0 r)
def LeadNormsLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) t (O : Subgroup Y.Q) (e e' : O →* Multiplicative ℤ_[p]), IsRetractionOfRank Y.g t → IsOpen (O : Set Y.Q) → O ≠ ⊤ → t.range ≤ O → Continuous e → Continuous e' →
  (∀ a b : ZMod p, ∃ d, PadicInt.toZMod (e d).toAdd = a ∧ PadicInt.toZMod (e' d).toAdd = b) → ∃ U : Subgroup O, IsOpen (U : Set O) ∧ (∀ d, d.1 ∈ t.range → d ∈ U) ∧ ∀ (j : ℕ) (V W : Subgroup O),
    (∀ d, d ∈ V ↔ d ∈ U ∧ (p : ℤ_[p]) ^ j ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' d).toAdd) → (∀ d, d ∈ W ↔ d ∈ V ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd) → ∀ [(W.subgroupOf V).FiniteIndex],
      ∃ l : W.subgroupOf V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d : V, p ^ j * (MonoidHom.transfer l d).toAdd = (e' d).toAdd
def LeadDivisionLemma : Prop := ForAllSmoothInertialTowers fun p _ Y T v D ζ _ => ∀ (O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ξ', IsLeadApproximation T v D ζ e ξ 1 → IsLeadApproximation T v D ζ e' ξ' 1 → (∀ a b : ℤ, v (a * ξ + b * ξ') = max (v (a : T.KK)) (v (b : T.KK))) →
  ∀ᶠ j in atTop, ∀ (V : Subgroup Y.Q) s, (∀ d, d ∈ V ↔ ∃ o : O.toSubgroup, o = d ∧ (p : ℤ_[p]) ^ j ∣ (e o).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' o).toAdd) → IsSmoothWithCoordinate v D (fx _ T.af V) s → ‖ζ 1 - 1‖ ^ p * v (p ^ j * D s) ^ 2 < 1
def LeadingTermsFormGroup₂ : Prop := ForAllSmoothInertialTowers fun _ _ _ T v D ζ t => 0 ∈ LeadSet T v D ζ t ∧ ∀ ξ ∈ LeadSet T v D ζ t, (∀ μ, v (μ - ξ) < 1 → μ ∈ LeadSet T v D ζ t) ∧ ∀ ξ' ∈ LeadSet T v D ζ t, ξ - ξ' ∈ LeadSet T v D ζ t
def G2 : Prop := ForAllSmoothInertialTowers fun p _ _ T v D ζ t => ∀ ξ ∈ LeadSet T v D ζ t, ∀ ξ' ∈ LeadSet T v D ζ t, ∃ μ ∈ LeadSet T v D ζ t, v (μ ^ p - ξ ^ (p - 1) * ξ') < 1
def GeometricMeansOfLeads : Prop := ForAllSmoothInertialTowers fun p _ _ T v D ζ t => ∀ (a : ℕ) (ξ : Fin (p ^ a) → T.KK), (∀ i, ξ i ∈ LeadSet T v D ζ t) → ∃ μ ∈ LeadSet T v D ζ t, v (μ ^ p ^ a - ∏ i, ξ i) < 1
def LeadingTermTraces : Prop := ForAllSmoothInertialTowers fun p _ Y T v D ζ t => ∀ (H : Subgroup t.range) (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ, H.Normal → IsOpen (H : Set t.range) → (∀ d ∈ H, d.1 ∈ O) → v ξ ≤ 1 → IsLeadApproximation T v D ζ e ξ 1 →
  ∑ᶠ q : t.range ⧸ H, T.af q.out ξ ∈ LeadSet T v D ζ t
def OfF : Prop := (S0 → KummerNormalForm ∧ ST ∧ UnramifiedStepLemma) ∧ (S0 → KummerNormalForm → ST → MeanOfTwoLeadingTerms) ∧ (S0 → KummerNormalForm → ST → UnramifiedStepLemma → AllLayersSmoothWithCoordinate) ∧ (AllLayersSmoothWithCoordinate → KummerFormExists) ∧ (S0 → KummerNormalForm → ST → UnramifiedStepLemma → AllLayersSmoothWithCoordinate → KummerFormExists → LeadDivisionLemma ∧ (MeanOfTwoLeadingTerms → LeadNormsLemma → LeadDivisionLemma → LeadingTermsFormGroup₂ → G2)) ∧ (AllLayersSmoothWithCoordinate → KummerFormExists → LeadingTermsFormGroup₂ ∧ LeadingTermTraces) ∧ (LeadingTermsFormGroup₂ → G2 → GeometricMeansOfLeads)
end ProPGrothendieck.CurveTowers.F
