import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
def AreCuspPlaces (V : Fin (r + 1) → ValuationSubring T.KK) : Prop := (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ∀ d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)) ∧ ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
variable (Y) in
structure Lw where
  U : OpenSubgroup Y.Q
  K : Subgroup Y.Q
  τ : U.toSubgroup →* Multiplicative ℤ_[p]
  (Nn a : ℕ)
  cl : ClassKillsSubgroup K τ ∧ IsClosed (K : Set Y.Q) ∧ (K.subgroupOf U.toSubgroup).Normal
variable (l : Lw Y)
def Lw.IsGeneratedByDeepCusps (a : ℕ) : Prop := l.K ≤ (Subgroup.closure {w ∈ l.K | ∃ i o t, (o * S.c i t * o⁻¹) ^ p ^ a = w}).topologicalClosure
structure FreeLayerCuspidal where
  O : OpenSubgroup Y.Q
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : TotallyDisconnectedSpace P]
  n : ℕ
  z : Fin (n + 2) → P
  q : O.toSubgroup →* P
  fe : A.IsFreeProPOn₂ p z ∧ Continuous q ∧ Function.Surjective q ∧ q.ker.map O.toSubgroup.subtype = l.K ∧ O ≤ l.U
  ge : ¬ commutator P ≤ (Subgroup.closure (q '' {d | ∃ i o t, d.1 = o * S.c i t * o⁻¹})).topologicalClosure
  rk : ∀ W : OpenSubgroup P, (∃ (k : ℕ) (y : Fin (k + 2) → W.toSubgroup), A.IsFreeProPOn₂ p y ∧ k ≠ 0 ∧ (k + 1) * p ^ l.a = l.Nn * (O.toSubgroup.relIndex l.U.toSubgroup * W.toSubgroup.index)) ∧
    ∀ (d : O.toSubgroup) (w : W.toSubgroup) i o t, d.1 = o * S.c i t * o⁻¹ → w = q d → w ≠ 1 → ∃ e : W.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e w ≠ 1
attribute [instance] FreeLayerCuspidal.p1 FreeLayerCuspidal.p2 FreeLayerCuspidal.p3 FreeLayerCuspidal.p4 FreeLayerCuspidal.p5
variable {S l} (P : FreeLayerCuspidal S l)
def FreeLayerCuspidal.up (W : Subgroup P.P) : Subgroup Y.Q := (W.comap P.q).map P.O.toSubgroup.subtype
def FreeLayerCuspidal.HasRamifiedCuspidalLayers (I : Set Y.Q) : Prop := ∀ W H, A.FirstTwoGenerateQuotient P.z W → H = P.up W.toSubgroup → (∀ b, ∀ u ∈ l.U, ∃ d ∈ I, u * d⁻¹ ∈ H ⊓ B.CharacterLevelSubgroup₂ l.τ b) ∧
  ∀ J, J = I ∩ l.τ.ker.map l.U.toSubgroup.subtype → ∀ γ ∈ J, γ ∉ H → ∃ k E, ∃ a ∈ J, IsClassKillingSubgroup l.K (H ⊓ B.CharacterLevelSubgroup₂ l.τ k) E ∧ (∀ d ∈ l.U, d * a * d⁻¹ ∈ H) ∧ E (γ * a * γ⁻¹) ≠ E a
variable (l) (N : Subfield T.KK) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (X : T.KK)
def Lw.IsNormCompatibleCuspidalFamily (V : Subgroup Y.Q) (t : Y.Q) (e w : ℕ → Y.Q → ℤ_[p]) : Prop := ∀ k, IsClassKillingSubgroup l.K (B.CharacterLevelSubgroup₂ l.τ k ⊓ V) (e k) ∧ IsClassKillingSubgroup l.K (B.CharacterLevelSubgroup₂ l.τ k) (w k) ∧ ∀ d ∈ V,
  (d ∈ B.CharacterLevelSubgroup₂ l.τ k → (p : ℤ_[p]) ∣ w k d - (e k (t⁻¹ * d * t) - e k d)) ∧ (d ∈ B.CharacterLevelSubgroup₂ l.τ (k + 1) → e k d = ∑ i ∈ Finset.range p, e (k + 1) ((t ^ (i * p ^ k))⁻¹ * d * t ^ (i * p ^ k)))
def CuspidalCircleCondition : Prop := D X = 1 ∧ v X = 1 ∧ ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 2 ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ ∃ y, Km T ζ l.τ k y ∧ v (y ^ p ^ k - 1 - ϱ 0 • X) < ‖ϱ 0‖) ∧
  ∃ V ≤ l.U, ∃ (t : l.U.toSubgroup) (e w : _) (e' : V.toSubgroup →* Multiplicative ℤ_[p]), DistinguishedElements T v ∩ l.U ⊆ V ∧ t.1 ∈ DistinguishedElements T v ∧ l.τ t = ofAdd 1 ∧ l.IsNormCompatibleCuspidalFamily V t e w ∧ (∀ d, (e' d).toAdd = e 0 d) ∧ IsLeadApproximation T v D ζ e' X⁻¹ 1
def CuspidalDiscCondition (n : ℕ) : Prop := ∃ (W : ResidueDisc₂ T.KK) (c : Qb p) (g : ℕ) (x : ℤ), IsDiscParameter₂ v D (fx _ T.af l.U) W (X - 1) ∧ IsUnbranchedOverDisc T l.K l.U W ∧ n.Coprime g ∧ g ≠ 0 ∧ IsCoprime x n ∧ ‖c‖ ^ (n * g) = (p : ℝ) ^ x ∧
  ∀ σ ∈ InertialCentralizer T N ∅, σ (c • X) = c • X ∧ (∀ a ∈ fx (Qb p) T.af l.U, v (σ a) = v a) ∧ (σ X = X → σ '' W.A = W.A)
variable {l}
def CuspidalLeadCondition (n : ℕ) : Prop := ∃ (e : P.O.toSubgroup →* Multiplicative ℤ_[p]) (c : Qb p) (ξ : T.KK) (g A C : ℕ), ClassKillsSubgroup l.K e ∧ ‖c‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c‖ ^ 8 ∧ IsLeadApproximation T v D ζ e (c • ξ) ‖c‖ ∧
  v (ξ ^ p ^ C * X ^ g - (X ^ n - 1) ^ p ^ A) < 1 ∧ n * p ^ A * p ^ l.a = l.Nn * p ^ C
def CuspidalModelCondition (e : ℕ) : Prop := ∃ (v : AbsoluteValue T.KK ℝ) (D : _) (ζ ϱ : ℕ → Qb p) (X : _) (n : ℕ), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) ∧
  IsSmoothWithCoordinate v D (fx _ T.af l.U) X ∧ n.Coprime (p * e) ∧ P.HasRamifiedCuspidalLayers (DistinguishedElements T v ∩ l.U) ∧ CuspidalCircleCondition T l v D ζ ϱ X ∧ CuspidalDiscCondition T l N v D X n ∧ CuspidalLeadCondition T P v D ζ X n
def CuspNontrivialWithAllTails (O : Subgroup P.P) (ψ : O →* ℂ_[p]) : Prop := (∀ i o, (∀ (d : P.O.toSubgroup) t, d.1 = o * S.c i t * o⁻¹ → P.q d = 1) ∨ ∃ (d : P.O.toSubgroup) (w : O) (t : _), d.1 = o * S.c i t * o⁻¹ ∧ w = P.q d ∧ ψ w ≠ 1) ∧
  ∃ (d : P.O.toSubgroup) (w : O) (m k : ℕ) (y : Fin (k + 2) → O), w = P.q d ∧ IsPrimitiveRoot (ψ w) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ A.IsFreeProPOn₂ p y ∧ M.HasConjugateTails (InertialCentralizer T N ∅) (fx (Qb p) T.af (P.up (ψ.ker.map O.subtype))) (T.af d) m (k + 1)
variable (S) (x : T.KK) (V : Fin (r + 1) → ValuationSubring T.KK)
def HasFormWithZerosAtFirstCusp : Prop := Y.g = γ ∧ 2 ≤ γ ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) γ ∧ Gd v D (fx (Qb p) T.af ⊤) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af ⊤) ∧ AreCuspPlaces T S V ∧ (∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) ∧
  ∃ ξ, ReducesToRegularForm v D (fx (Qb p) T.af ⊤) ξ ∧ ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt (fx (Qb p) T.af ⊤) W s → W.valuation (ξ / D s) < 1 → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V 0)
end
def CuspidalLayerLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) γ r (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) V, 2 ≤ γ → AreCuspPlaces T S V → CentralizerFixesRootsOfUnity T
def ForAllCuspidalTowers₂ (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), Lw Y → Subfield T.KK → AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → T.KK → Subgroup Y.Q → Prop) : Prop :=
  K.AV fun p _ Y T v D ζ U X => ∀ (l : Lw Y) N (I : Subgroup Y.Q), U = l.U → IsModelSubfield T N → CentralizerFixesRootsOfUnity T → I = DistinguishedElements T v ∩ U → D X = 1 → R p Y T l N v D ζ X I
def CuspidalLocalTowerLemma : Prop := ForAllCuspidalTowers₂ fun p _ Y T l N v D ζ _ I => (∀ f : ℕ → ℕ, ∃ c : B.Lc T N v D l.K I, ∀ O, c.Y'.nn O = max 2 (f O.index)) ∧ ∀ c : B.Lc T N v D l.K I, (∀ d, d ∈ L.LocalGroupSubset c.T' c.v') ∧ (fx (Qb p) c.T'.af ⊤).map c.ι = fx _ T.af (I ⊔ l.K) ∧
  ∀ (H : OpenSubgroup Y.Q) (e : H.toSubgroup →* Multiplicative ℤ_[p]) (O : Subgroup c.Y'.Q), H ≤ l.U → ClassKillsSubgroup l.K e → O = (H.toSubgroup.subgroupOf I).map c.π → IsOpen (O : Set c.Y'.Q) ∧ O.index = H.toSubgroup.relIndex I ∧
    ∃ e' : O →* Multiplicative ℤ_[p], Continuous e' ∧ (∀ (d : I) (d' : O) (h : H.toSubgroup), d' = c.π d → h.1 = d → e' d' = e h) ∧ (∀ m y, Km T ζ e m y → ∃ y', c.ι y' = y ∧ L.Km c.T' ζ e' m y') ∧
      ∀ ξ ρ, IsLeadApproximation T v D ζ e ξ ρ → ∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ L.IsLocalLeadApproximation c.T' c.v' c.D' ζ e' ξ' ρ
def B1 : Prop := ForAllCuspidalTowers₂ fun p _ _ T l N v D _ X I => ∀ (c : B.Lc T N v D l.K I) X' n, c.ι X' = X → CuspidalDiscCondition T l N v D X n → (∀ (g : ℕ) (x : ℤ) (b : Qb p), n.Coprime g → g ≠ 0 → IsCoprime x n → ‖b‖ ^ (n * g) = (p : ℝ) ^ x →
  ∃ Φ ∈ InertialCentralizerPResidual T N ∅, ∃ b' ω, Φ (algebraMap _ _ b) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1) → ¬ p ∣ n → IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' ∧ ∃ W : Qb p → ResidueDisc₂ c.T'.KK, L.CircleFieldAndGroup c.T' c.v' c.Γ (W '' {ω | ω ^ n = 1}) ∧
    ∀ ω, ω ^ n = 1 → L.IsUnbranchedDiscParameter₂ c.T' c.v' c.D' (W ω) (X' - algebraMap _ _ ω) ∧ ∀ ω', ω' ^ n = 1 → ∃ Φ ∈ L.LocalTowerAutomorphisms c.T' c.v' c.Γ, Φ '' L.LocalDiscRegularFunctions c.T' (W ω) = L.LocalDiscRegularFunctions c.T' (W ω') ∧ ∃ g : padicAbsGaloisGroup p, ∀ b, Φ (algebraMap _ _ b) = algebraMap _ _ (g b)
def B3 : Prop := ForAllCuspidalTowers₂ fun p _ Y T l N v D ζ X I => ∀ (c : B.Lc T N v D l.K I) X' γ r (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (P : FreeLayerCuspidal S l) (O : OpenSubgroup P.P) (O' : Subgroup c.Y'.Q) (𝓛 : Set (O' →* Multiplicative ℤ_[p])), c.ι X' = X → IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' →
  O' = ((P.up O.toSubgroup).subgroupOf I).map c.π → c.Y'.nn O' * p ^ l.a = l.Nn * (P.up O.toSubgroup).relIndex l.U.toSubgroup → (∀ e, e ∈ 𝓛 ↔ ∃ E : Y.Q → ℤ_[p], IsClassKillingSubgroup l.K (P.up O.toSubgroup) E ∧ ∀ (d : I) (d' : O'), d' = c.π d → (e d').toAdd = E d) →
  ∀ e ∈ 𝓛, (L.HasLocalZeroOrbit c.T' c.v' c.D' ζ e c.Γ (Qb p)⟮X'⟯ fun a b => ∃ e ∈ 𝓛, e a ≠ e b) → ContainsCharacterBall p (CuspNontrivialWithAllTails T P N O.toSubgroup)
def CuspidalConnectingLemma : Prop := ForAllTowersWithSubfield fun p _ Y T N => CentralizerFixesRootsOfUnity T → ∃ e ≠ 0, ∀ γ r (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) l (P : FreeLayerCuspidal S l), CuspidalModelCondition T P N e → ∀ W, A.FirstTwoGenerateQuotient P.z W → ∃ O ≤ W.toOpenSubgroup, ContainsCharacterBall p (CuspNontrivialWithAllTails T P N O.toSubgroup)
def ForAllCuspidalTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → ∀ γ r, CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Fin (r + 1) → ValuationSubring T.KK) → Prop) : Prop :=
  A.P.ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) γ r S V, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → HasFormWithZerosAtFirstCusp T S v D x V → R p Y T v D x ζ γ r S V
def CuspidalLeadingTermExists (C : ℕ → ℕ → Prop) : Prop := ForAllCuspidalTowers fun p _ _ T _ _ _ _ γ _ S _ => C p γ → ∀ N, IsModelSubfield T N → ∃ N' ≥ N, IsModelSubfield T N' ∧ ∀ e ≠ 0, ∃ᶠ a in atTop, ∃ (l : _) (P : FreeLayerCuspidal S l), l.IsGeneratedByDeepCusps S a ∧ CuspidalModelCondition T P N' e
def Mw {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (Qb p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {M : IntermediateField (Qb p) Ω} {h : Ge M →* Q} (l : A.LayerWithFilledCusps h) (𝓘 : Set (Set Q)) (a : ℕ) : Prop :=
  l.q.ker.map l.O.toSubgroup.subtype ≤ (Subgroup.closure ((· ^ p ^ a) '' ⋃₀ 𝓘)).topologicalClosure
def SurfaceWordWithFirstCusp : Prop := A.ForAllCurvesGenusTwoOrMore fun p _ _ Q _ _ _ _ _ M _ _ _ 𝓘 => ∀ g, ∀ H ∈ 𝓘 \ {{1}}, IsFunctionFieldOfGenus (Qb p) M g → 2 ≤ g ∧ ∃ (r : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p g (r + 1) Q), H = Set.range (S.c 0) ∧ 𝓘 \ {{1}} = {H | ∃ i q, H = MulAut.conj q '' Set.range (S.c i)}
def CuspidalOrbitLemma (C : ℕ → ℕ → Prop) : Prop := A.ForAllCurvesGenusTwoOrMore fun p _ Ω _ _ _ _ _ _ M _ _ h 𝓘 => ∀ g, IsFunctionFieldOfGenus (Qb p) M g → C p g → IsOrdinaryCanonicalOnCusp h → ∀ T : Finset Ω, (∀ z ∈ T, z ∈ M) → ∃ᶠ a in atTop, ∃ l : A.LayerWithFilledCusps h, Mw l 𝓘 a ∧ l.LevelOrbitCondition T
def Q1 : Prop := A.ForAllCurveExtensions fun _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => (∃ᶠ a in atTop, ∃ l : A.LayerWithFilledCusps h, Mw l 𝓘 a ∧ l.FilledLayerCondition ι j π) → ∀ O : OpenSubgroup Q, A.ActionsAgreeNearOne (⋃₀ 𝓘) ι h j π O.toSubgroup
def OfB : Prop := (K.SmoothLayersFormModPower → CuspidalLocalTowerLemma ∧ (CuspidalLocalTowerLemma → (B.DiscOverInertiaField → B.UniqueUpToLayer → B.OtherParametersLemma → B.InertialCentralizerLemma → B.C4 → L.LocalDiscPointsLemma → L.LocalDiscEquivariance → B1) ∧ (L.LocalDiscAuxiliaryLemma → L.TM → B3) ∧ (B.TameMapLemma → B1 → B3 → L.GenusOneCoreLemma → CuspidalConnectingLemma))) ∧ (∀ C, SurfaceWordWithFirstCusp → CuspidalLayerLemma → CuspidalLeadingTermExists C → CuspidalConnectingLemma → CuspidalOrbitLemma C) ∧ (A.FieldMapsAct → Q1) ∧
  (A.OneLevelConclusion → Q1 → A.Q2 → A.D3 → A.OrdinaryTailsGiveRigidCharacters → A.CharacterAuxStatement → (CuspidalOrbitLemma (fun p g => ∃ u, 2 * g = p ^ u + 1) → C0) ∧ (CuspidalOrbitLemma ⊤ → CanonicalCuspTheorem))
end ProPGrothendieck.CurveTowers.W
