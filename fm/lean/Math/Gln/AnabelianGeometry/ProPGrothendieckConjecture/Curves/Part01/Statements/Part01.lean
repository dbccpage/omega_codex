import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
def Kv {F : Type} [Field F] (σ : RingAut F) (V : ValuationSubring F) : Prop := ∀ a, σ a ∈ V ↔ a ∈ V
def IsUnramifiedOverLayer {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (O : Subgroup Y.Q) (y : T.KK) : Prop := ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ d ∈ O, Kv (T.af d) V → T.af d y = y
def ForAllMarkedKummerData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subgroup Y.Q → IntermediateField (Qb p) T.KK → (_ _ : Qb p) → (_ _ : T.KK) → Prop) : Prop :=
  ForAllCoverLayers fun p _ Y T v D x O L => ∀ (ζ η : Qb p) G y, IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + η ^ p • G → IsUnramifiedOverLayer T O y → R p Y T v D x O L ζ η G y
def A0 : Prop := ForAllCoverLayers fun p _ _ T v _ x O L => ∀ (ζ : Qb p) y W, IsPrimitiveRoot ζ p → y ≠ 0 → y ^ p ∈ L → IsSpecialFibrePoint₂ p v W → (∀ V, PlaceLiesInResidueDisc L x W V → ∀ d ∈ O, Kv (T.af d) V → T.af d y = y) → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, ∃ η : Qb p, y ^ p = g ^ p * (1 + η ^ p • G) ∧ W.valuation (1 + η ^ p • G) = 1 ∧
  (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ CurveTowers.F.ResidueNotPthPower v L G)
def A1 : Prop := ForAllMarkedKummerData fun p _ _ T v D x O L ζ η G y => (‖ζ - 1‖ < ‖η‖ → ‖η‖ ≤ 1 → CurveTowers.F.ResidueNotPthPower v L G → ReducesToRegularForm v D L (D G / y ^ p)) ∧ (η = ζ - 1 → ∀ W, IsSpecialFibrePoint₂ p v W → (∃ g ∈ L, ∃ G' ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + η ^ p • G')) ∧
  ∀ d ∈ O, Kv (T.af d) W → T.af d y = y)
def A3 : Prop := ForAllMarkedKummerData fun _ _ _ T v _ _ O L ζ η _ y => η = ζ - 1 → ∀ d ∈ O, ∀ a ∈ L⟮y⟯, v (T.af d a) = v a
def A4 : Prop := ForAllMarkedKummerData fun p _ _ _ v D x _ L ζ η _ y => η = ζ - 1 → ∀ L', L' = L⟮y⟯.restrictScalars (Qb p) → Gd v D L' x ∧ (HasNoExactRegularForm v D L → HasNoExactRegularForm v D L')
def D1 : Prop := ForAllCoverLayers fun p _ _ T v D x _ L => ∀ n, IsFunctionFieldOfGenus (Qb p) L (n - 1) → n ≠ 0 → (∀ ξ : Fin n → T.KK, (∀ i, ReducesToRegularForm v D L (ξ i)) → ¬ G.IsIndependentModMaximalIdeal (p := p) v ξ) ∧
  ∀ (a : Fin n → T.KK) (k : ℕ), (∀ i, x ^ k * a i ∈ ModelChart L x) → ∃ (c : Fin n → Qb p) (i : _), ‖c i‖ = 1 ∧ (∀ j, ‖c j‖ ≤ 1) ∧ ∃ b ∈ ModelChart L x, ∃ b' ∈ ModelChart L x⁻¹, v (∑ j, c j • a j - b - b') < 1
def B0 : Prop := ForAllCoverLayers fun p _ _ T v D x O L => ∀ y W V s, ∀ d ∈ O, y ^ p ∈ L → IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → PlaceLiesInResidueDisc L x W V → Kv (T.af d) V → T.af d y ≠ y →
  (∀ V', PlaceLiesInResidueDisc L x W V' → (∀ a ∈ L, a ∈ V' ↔ a ∈ V) ∨ ∀ d ∈ O, Kv (T.af d) V' → T.af d y = y) → W.valuation (p * D y / y / D s * s) = 1
section
variable {p : ℕ} [Fact p.Prime] {Y Y' : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
def cu (i : Fin (r + 1)) (q : Y.Q) : Y.Q := q * S.c i (ofAdd 1) * q⁻¹
def IsGoodOrdinaryGenusOne : Prop := Y.g = 1 ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1 ∧ Gd v D (fx (Qb p) T.af ⊤) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af ⊤) ∧ ∃ V : Fin (r + 1) → ValuationSubring T.KK, (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ (∀ d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)) ∧
  ∀ k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) ∧ ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
def MarkPowerSubgroup (a : ℕ) : Subgroup Y.Q := (Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1) ^ p ^ a)).topologicalClosure
def KillsSubgroup {O : Subgroup Y.Q} (K : Subgroup Y.Q) (e : O →* Multiplicative ℤ_[p]) : Prop := K ≤ O ∧ ∀ d : O, d.1 ∈ K → e d = 1
def LeadsKillingSubgroup (ζ : ℕ → Qb p) (K H : Subgroup Y.Q) : Set T.KK := {ξ | v ξ ≤ 1 ∧ ∃ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), H ≤ O ∧ KillsSubgroup K e ∧ IsLeadApproximation T v D ζ e ξ 1}
def IsLogFormClassOfLayer (ζ : ℕ → Qb p) (U : OpenSubgroup Y.Q) (m : T.KK) (R : Fin (r + 1) → Y.Q → Prop) : Prop := DistinguishedElements T v ⊆ U ∧ ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], (∃ y, Km T ζ l 1 y ∧ m = p * D y / y) ∧ IsLeadApproximation T v D ζ l m 1 ∧
  ∀ i q (d : U.toSubgroup), d = cu S i q → (R i q → IsUnit (l d).toAdd) ∧ (¬ R i q → l d = 1)
def SubfieldSubgroupRelation (N : Subfield T.KK) (K : Subgroup Y.Q) : Prop := ∀ τ : T.KK ≃ₐ[N] T.KK, ∀ z ∈ fx (Qb p) T.af K, τ z ∈ fx (Qb p) T.af K
def IsKernelFixedSubtower (π : Y.Q →* Y'.Q) (T' : BranchedGaloisCover (Qb p) Y'.Q) (ι : T'.KK →ₐ[Qb p] T.KK) : Prop := Continuous π ∧ Function.Surjective π ∧ ι.fieldRange = fx (Qb p) T.af π.ker ∧ ∀ d a, ι (T'.af (π d) a) = T.af d (ι a)
def IsLevelOfPrimePowerOrder (a : ℕ) (I : Set Y.Q) (π : Y.Q →* Y'.Q) (P : OpenSubgroup Y'.Q) {n : ℕ} (z : Fin (n + 2) → P.toSubgroup) : Prop := Continuous π ∧ Function.Surjective π ∧ π.ker = MarkPowerSubgroup S a ∧ Y'.g = 1 ∧ IsFreeProPOn₂ p z ∧ (z 0).1 ∈ π '' I ∧ (z 1).1 ∈ π '' I ∧
  (∀ q, ∃ o ∈ P, o⁻¹ * q ∈ π '' I) ∧ EveryClassIsNormBelow P ∧ (¬ ⁅P.toSubgroup, P.toSubgroup⁆ ≤ (Subgroup.closure {y ∈ P | ∃ q t, y = π (q * S.c 0 t * q⁻¹)}).topologicalClosure) ∧ ∀ O ≤ P,
    Y'.nn O.toSubgroup * p ^ a = (p ^ a + (p ^ a - 1) * r) * O.toSubgroup.index ∧ (∃ (k : ℕ) (y : Fin (k + 2) → O.toSubgroup), IsFreeProPOn₂ p y ∧ Y'.nn O.toSubgroup = k + 1) ∧
    ∀ q k (d : O.toSubgroup), d = π (cu S 0 q) ^ p ^ k → ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e d ≠ 1
end
def ForAllGenusOneSurfaceGroups₂ (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (r : ℕ), CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q → Subgroup Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) r S (t : Y.Q →* Y.Q), IsRetractionOfRank 1 t → (∀ i, cu S i 1 ∈ t.ker) → R p Y r S t.ker
def ClassesWithTwoPoles : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) r (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (U : OpenSubgroup Y.Q), EveryClassIsNormBelow (Y := Y) ⊤ ∧ ((∀ i q, cu S i q ∈ U) → (∀ l : U.toSubgroup →* Multiplicative (ZMod p), Continuous l →
  ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (l d).toAdd ∧ (l d = 1 → ∀ i q, d = cu S i q → e d = 1)) ∧ ∀ i q j o, ¬ (i = j ∧ q * o⁻¹ ∈ U) →
    ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ k s (d : U.toSubgroup), d = cu S k s → (k = i ∧ s * q⁻¹ ∈ U → e d = ofAdd 1) ∧ (¬ (k = i ∧ s * q⁻¹ ∈ U) → ¬ (k = j ∧ s * o⁻¹ ∈ U) → e d = 1))
def GenusOneGroupStatement : Prop := ForAllGenusOneSurfaceGroups₂ fun p _ _ _ S I => ∀ a ≠ 0, ∃ (Y' : Su p) (π : _) (P : OpenSubgroup Y'.Q) (n : ℕ) (z : Fin (n + 2) → _), IsLevelOfPrimePowerOrder S a I π P z
def G9 : Prop := ForAllGenusOneSurfaceGroups₂ fun p _ _ _ S I => ∀ a (Y' : Su p) π (P : OpenSubgroup Y'.Q) n (z : Fin (n + 2) → _) (τ : Y'.Q →* Multiplicative ℤ_[p]) (H : OpenSubgroup Y'.Q) γ, IsLevelOfPrimePowerOrder S a I π P z → Continuous τ → τ ≠ 1 → τ γ = 1 → γ ∉ H →
  ∃ k E, ∃ b ∈ π '' I, OrdinarySubgroupMapCondition (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ k) E ∧ τ b = 1 ∧ b ∈ H.toSubgroup.normalCore ∧ E (γ * b * γ⁻¹) ≠ E b
def MarkedLayerLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y Y' : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) v D x r (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) π (T' : BranchedGaloisCover (Qb p) Y'.Q) ι, IsGoodOrdinaryGenusOne T v D x S → IsKernelFixedSubtower T π T' ι → π.ker ≤ MarkPowerSubgroup S 0 → CentralizerFixesRootsOfUnity T'
def ForAllMarkedGenusOneTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → ∀ r, CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q → Prop) : Prop :=
  ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) r S, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsGoodOrdinaryGenusOne T v D x S → R p Y T v D x ζ r S
def MarkedFrameLemma : Prop := ForAllMarkedGenusOneTowers fun p _ Y T v D x ζ _ S => IsOrdinaryFrame T v D x ⊤ ∧ (∀ i q, cu S i q ∈ DistinguishedElements T v) ∧ (∃ m, v m = 1 ∧ IsLogFormClassOfLayer T v D S ζ ⊤ m fun _ _ => False) ∧ ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → G.HasNoExactRegularForm v D (fx (Qb p) T.af U) ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af U) 1 ∧
  Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : U.toSubgroup, d.1 ∈ DistinguishedElements T v → l d = 1} = p
def CentralMapsMoveResidues : Prop := AW fun p _ _ T v D x _ _ => ∀ N, IsModelSubfield T N → IsOrdinaryFrame T v D x ⊤ → ∃ f ≠ 0, ∀ c : Qb p, ‖c‖ ≤ 1 → (∀ σ ∈ OrdinaryTowerAutomorphisms T v N, σ x = x → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1) → ∃ s, ‖c ^ p ^ (f * p ^ s) - c‖ < 1
def P0 : Prop := ForAllMarkedGenusOneTowers fun p _ Y T v D x ζ r S => ∀ N m, IsModelSubfield T N → v m = 1 → IsLogFormClassOfLayer T v D S ζ ⊤ m (fun _ _ => False) → ∃ (X : CurveTowers.S.CharPTower p) (A : Subring T.KK) (f : A →+* X.E) (ρ : Y.Q →* X.F) (t : A) (C : Fin (r + 1) → ValuationSubring X.E),
  H.IsUnramifiedOrdinaryGenusOne X ∧ t = m ∧ f t ∈ X.M ⊤ ∧ H.TowerRootsFormsAndMaps X C (f t) ∧ (∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ DistinguishedElements T v, T.af d a = a) ∧ (∀ a, f a = 0 ↔ v a < 1) ∧ Continuous ρ ∧ Function.Surjective ρ ∧ (ρ.ker : Set Y.Q) = DistinguishedElements T v ∧
  (∀ (a a' : A), (∀ d, a' = T.af d a → f a' = ρ d • f a) ∧ (a' = D a → f a' = X.d (f a))) ∧ (∀ b, X.IsFixedBySubgroup₆ ⊤ b → ∃ a : A, a.1 ∈ fx (Qb p) T.af ⊤ ∧ f a = b) ∧ (∀ w, H.PlaceCondition X ⊤ C w → ∃ W s, IsUnbranchedDiscParameter T v x W s ∧ ∀ a : A, a.1 ∈ W ↔ f a ∈ w) ∧
  ∀ (U : OpenSubgroup Y.Q) z, DistinguishedElements T v ⊆ U → (z ∈ H.Lo X (U.toSubgroup.map ρ) C ⊤ (f t) → ∃ a : A, f a = z * f t ∧ IsLogFormClassOfLayer T v D S ζ U a fun i q => z ∉ ρ q • C i) ∧
    ∀ (a : A) R, f a = z * f t → IsLogFormClassOfLayer T v D S ζ U a R → z ∈ H.Lo X (U.toSubgroup.map ρ) C ⊤ (f t) ∧ ∀ i q, R i q ↔ z ∉ ρ q • C i
def M2 : Prop := ForAllMarkedGenusOneTowers fun p _ Y T v D _ ζ _ S => ∀ (t : Y.Q →* Y.Q) U m m' R R' a, IsRetractionOfRank 1 t → (t.ker : Set Y.Q) = DistinguishedElements T v → IsLogFormClassOfLayer T v D S ζ U m R → IsLogFormClassOfLayer T v D S ζ U m' R' → (∀ i q, R' i q → i = 0) →
  ∃ ξ ∈ LeadsKillingSubgroup T v D ζ (MarkPowerSubgroup S a) (t.range ⊓ U), v (ξ ^ p ^ a - m ^ (p ^ a - 1) * m') < 1
def K1 : Prop := ForAllMarkedGenusOneTowers fun p _ Y T v D _ ζ _ S => ∀ m, v m = 1 → IsLogFormClassOfLayer T v D S ζ ⊤ m (fun _ _ => False) → ∃ U m', IsLogFormClassOfLayer T v D S ζ U m' (fun i _ => i = 0) ∧ (∀ d, ∃ k : ℕ, v (T.af d m' - m' - k * m) < 1) ∧ ∀ t : Y.Q →* Y.Q, IsRetractionOfRank 1 t → (t.ker : Set Y.Q) = DistinguishedElements T v →
  ∃ (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : _) (e : _), t.range ⊔ MarkPowerSubgroup S 0 ≤ τ.ker ∧ IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1 ∧ T₀ ∈ DistinguishedElements T v ∧ τ T₀ = ofAdd 1 ∧ IsNormCompatibleOverLayer T v D ζ τ T₀ U m' e ∧ ∀ b, KillsSubgroup (MarkPowerSubgroup S 0) (e b) ∧
    ∀ a, b ≠ 0 → ∃ w, IsPowerDifferenceModP τ T₀ a (e b) w ∧ KillsSubgroup (MarkPowerSubgroup S 0) w
def M3 : Prop := ForAllCoversWithCharacter fun p _ Y T v D _ ζ τ T₀ m => ∀ U m' e w (K : Subgroup Y.Q), K.Normal → IsNormCompatibleOverLayer T v D ζ τ T₀ U m' e → IsPowerDifferenceModP τ T₀ 1 (e 1) w → KillsSubgroup K w → ∃ ξ ∈ LeadsKillingSubgroup T v D ζ K τ.ker, v ((ξ / m) ^ p - ((m' / m) ^ p - m' / m)) < 1
def SU : Prop := ForAllMarkedGenusOneTowers fun p _ Y T v D x ζ _ S => ∀ (Y' : Su p) (π : Y.Q →* Y'.Q), Continuous π → Function.Surjective π → π.ker ≤ MarkPowerSubgroup S 0 → Y'.g = 1 → ∃ (T' : BranchedGaloisCover (Qb p) Y'.Q) (ι : _) (v' : AbsoluteValue T'.KK ℝ) (D' : Derivation (Qb p) T'.KK T'.KK) (x' : _),
  IsKernelFixedSubtower T π T' ι ∧ (∀ a, v' a = v (ι a) ∧ ι (D' a) = D (ι a)) ∧ ι x' = x ∧ IsOrdinaryFrame T' v' D' x' ⊤ ∧ DistinguishedElements T' v' = π '' DistinguishedElements T v ∧ (∀ N, IsModelSubfield T N → SubfieldSubgroupRelation T N π.ker → IsModelSubfield T' (N.comap ι.toRingHom)) ∧ (∀ W s, IsUnbranchedDiscParameter T v x W (ι s) → IsUnbranchedDiscParameter T' v' x' (W.comap ι.toRingHom) s ∧
    ∀ N n, Tm T v x W (ι s) N n → Tm T' v' x' (W.comap ι.toRingHom) s (N.comap ι.toRingHom) n) ∧ ∀ (O : OpenSubgroup Y.Q) e ξ, KillsSubgroup π.ker e → IsLeadApproximation T v D ζ (O := O.toSubgroup) e ξ 1 →
      ∃ (e' : O.toSubgroup.map π →* Multiplicative ℤ_[p]) (ξ' : _), (∀ d d', d'.1 = π d.1 → e' d' = e d) ∧ v (ι ξ' - ξ) < 1 ∧ IsLeadApproximation T' v' D' ζ e' ξ' 1
def RationalCusps : Prop := ForAllMarkedGenusOneTowers fun _ _ _ T _ _ _ _ _ S => ∀ N, IsModelSubfield T N → ∃ N' ≥ N, IsModelSubfield T N' ∧ ∀ a, SubfieldSubgroupRelation T N' (MarkPowerSubgroup S a)
def TowerMembers : Prop := ForAllMarkedGenusOneTowers fun p _ Y T _ _ _ _ _ S => ∀ N, IsModelSubfield T N → ∃ᶠ a in atTop, ∃ (Y' : Su p) (π : _) (P : OpenSubgroup Y'.Q) (n : ℕ) (z : Fin (n + 2) → _) (I : Set Y.Q) (T' : BranchedGaloisCover (Qb p) Y'.Q) (ι : _), IsLevelOfPrimePowerOrder S a I π P z ∧ IsKernelFixedSubtower T π T' ι ∧
  ∀ U, A.FirstTwoGenerateQuotient z U → ∃ O : OpenSubgroup Y'.Q, O.toSubgroup ≤ U.toSubgroup.map P.toSubgroup.subtype ∧ ContainsCharacterBall p fun ψ => CoverCharacterCondition T' (N.comap ι.toRingHom) O.toSubgroup ψ ∧ ∀ q, ∃ (k : ℕ) (d : O.toSubgroup), d = π (cu S 0 q) ^ k ∧ ψ d ≠ 1
def OfB : Prop := (OrdinaryDiscs → A0 ∧ B0 ∧ (A0 → A1) ∧ (A1 → A3 ∧ (A3 → A4))) ∧ (ClassesWithTwoPoles → MarkedLayerLemma ∧ GenusOneGroupStatement) ∧ (LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDiscs → A0 → A1 → A3 → A4 → D1 → B0 → ClassesWithTwoPoles → MarkedFrameLemma ∧ (MarkedFrameLemma → (CentralMapsMoveResidues → P0) ∧ K1 ∧ SU ∧ (D2 → M2))) ∧ (LayersAreSmooth → OrdinaryKummerFormExists → C2 → D2 → M3) ∧
  (MarkedFrameLemma → MarkedLayerLemma → GenusOneGroupStatement → G9 → P0 → H.L0 → H.OneZeroFunctionIsTraceOfMeans → M2 → K1 → M3 → SU → RationalCusps → LeadSumsAndMeansUnramified → LeadingTermsFormGroup → TracesStatement → ConjugationAuxStatement → MarkedCoreLemma → P.CharacterBallWithTails → TowerMembers) ∧ (MarkedLayerLemma → TowerMembers → A.OrdinaryOrbitLemma)
end ProPGrothendieck.CurveTowers.A.P
