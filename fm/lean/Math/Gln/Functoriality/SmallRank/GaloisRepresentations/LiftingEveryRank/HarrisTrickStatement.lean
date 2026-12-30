import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
def LiftG : Prop := ∀ (l n u : ℕ) (a : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)), l ≠ 2 → 1 < n → Odd u → ¬ l ∣ n * u → 2 * a = (n - 1) * (1 - u) → Fd K →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧
    PadicHodge.D.dR n l K P R fun _ => (Multiset.range n).map fun j : ℕ => a + u * j) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ IsAttachedHalfExponent π₁ ι (hf n) R
structure IsPlaceCMType (l : ℕ) (K : Fld) (Φ : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ Φ, P.IsMaximal ∧ (l : Zb) ∈ P
  inv : ∀ P ∈ Φ, ∀ g ∈ Gal K, g • P ∈ Φ
  cj : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ s ∈ Gal (kp K), s ∉ Gal K → (P ∈ Φ ↔ s • P ∉ Φ)
structure HarrisFieldsEveryRank (c : ℕ) (L M Mt L₂ : Fld) (σ : Fin c → G) : Prop where
  pos : 0 < c
  fdL : Fd L
  fdM : Fd M
  le : L ≤ M
  two : (L₂ = L ∧ Mt = M) ∨ (Step 2 L L₂ ∧ Step 2 M Mt)
  twr : FieldTower₃ L₂ Mt
  cap : Gal Mt = Gal M ⊓ Gal L₂
  mem : ∀ j, σ j ∈ Gal L₂ ∧ σ j ∈ Gal (kp L₂)
  real : ∀ j, ∀ c', GreenbergWilesCohomology.Conj c' → (σ j)⁻¹ * c' * σ j * c' ∈ Gal Mt
  rep : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  nor : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal Mt, g * h * g⁻¹ ∈ Gal Mt
  comm : ∀ a ∈ Gal L₂, ∀ b ∈ Gal L₂, a * b * a⁻¹ * b⁻¹ ∈ Gal Mt
variable {l : ℕ} [Fact l.Prime]
def sw (Φ : Set (Ideal Zb)) (τ : Qb →+* Ql l) (x y : ℤ) : ℤ := if ∃ P ∈ Φ, Induces τ P then x else y
def characterInfinityType {c : ℕ} (ι : Ql l ≃+* ℂ) (Φ : Set (Ideal Zb)) (e : ℕ) (w : Fin c → ℤ) (φ : Qb →+* ℂ) : Multiset ℂ :=
  Finset.univ.val.map fun j => ((e - sw Φ (ι.symm.toRingHom.comp φ) (w j) (2 * e - w j) : ℤ) : ℂ)
variable (l) in
def htx (Φ : Set (Ideal Zb)) (n s : ℕ) (a : ℤ) : HodgeTateWeightFamily l :=
  fun τ => (Multiset.range n).map fun j : ℕ => sw Φ τ (a + s * j) (n - 1 - (a + s * j))
def InfinityTypeMatchesHodgeTate {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (h : HodgeTateWeightFamily l) : Prop :=
  ∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => ((n : ℂ) - 1) / 2 - x
def stepProductWeight (m u s : ℕ) (y : ℤ) (j : Fin (m * u)) : ℤ :=
  y + s * ((finProdFinEquiv.symm j).1 : ℕ) + ((finProdFinEquiv.symm j).2 : ℕ)
structure Fil {c : ℕ} (L M Mt L₂ : Fld) [NumberField M] (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (e : ℕ) (Φ : Set (Ideal Zb))
    (w : Fin c → ℤ) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) :
    Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual χ
  att : PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ)
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen W)
  polM : IsPolarisedOnTraces₂ (2 * e) (kp M) M (eps l) (gen (c1 θ))
  inf : ∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
    (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
      characterInfinityType ι Φ e w φ
  auxiliary_property : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph χ P ∧ Ine P ⊓ Gal L ≤ Gal Mt ∧
    ((l : Zb) ∉ P → Unram L P W)
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt ∧ PadicHodge.D.cris c l L P W ∧
    PadicHodge.D.dR c l L P W fun τ => Finset.univ.val.map fun j => sw Φ τ (w j) (2 * e - w j)
namespace T
def AbelianExtensionOfDegreeExists : Prop := ∀ (l c : ℕ) [Fact l.Prime] (K X : Fld), 0 < c → Fd K → FiniteDimensional ℚ X →
  GalOver (kp K) X → ∃ (D : Set (Ideal Zb)) (M : Fld) (σ : Fin c → G), IsSplitPlaceSetAwayFromEll l K D ∧ D.Nonempty ∧
    (∀ P ∈ D, (c : Zb) ∉ P ∧ Dec P ≤ Gal (K ⊔ X) ∧ ∀ j, ∃ g ∈ Ine P, (σ j)⁻¹ * g ∈ Gal M) ∧
    LinearlyDisjointFromGalois K M X ∧ HarrisFieldsEveryRank c K M M K σ ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal M) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal K ≤ Gal M
def HarrisInducedUnramifiedEveryRank : Prop := ∀ (l c e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ)
  (Φ : Set (Ideal Zb)) (T : Finset (Ideal Zb)) (w : Bool → Fin c → ℤ)
  (v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ), 0 < c → IsPlaceCMType l K Φ → (∀ P ∈ T, P ∈ Φ) → ¬ l ∣ c → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) T →
  (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin c → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep c (Ol l)) (χ : Bool → Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K M X ∧ HarrisFieldsEveryRank _ L M M L σ ∧
    (b₀ = false → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, Fil L M M L σ ι e Φ (w b) ∅ (θ b) (W b) (χ b) ∧
      Irr (Gal L ⊓ Gal X) (red (W b)) ∧
      (∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red (W b) g ∈ U) ∧
      ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin c → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin c)), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def HarrisInducedPairEveryRank : Prop := ∀ (l m u e' : ℕ) [Fact l.Prime] (uB : Bool → ℕ) (aB : Bool → ℤ) (Φ : Set (Ideal Zb)) (K : Fld) (ι : Ql l ≃+* ℂ)
  (rB : Bool → Rep m (Ol l)), 0 < m → 0 < u → IsPlaceCMType l K Φ → ¬ l ∣ m * u → Fd K → (∀ b, IsRep (Gal K) (rB b)) →
  (∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
    PadicHodge.D.dR m l K P (rB b) (htx l Φ m (uB b) (aB b))) → (∀ b, Big K (red (rB b))) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin (m * u) → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep (m * u) (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
    FieldTower₃ K L ∧ HarrisFieldsEveryRank _ L M M L σ ∧ (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    (∀ b, Fil L M M L σ ι e' Φ (stepProductWeight m u (uB b) (-aB (!b))) ∅ (θ b) (W b) (χ b) ∧ Irr (Gal M) (red (rB b)) ∧
      ∀ b', Big L (red (tn (rB b) (W b')))) ∧
    GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
    ∀ Q ∈ T₁, simB PadicHodge.D (m * (m * u)) l L Q (tn (rB false) (W true)) (tn (rB true) (W false))
def AbelianInductionEveryRank : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι Φ w θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  Fil L M M L σ ι e' Φ w ∅ θ W χ → 0 < n → IsUnitaryConjSelfDual A → IsAttachedHalfExponent A ι (hf n) ρ → n + 2 * e' = n * c →
  (∀ φ, multisetSumset (A.inf (rsC L φ)) (characterInfinityType ι Φ e' w φ) = apM (n * c) 1) →
  (∀ P : Ideal Zb, P.IsMaximal → Sph A P) → Irr (Gal M) (gen ρ) →
  ∃ B : Cusp L (Fin (n * c)), W0 B ∧ IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph B P
def UninducingAbelianExtension : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι Φ w θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  Fil L M M L σ ι e' Φ w ∅ θ W χ → 0 < n → n + 2 * e' = n * c → W0 B → IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) →
  IsRep (Gal L) ρ → UnrAe L ρ → Irr (Gal M) (gen ρ) →
  ∃ Ψ : Cusp M (Fin n), IsUnitaryConjSelfDual Ψ ∧ IsAttachedHalfExponent Ψ ι (hf n) ρ ∧ ∀ φ : Qb →+* ℂ,
    multisetSumset (Ψ.inf (rsC M φ)) (characterInfinityType ι Φ e' w φ) = apM (n * c) 1
def CrystallineExpectedWeightsEveryRank : Prop := ∀ (l n s : ℕ) (a : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] ι Φ (π : Cusp K (Fin n))
  (r : Rep n (Ol l)), l ≠ 2 → 1 < n → 0 < s → Even (n * (s + 1)) → ¬ l ∣ s → IsDefiniteUnitaryBaseField l (n * s) K → IsPlaceCMType l K Φ → IsUnitaryConjSelfDual π →
  InfinityTypeMatchesHodgeTate ι π (htx l Φ n s a) → (∀ P : Ideal Zb, P.IsMaximal → Sph π P) → IsAttachedHalfExponent π ι (hf n) r → Big K (red r) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (htx l Φ n s a)
def HsG : Prop := ∀ (l n u : ℕ) (a a' : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] ι Φ (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)), l ≠ 2 → 1 < n → Odd u → ¬ l ∣ n * u → IsDefiniteUnitaryBaseField l (n * (n * u)) K → IsPlaceCMType l K Φ → IsUnitaryConjSelfDual π →
  InfinityTypeMatchesHodgeTate ι π (htx l Φ n (n * u) a') → (∀ P : Ideal Zb, P.IsMaximal → Sph π P) → IsAttachedHalfExponent π ι (hf n) r → Tgt K R r ∅ →
  Big K (red R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R (htx l Φ n u a)) →
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ Irr (Gal M) (red R) ∧ IsUnitaryConjSelfDual A ∧
    InfinityTypeMatchesHodgeTate ι A (htx l Φ n u a) ∧ IsAttachedHalfExponent A ι (hf n) R
end T
end AutomorphyLifting.E
