import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Gln.Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.Curves.MoretBailly.SimpleRoots
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
abbrev FunctionFieldGaloisGroup (F : Fld) : Type := MoretBaillyTheory.ArithmeticGaloisGroup F Qb
abbrev Mat (n : ℕ) (K : Type) : Type := Matrix (Fin n) (Fin n) K
def MemPlaceDecompositionGroup {F : Fld} {a : Qb} (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (h : FunctionFieldGaloisGroup F) : Prop := ∀ z, h.1 z ∈ pl.O ↔ z ∈ pl.O
structure Sg (F : Fld) where
  σ : FunctionFieldGaloisGroup F →* G
  act : ∀ (h : FunctionFieldGaloisGroup F) x, h.1 (kc x) = kc (σ h x)
  mem : ∀ h, σ h ∈ Gal F
  geo : ∀ h : FunctionFieldGaloisGroup F, MoretBaillyTheory.Geo h.1 ↔ σ h = 1
  lift : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), ∀ τ ∈ Gal F, τ a = a → ∃ h, MemPlaceDecompositionGroup pl h ∧ σ h = τ
def ConstantActionExists : Prop := ∀ F : Fld, Nonempty (Sg F)
def PlaceImageStatement : Prop := ∀ (g : GK) (σ : Qb ≃+* Qb) (a a' : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a),
  (∀ q : Qb[X], ∃ q' : Qb[X], g (algebraMap Qb[X] Kb q') = algebraMap Qb[X] Kb q ∧ σ (q'.eval a) = q.eval a') →
  ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ a', ∀ z, g z ∈ p'.O ↔ z ∈ pl.O
structure ConjugationTransport (N n u : ℕ) (L : Fld) (c : Qb) (S : Sg (kp L)) where
  γ : Qb
  g : FunctionFieldGaloisGroup (kp L) →* GK
  hγ : γ ^ N = c
  ovr : ∀ h, Over (g h) (S.σ h)
  ht : ∀ h, g h tt = kc (γ / S.σ h γ) * tt
  in0 : ∀ h, S.σ h ∈ Gal L → ScalesParameterByRootOfUnity N n u (g h)
  geo : ∀ h, S.σ h = 1 → Geo (g h)
  geo' : ∀ k, Geo k → ∃ h, S.σ h = 1 ∧ g h = k
  opn : ∀ T : Finset Kb, ∃ T' : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T', h.1 z = z) → ∀ y ∈ T, g h y = y
  plc : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ (a / γ), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p' (g h) Set.univ (S.σ h)
def ConjugationTransportExists : Prop := PlaceImageStatement → ∀ (N n u : ℕ) (L : Fld) (c : Qb) (S : Sg (kp L)), Par N n u → K0 N n u ≤ L →
  c ∈ kp L → c ≠ 0 → Nonempty (ConjugationTransport N n u L c S)
def IsCyclotomicCharacterPower (q N : ℕ) [Fact q.Prime] (om : G →* (kl q)ˣ) : Prop := (∀ σ, ∃ b : ZMod q, ActsOnRootsOfUnityByPow q σ b) ∧
  ∀ σ (b : ZMod q), ActsOnRootsOfUnityByPow q σ b → (om σ : kl q) * ((b.val : ℕ) : kl q) ^ (N - 2) = 1
def CyclotomicCharacterPowerExists : Prop := ∀ (q N : ℕ) [Fact q.Prime], ∃ om, IsCyclotomicCharacterPower q N om
structure PolarisedRepWithAdjoint {F : Fld} (S : Sg F) (L : Fld) (n : ℕ) (K : Type) [Field K] where
  ρ : FunctionFieldGaloisGroup F → GL (Fin n) K
  lam : FunctionFieldGaloisGroup F → Kˣ
  J : FunctionFieldGaloisGroup F → GL (Fin n) K
  Ad : FunctionFieldGaloisGroup F →* Equiv.Perm (Mat n K)
  mul : ∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → ρ (a * b) = ρ a * ρ b
  lmul : ∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → lam (a * b) = lam a * lam b
  lcj : ∀ s g, S.σ g ∈ Gal L → lam (s * g * s⁻¹) = lam g
  pol : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L →
    (ρ (s * g * s⁻¹)).val = (lam g : K) • ((J s).val * (ρ g)⁻¹.valᵀ * (J s)⁻¹.val)
  adi : ∀ h, S.σ h ∈ Gal L → ⇑(Ad h) = C.inn (ρ h).val
  adjoint_eq_outer : ∀ h, S.σ h ∉ Gal L → ⇑(Ad h) = C.out (J h).val
def PolarisedRepConstruction : Prop := ∀ (L : Fld) (S : Sg (kp L)) (n : ℕ) (K : Type) [Field K] (ρ : FunctionFieldGaloisGroup (kp L) → GL (Fin n) K)
  (lam : FunctionFieldGaloisGroup (kp L) → Kˣ) (J : FunctionFieldGaloisGroup (kp L) → GL (Fin n) K), CM (kp L) L →
  (∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → ρ (a * b) = ρ a * ρ b) →
  (∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → lam (a * b) = lam a * lam b) →
  (∀ s g, S.σ g ∈ Gal L → lam (s * g * s⁻¹) = lam g) →
  (∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L →
    (ρ (s * g * s⁻¹)).val = (lam g : K) • ((J s).val * (ρ g)⁻¹.valᵀ * (J s)⁻¹.val)) →
  (∀ M : Mat n K, (∀ g, S.σ g ∈ Gal L → M * (ρ g).val = (ρ g).val * M) → ∃ a : K, M = a • 1) →
  ∃ A : PolarisedRepWithAdjoint S L n K, A.ρ = ρ ∧ A.lam = lam ∧ A.J = J
section
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}
def Spc {q : ℕ} [Fact q.Prime] (S : Sg (kp L)) (ρ : FunctionFieldGaloisGroup (kp L) → GL (Fin n) (kl q)) (N : ℕ) (c : Qb)
    (R : Qb → Qb → Rep n (Ol q)) : Prop :=
  ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (k : Fld), a ^ N ≠ c → FiniteDimensional ℚ k → L ≤ k → a ∈ k →
    IsHom (Gal k) (red (R c a)) ∧ Sm (Gal k) (red (R c a)) ∧ ∃ X : GL (Fin n) (kl q),
      ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal k → ρ g = X * red (R c a) (S.σ g) * X⁻¹
structure IsTransportedFamily {q : ℕ} [Fact q.Prime] (A : PolarisedRepWithAdjoint S L n (kl q)) (N : ℕ) (c : Qb) (R : Qb → Qb → Rep n (Ol q))
    (om : G →* (kl q)ˣ) : Prop where
  opn : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T, h.1 z = z) → S.σ h ∈ Gal L ∧ A.ρ h = 1 ∧ A.lam h = 1
  spc : Spc S A.ρ N c R
  lamD : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ c → ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal L → A.lam g = om (S.σ g)
structure IsTargetRep {q : ℕ} [Fact q.Prime] (B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q)) (om : G →* (kl q)ˣ) : Prop where
  hρ : ∀ h, S.σ h ∈ Gal L → B.ρ h = T (S.σ h)
  hl : ∀ h, S.σ h ∈ Gal L → B.lam h = om (S.σ h)
  hom : IsHom (Gal L) T
  sm : Sm (Gal L) T
def IsProjRational {K : Type} [Field K] (p : ℕ) (M : GL (Fin n) K) : Prop := ∃ μ : Kˣ, C.Fix p ((μ : K) • M.val)
structure TransportedGoursatData {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational p (Ap.ρ h)
  isProjRationalOutside : ∀ h, S.σ h ∉ Gal L → IsProjRational p (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), IsProjRational p M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂
def HasReferencePoint {p : ℕ} [Fact p.Prime] (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix p Z.val ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end
def IrG {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) : Prop :=
  ∀ V : Submodule (kl q) (Fin n → kl q), (∀ g, Geo g → ∀ v ∈ V, (F.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def SpecialisationStatement : Prop := ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J) (L : Fld)
  (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q)), Par N n u → K0 N n u ≤ L → c ∈ kp L →
  c ≠ 0 → Spc S (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) N c F.R
def MatrixPolarisation {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) : Prop :=
  ∀ (h : GK) (σ : G) (a : ZMod N), Over h σ → MemPowersMod N n u a → ActsOnRootsOfUnityByPow N σ (-a) → h tt ^ N = tt ^ N →
    ∃ (lam : GK → (kl q)ˣ) (Jm : GL (Fin n) (kl q)),
      (∀ g g', ScalesParameterByRootOfUnity N n u g → ScalesParameterByRootOfUnity N n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod q), (t0 = 0 ∨ t0 ^ N ≠ 1) → ScalesParameterByRootOfUnity N n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → ActsOnRootsOfUnityByPow q σ' b → (lam g : kl q) * ((b.val : ℕ) : kl q) ^ (N - 2) = 1) ∧
      ∀ g, ScalesParameterByRootOfUnity N n u g → (F.rhob (h * g * h⁻¹)).val = (lam g : kl q) • (Jm.val * ((F.rhob g)⁻¹.val)ᵀ * Jm⁻¹.val)
def PolarisationMatrixForm : Prop := C.BrauerNesbittIrreducibleCase → ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J),
  Par N n u → q ≡ 1 [MOD N] → IrG F → MatrixPolarisation F
def FamilyPolarisedRepresentation : Prop := PolarisedRepConstruction → SpecialisationStatement → ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J)
  (L : Fld) (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q)) (om : G →* (kl q)ˣ),
  Par N n u → CM (kp L) L → K0 N n u ≤ L → (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → IsCyclotomicCharacterPower q N om → MatrixPolarisation F →
  (∀ M : Mat n (kl q), (∀ g, Geo g → M * (F.rhob g).val = (F.rhob g).val * M) → ∃ a : kl q, M = a • 1) →
  ∃ A : PolarisedRepWithAdjoint S L n (kl q), IsTransportedFamily A N c F.R om ∧ ∀ h, A.ρ h = Y⁻¹ * F.rhob (Θ.g h) * Y
def GoursatTransport : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S), Par N n u → p ≡ 1 [MOD N] → ¬ p ≡ 1 [MOD n] → CM (kp L) L → BigMonodromyGoursat Fp Fl →
  ∃ Y : GL (Fin n) (kl p), ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
    (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → TransportedGoursatData Ap Al
def HasRationalPolarisation (N n p : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop :=
  ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), IsProjRational p Jm ∧ ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val
def ResidualRepRationality : Prop := CyclotomicCharacterPowerExists → ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)), n.Prime → n ≠ 2 →
  ¬ p ≡ 1 [MOD n] → CM (kp L) L → ResidualRepHypotheses N n p L ρb → ∃ Z : GL (Fin n) (kl p),
    ResidualRepHypotheses N n p L (fun g => Z * ρb g * Z⁻¹) ∧ HasRationalPolarisation N n p L (fun g => Z * ρb g * Z⁻¹)
def TargetRepModP : Prop := PolarisedRepConstruction → ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (ρb : Rep n (kl p))
  (om : G →* (kl p)ˣ), CM (kp L) L → IsCyclotomicCharacterPower p N om → ResidualRepHypotheses N n p L ρb → HasRationalPolarisation N n p L ρb →
  ∃ B : PolarisedRepWithAdjoint S L n (kl p), IsTargetRep B ρb om ∧ (∀ h, S.σ h ∈ Gal L → IsProjRational p (B.ρ h)) ∧ ∀ h, S.σ h ∉ Gal L → IsProjRational p (B.J h)
def TargetRepModL : Prop := ∀ (N n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol q))
  (om : G →* (kl q)ˣ) (A : PolarisedRepWithAdjoint S L n (kl q)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)), 0 < N → c ≠ 0 → CM (kp L) L → IsTransportedFamily A N c R om →
  ∃ (B : PolarisedRepWithAdjoint S L n (kl q)) (X : GL (Fin n) (kl q)), IsTargetRep B (fun τ => X * red (R c 0) τ * X⁻¹) om ∧
    (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h ∈ Gal L → A.ρ h = X * red (R c 0) (S.σ h) * X⁻¹) ∧
    ∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → B.Ad h = A.Ad h'
def KeyPolarisedMatching : Prop := ∀ (n p l : ℕ) [Fact p.Prime] [Fact l.Prime] (L : Fld) (S : Sg (kp L)) (Ap Bp : PolarisedRepWithAdjoint S L n (kl p))
  (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)), TransportedGoursatData Ap Al → (∀ h, S.σ h ∈ Gal L → IsProjRational p (Bp.ρ h)) →
  (∀ h, S.σ h ∉ Gal L → IsProjRational p (Bp.J h)) → (∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → Bl.Ad h = Al.Ad h') →
  (∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h ∧ Al.Ad h = Al.Ad k * Bl.Ad h) ∧
  ∀ Hs, HasReferencePoint Ap Bp p0 Hs → ∃ k, S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs →
    Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g
def ReferencePointDivisionPlace : Prop := ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol p))
  (om : G →* (kl p)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (ρb : Rep n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (P : Ideal Zb),
  0 < N → c ≠ 0 → n.Prime → ¬ p ≡ 1 [MOD n] → CM (kp L) L → IsTransportedFamily A N c R om → IsTargetRep B ρb om →
  (∀ h, S.σ h ∈ Gal L → IsProjRational p (A.ρ h)) → ResidualRepHypotheses N n p L ρb → loc (kp L) P ≤ Gal L → Irr (loc L P) ρb →
  (∃ (Y : GL (Fin n) (kl p)) (μ : G → (kl p)ˣ),
    ∀ g ∈ loc L P, (red (R c 0) g).val = Y.val * ((μ g : kl p) • (ρb g).val) * Y⁻¹.val) →
  HasReferencePoint A B p0 (loc (kp L) P)
def ReferencePointLocal : Prop := ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol p))
  (om : G →* (kl p)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (ρb : Rep n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (P : Ideal Zb),
  0 < N → c ≠ 0 → CM (kp L) L → IsTransportedFamily A N c R om → IsTargetRep B ρb om → loc (kp L) P ≤ Gal L →
  (∀ g ∈ Dec P ⊓ Gal L, (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (R c 0) g).val = a • 1) →
  HasReferencePoint A B p0 (loc (kp L) P)
def ReferencePointComplexConj : Prop := ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol p))
  (om : G →* (kl p)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (ρb : Rep n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G),
  0 < N → c ≠ 0 → Odd n → p ≠ 2 → CM (kp L) L → IsTransportedFamily A N c R om → IsTargetRep B ρb om →
  (∀ h, S.σ h ∉ Gal L → IsProjRational p (A.J h)) → (∀ h, S.σ h ∉ Gal L → IsProjRational p (B.J h)) → EllipticTateModule.IsComplexConjugation₄ s → HasReferencePoint A B p0 {s}
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
def IsOpenGaloisSubgroup {F : Fld} (K : Subgroup (FunctionFieldGaloisGroup F)) : Prop := ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup F, (∀ z ∈ T, h.1 z = z) → h ∈ K
def OpenSubgroupFiniteIndex₂ : Prop := ∀ (F : Fld) (K : Subgroup (FunctionFieldGaloisGroup F)), IsOpenGaloisSubgroup K → K.FiniteIndex
def KX : Prop := ∀ (N n p l : ℕ) [Fact p.Prime] [Fact l.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb)
  (Rp : Qb → Qb → Rep n (Ol p)) (Rl : Qb → Qb → Rep n (Ol l)) (op : G →* (kl p)ˣ) (ol : G →* (kl l)ˣ)
  (Ap Bp : PolarisedRepWithAdjoint S L n (kl p)) (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (Tp : Rep n (kl p)) (Tl : Rep n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)),
  0 < N → c ≠ 0 → CM (kp L) L → IsTransportedFamily Ap N c Rp op → IsTransportedFamily Al N c Rl ol → IsTargetRep Bp Tp op → IsTargetRep Bl Tl ol →
  ∃ K : Subgroup (FunctionFieldGaloisGroup (kp L)), K.Normal ∧ IsOpenGaloisSubgroup K ∧ (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h = 1 → h ∈ K) ∧
    ∀ h ∈ K, S.σ h ∈ Gal L ∧ Ap.ρ h = 1 ∧ Al.ρ h = 1 ∧ Ap.Ad h = 1 ∧ Al.Ad h = 1 ∧ Bp.Ad h = 1 ∧ Bl.Ad h = 1
def MoretBaillyAdjointAction : Prop := PlaceImageStatement → OpenSubgroupFiniteIndex₂ → ∀ (F : Fld) (S : Sg F) (Q : Type) [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q) (K : Subgroup (FunctionFieldGaloisGroup F))
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Ss : Finset (Ideal Zb)) (d : F[X]) (k₀ : Ideal Zb → FunctionFieldGaloisGroup F), TR F →
  (∀ P ∈ Ss, P.IsMaximal) → (∀ P ∈ Ss, ∀ P' ∈ Ss, Same F P P' → P = P') → d.eval 0 ≠ 0 →
  K.Normal → IsOpenGaloisSubgroup K → (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h = 1 → h ∈ K) → (∀ h ∈ K, Ad h = 1 ∧ B h = 1) →
  (∀ k, S.σ k = 1 → B k = 1) → (∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h) →
  (∀ P ∈ Ss, S.σ (k₀ P) = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc F P → Ad g * Ad (k₀ P) = Ad (k₀ P) * B g) →
  (∀ s, EllipticTateModule.IsComplexConjugation₄ s → ∃ k, S.σ k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g = s → Ad g * Ad k = Ad k * B g) →
  ∃ (M : Fld) (a : Qb) (pb : MoretBaillyTheory.PlaceOverPoint₂ a), GalOver F M ∧ TR M ∧ a ∈ M ∧ aeval a d ≠ 0 ∧
    (∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal M → Ad g = B g) ∧
    ∀ P ∈ Ss, ∀ s ∈ Gal F, loc F (s • P) ≤ Gal M ∧ (∀ O, EllipticTateModule.IsValuationRingOf O P → O.valuation (s a) < 1) ∧
      ∃ w, S.σ w = s ∧ Ad w * Ad (k₀ P) = B w ∧ ∀ g g₂, MemPlaceDecompositionGroup pb g → MemPlaceDecompositionGroup p0 g₂ → S.σ g₂ ∈ loc F P →
        S.σ g = s * S.σ g₂ * s⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K
def PlaceRepresentativesExist : Prop := ∀ (p l : ℕ) (L : Fld) (D : Set (Ideal Zb)), l.Prime → FiniteDimensional ℚ (kp L) → IsSplitPlaceSetAwayFromEll p L D →
  ∃ Ss : Finset (Ideal Zb), (∀ P ∈ Ss, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) ∧
    (∀ P ∈ Ss, ∀ P' ∈ Ss, Same (kp L) P P' → P = P') ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → (P' ∈ D ∨ (l : Zb) ∈ P') → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P
def GoodParameterAtPrime : Prop := ∀ (N : ℕ) (P : Ideal Zb) (s : G) (a c : Qb), 0 < N → P.IsMaximal →
  (∀ O, EllipticTateModule.IsValuationRingOf O P → O.valuation (s⁻¹ a) < 1) → UnitAt (s • P) c → IntAt (s • P) a ∧ UnitAt (s • P) (a ^ N - c)
def ResidualMatchingConclusion : Prop := ∀ (N n q : ℕ) [Fact q.Prime] (L M : Fld) (S : Sg (kp L)) (c a : Qb) (R : Qb → Qb → Rep n (Ol q))
  (om : G →* (kl q)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q)) (pb : MoretBaillyTheory.PlaceOverPoint₂ a), 0 < n → CM (kp L) L →
  kp L ≤ M → TR M → a ∈ M → a ^ N ≠ c → IsTransportedFamily A N c R om → IsTargetRep B T om →
  (∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal M → A.Ad g = B.Ad g) →
  ∃ η : G → (kl q)ˣ, IsConjDualFiniteOrderChar (M ⊔ L) η ∧ Iso (Gal (M ⊔ L)) (TensorProductLifting.tw T η) (red (R c a)) ∧
    ∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal (M ⊔ L) → (A.ρ g).val = (η (S.σ g) : kl q) • (T (S.σ g)).val
def TwistingCharacterTrivial : Prop := ∀ (n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (A : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q))
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (K : Subgroup (FunctionFieldGaloisGroup (kp L))) (w w0 g g₂ : FunctionFieldGaloisGroup (kp L)) (e : (kl q)ˣ), 0 < n → CM (kp L) L →
  (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h ∈ Gal L → A.ρ h = T (S.σ h)) → (∀ h ∈ K, S.σ h ∈ Gal L ∧ A.ρ h = 1) →
  MemPlaceDecompositionGroup p0 w0 → S.σ w0 = S.σ w → A.Ad w = A.Ad w0 → MemPlaceDecompositionGroup p0 g₂ → S.σ g₂ ∈ Gal L →
  S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K →
  (A.ρ g).val = (e : kl q) • (T (S.σ g)).val → e = 1
def TwistCharacterUnramified : Prop := ∀ (n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (A B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q))
  (om : G →* (kl q)ˣ) (K : Subgroup (FunctionFieldGaloisGroup (kp L))) (w g g₂ : FunctionFieldGaloisGroup (kp L)) (e : (kl q)ˣ) (W : GL (Fin n) (kl q)) (m : ℕ),
  0 < n → CM (kp L) L → IsTargetRep B T om → (∀ h ∈ K, S.σ h ∈ Gal L ∧ A.ρ h = 1) → S.σ g₂ ∈ Gal L →
  A.ρ g₂ = W * T (S.σ g₂) * W⁻¹ → A.lam g₂ = om (S.σ g₂) →
  S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K →
  (A.ρ g).val = (e : kl q) • (T (S.σ g)).val → Nat.Coprime m n → T (S.σ g) ^ m = 1 → e = 1
def ResidualMatchRationalPolarisation : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
  (D : Set (Ideal Zb)) (c : Qb) (ρb : Rep n (kl p)), HasRationalPolarisation N n p L ρb →
  Par N n u → p ≠ l → ¬ p ∣ N → ¬ l ∣ N → p ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ≡ 1 [MOD n] → p ≠ 2 →
  BigMonodromyGoursat Fp Fl → Fd L → K0 N n u ≤ L → (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → IsSplitPlaceSetAwayFromEll p L D → (∀ P ∈ D, (l : Zb) ∉ P) → ResidualRepHypotheses N n p L ρb → (∀ P ∈ D, Irr (loc L P) ρb) →
  (∀ P ∈ D, ∃ e : ℕ, Nat.Coprime e n ∧ ∀ g ∈ Ine P ⊓ Gal L, ρb g ^ e = 1) → FermatFibreLocalMatch Fp L D c ρb →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L D p l c Fp.R Fl.R ρb Lp τ η η'
def ReductionToRationalPolarisation : Prop := ResidualRepRationality → CyclotomicCharacterPowerExists → ResidualMatchRationalPolarisation → ResidualMatchingPoint
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace C

def tI {n : ℕ} {K : Type} [Field K] : GL (Fin n) K →* GL (Fin n) K where
  toFun A := ⟨A⁻¹.valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩
  map_one' := by
    apply Units.ext
    show ((1 : GL (Fin n) K)⁻¹.val)ᵀ = 1
    simp
  map_mul' A B := by
    apply Units.ext
    show (A * B)⁻¹.valᵀ = A⁻¹.valᵀ * B⁻¹.valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

lemma invTranspose_val₂ {n : ℕ} {K : Type} [Field K] (A : GL (Fin n) K) : (tI A).val = A⁻¹.valᵀ := rfl

lemma pm_one {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) : f 1 = 1 := by
  have := hm 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.mp this

lemma map_inv_of_map_mul_on_subgroup₂ {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {t : Γ} (ht : t ∈ H) : f t⁻¹ = (f t)⁻¹ := by
  have := hm t ht t⁻¹ (H.inv_mem ht)
  rw [mul_inv_cancel, pm_one H f hm] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma map_conj_of_map_mul_on_subgroup {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {t g : Γ} (ht : t ∈ H) (hg : g ∈ H) :
    f (t * g * t⁻¹) = f t * f g * (f t)⁻¹ := by
  rw [hm _ (H.mul_mem ht hg) _ (H.inv_mem ht), hm _ ht _ hg, map_inv_of_map_mul_on_subgroup₂ H f hm ht]

lemma comm_conj {n : ℕ} {K : Type} [Field K] (Y R : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (h : M * (Y⁻¹ * R * Y).val = (Y⁻¹ * R * Y).val * M) :
    (Y.val * M * Y⁻¹.val) * R.val = R.val * (Y.val * M * Y⁻¹.val) := by
  have h1 : Y.val * Y⁻¹.val = 1 := by rw [← Units.val_mul]; simp
  have h2 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
  simp only [Units.val_mul] at h
  calc (Y.val * M * Y⁻¹.val) * R.val = Y.val * (M * (Y⁻¹.val * R.val * Y.val)) * Y⁻¹.val := by
        simp only [mul_assoc, h1, mul_one]
    _ = Y.val * ((Y⁻¹.val * R.val * Y.val) * M) * Y⁻¹.val := by rw [h]
    _ = R.val * (Y.val * M * Y⁻¹.val) := by
        simp only [← mul_assoc, h1, one_mul]

lemma one_smul_eq {n : ℕ} {K : Type} [Field K] (hn : 0 < n) (a : K)
    (h : (1 : Matrix (Fin n) (Fin n) K) = a • 1) : a = 1 := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this.symm

lemma pol_core {n : ℕ} {K : Type} [Field K] (Y Jm Rt Rg X : GL (Fin n) K) (l : K)
    (hX : X.val = l • (Jm.val * ((Rt * Rg * Rt⁻¹)⁻¹.val)ᵀ * Jm⁻¹.val)) :
    (Y⁻¹ * X * Y).val = l • ((Y⁻¹ * Jm * tI Rt * tI Y).val * (Y⁻¹ * Rg * Y)⁻¹.valᵀ *
      (Y⁻¹ * Jm * tI Rt * tI Y)⁻¹.val) := by
  have e : Y⁻¹ * (Jm * tI (Rt * Rg * Rt⁻¹) * Jm⁻¹) * Y =
      (Y⁻¹ * Jm * tI Rt * tI Y) * tI (Y⁻¹ * Rg * Y) * (Y⁻¹ * Jm * tI Rt * tI Y)⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [Units.val_mul, Units.val_mul, hX, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact congrArg Units.val e

lemma fix_gens {L : Fld} (hL : FiniteDimensional ℚ L) : ∃ T : Finset Qb, ∀ τ : G, (∀ x ∈ T, τ x = x) → τ ∈ Gal L := by
  have fg : L.FG := L.fg_of_fg_toSubalgebra ((Subalgebra.fg_iff_finiteType _).2 inferInstance)
  obtain ⟨T, hT⟩ := fg
  refine ⟨T, fun τ hτ => ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  rw [← hT] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hτ x hx
  | algebraMap x => exact τ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

def kcH : Qb →+* Kb := (algebraMap Qb[X] Kb).comp Polynomial.C

lemma constEmbedding_eq_hom (x : Qb) : kc x = kcH x := rfl
lemma eq_of_constEmbedding_eq {x y : Qb} (h : kc x = kc y) : x = y := kcH.injective h

lemma conj_in {L : Fld} {S : Sg (kp L)} (cm : CM (kp L) L) (s g : FunctionFieldGaloisGroup (kp L)) (hg : S.σ g ∈ Gal L) :
    S.σ (s * g * s⁻¹) ∈ Gal L := by
  by_cases hs : S.σ s ∈ Gal L
  · rw [map_mul, map_mul, map_inv]
    exact (Gal L).mul_mem ((Gal L).mul_mem hs hg) ((Gal L).inv_mem hs)
  · have h1 : S.σ (s * g) ∉ Gal L := fun h => hs (by
      have := (Gal L).mul_mem h ((Gal L).inv_mem hg)
      simpa using this)
    have h2 : S.σ s⁻¹ ∉ Gal L := fun h => hs (by
      have := (Gal L).inv_mem h
      simpa using this)
    have := cm.two _ (S.mem (s * g)) _ (S.mem s⁻¹) h1 h2
    rwa [← map_mul] at this

lemma cross {L : Fld} {S : Sg (kp L)} (cm : CM (kp L) L) {h₀ s : FunctionFieldGaloisGroup (kp L)} (h0 : S.σ h₀ ∉ Gal L)
    (hs : S.σ s ∉ Gal L) : S.σ (h₀⁻¹ * s) ∈ Gal L := by
  have h2 : S.σ h₀⁻¹ ∉ Gal L := fun h => h0 (by
    have := (Gal L).inv_mem h
    simpa using this)
  have := cm.two _ (S.mem h₀⁻¹) _ (S.mem s) h2 hs
  rwa [← map_mul] at this

end C
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
open _root_.DworkFamily.R.C in
theorem tf0 : FamilyPolarisedRepresentation := by
  intro prx spc N n u q _ j J F L c S Θ Y om par cm k0 out hc c0 iom pm com
  have hn : 0 < n := par.np.pos
  obtain ⟨cc, hcc⟩ : ∃ c : G, GreenbergWilesCohomology.Conj c := by
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
    exact ⟨c, _, hc⟩
  have ccF : cc ∈ Gal (kp L) := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 cc (Subgroup.subset_closure hcc)
  obtain ⟨pl⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨h₀, -, hh₀⟩ := S.lift 0 pl cc ccF (map_zero cc)
  have o₀ : S.σ h₀ ∉ Gal L := hh₀ ▸ cm.cx cc hcc
  obtain ⟨a, ha, hOm⟩ := out _ (S.mem h₀) o₀
  have hNt : Θ.g h₀ tt ^ N = tt ^ N := by
    have e1 : (Θ.γ / S.σ h₀ Θ.γ) ^ N = 1 := by
      have hfix : S.σ h₀ c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (S.mem h₀) c hc
      rw [div_pow, ← map_pow, Θ.hγ, hfix, div_self c0]
    rw [Θ.ht, mul_pow, constEmbedding_eq_hom, ← map_pow, e1, map_one, one_mul]
  obtain ⟨lam, Jm, lmul, lconj, lloc, lpol⟩ := pm (Θ.g h₀) (S.σ h₀) a (Θ.ovr h₀) ha hOm hNt
  set H : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ with hH
  have inH : ∀ {h}, h ∈ H ↔ S.σ h ∈ Gal L := Iff.rfl
  have hR : ∀ a ∈ H, ∀ b ∈ H, F.rhob (Θ.g (a * b)) = F.rhob (Θ.g a) * F.rhob (Θ.g b) := fun a ha b hb => by
    rw [map_mul, F.mul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hl : ∀ a ∈ H, ∀ b ∈ H, lam (Θ.g (a * b)) = lam (Θ.g a) * lam (Θ.g b) := fun a ha b hb => by
    rw [map_mul, lmul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hlc : ∀ t ∈ H, ∀ g ∈ H, lam (Θ.g (t * g * t⁻¹)) = lam (Θ.g g) := fun t ht g hg => by
    rw [map_conj_of_map_mul_on_subgroup H (fun h => lam (Θ.g h)) hl ht hg, mul_comm (lam (Θ.g t)), mul_inv_cancel_right]
  have hout : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → s * g * s⁻¹ = h₀ * ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) * h₀⁻¹ := by
    intro s g _ _
    group
  have hx : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → S.σ ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) ∈ Gal L :=
    fun s g _ hg => conj_in cm _ _ hg
  obtain ⟨A, hρ, hlam, -⟩ := prx L S n (kl q) (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) (fun h => lam (Θ.g h))
    (fun s => Y⁻¹ * Jm * tI (F.rhob (Θ.g (h₀⁻¹ * s))) * tI Y) cm
    (fun a b ha hb => by
      show Y⁻¹ * F.rhob (Θ.g (a * b)) * Y = _
      rw [hR a ha b hb]; group)
    (fun a b ha hb => by
      show lam (Θ.g (a * b)) = _
      rw [hl a ha b hb])
    (fun s g hg => by
      show lam (Θ.g (s * g * s⁻¹)) = lam (Θ.g g)
      by_cases hs : S.σ s ∈ Gal L
      · exact hlc s hs g hg
      · rw [hout s g hs hg, map_mul, map_mul, map_inv, lconj _ (Θ.in0 _ (hx s g hs hg))]
        exact hlc _ (cross cm o₀ hs) g hg)
    (fun s g hs hg => by
      have ht : h₀⁻¹ * s ∈ H := cross cm o₀ hs
      have e1 := lpol _ (Θ.in0 _ (hx s g hs hg))
      rw [← map_inv, ← map_mul, ← map_mul, ← hout s g hs hg, map_conj_of_map_mul_on_subgroup H (fun h => F.rhob (Θ.g h)) hR ht hg,
        hlc _ ht g hg] at e1
      exact pol_core Y Jm _ _ _ _ e1)
    (fun M hM => by
      obtain ⟨b, hb⟩ := com (Y.val * M * Y⁻¹.val) fun g hg => by
        obtain ⟨h, h1, rfl⟩ := Θ.geo' g hg
        exact comm_conj Y _ M (hM h (by rw [h1]; exact (Gal L).one_mem))
      refine ⟨b, ?_⟩
      have h1 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
      calc M = Y⁻¹.val * (Y.val * M * Y⁻¹.val) * Y.val := by
            simp only [mul_assoc, h1, mul_one]
            simp only [← mul_assoc, h1, one_mul]
        _ = b • 1 := by rw [hb]; simp)
  have hone : F.rhob (Θ.g 1) = 1 := pm_one H (fun h => F.rhob (Θ.g h)) hR
  refine ⟨A, ⟨?_, ?_, ?_⟩, fun h => by rw [hρ]⟩
  ·
    obtain ⟨S0, hS0⟩ := F.cont
    obtain ⟨T0, hT0⟩ := fix_gens cm.fd
    obtain ⟨T', hT'⟩ := Θ.opn (S0 ∪ S0.image (Θ.g h₀).symm)
    refine ⟨T' ∪ T0.image kc, fun h hf => ?_⟩
    have hL : S.σ h ∈ Gal L := hT0 _ fun x hx => by
      have e := hf (kc x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      rw [S.act] at e
      exact eq_of_constEmbedding_eq e
    have hfix := hT' h fun z hz => hf z (Finset.mem_union_left _ hz)
    have r1 : F.rhob (Θ.g h) = 1 := by
      rw [← hone]
      exact hS0 _ _ (Θ.in0 h hL) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => by
        rw [hfix y (Finset.mem_union_left _ hy), map_one]; rfl
    have hL2 := conj_in cm h₀ h hL
    have r2 : F.rhob (Θ.g (h₀ * h * h₀⁻¹)) = 1 := by
      rw [← hone]
      refine hS0 _ _ (Θ.in0 _ hL2) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => ?_
      have e := hfix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      rw [map_mul, map_mul, map_inv, map_one]
      show Θ.g h₀ (Θ.g h ((Θ.g h₀).symm y)) = y
      rw [e]
      exact (Θ.g h₀).apply_symm_apply y
    refine ⟨hL, by rw [hρ]; show Y⁻¹ * F.rhob (Θ.g h) * Y = 1; rw [r1]; simp, ?_⟩
    rw [hlam]
    have e := lpol _ (Θ.in0 h hL)
    rw [← map_inv, ← map_mul, ← map_mul, r2, r1] at e
    apply Units.ext
    refine one_smul_eq hn _ ?_
    have h2 : Jm.val * Jm⁻¹.val = 1 := by rw [← Units.val_mul]; simp
    simpa [h2] using e
  · rw [hρ]
    exact spc N n u q j J F L c S Θ Y par k0 hc c0
  · intro x pl' hx g hg hgL
    rw [hlam]
    obtain ⟨p', hp'⟩ := Θ.plc x pl'
    obtain ⟨b, hb⟩ := iom.1 (S.σ g)
    have ne : (x / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro e
      exact hx ((div_eq_one_iff_eq c0).1 e)
    have l1 := lloc _ p' (Θ.g g) (S.σ g) b (Or.inr ne) (Θ.in0 g hgL) (hp' g hg) hb
    have o1 := iom.2 (S.σ g) b hb
    apply Units.ext
    show (lam (Θ.g g) : kl q) = om (S.σ g)
    linear_combination (om (S.σ g) : kl q) * l1 - (lam (Θ.g g) : kl q) * o1
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace F

lemma constEmbedding_mul (a b : Qb) : kc (a * b) = kc a * kc b := by simp [kc]
lemma constEmbedding_one : kc 1 = 1 := by simp [kc]

lemma ex_Θ {γ : Qb} (h0 : γ ≠ 0) : ∃ Θ : GK, ∀ q : Qb[X],
    Θ (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb (q.comp (C γ * X)) := by
  have comp2 : ∀ (q : Qb[X]) (a b : Qb), a * b = 1 → (q.comp (C a * X)).comp (C b * X) = q := by
    intro q a b hab
    rw [comp_assoc]
    have : (C a * X : Qb[X]).comp (C b * X) = X := by
      simp only [mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, hab, C_1, one_mul]
    rw [this, comp_X]
  let θ : Qb[X] ≃+* Qb[X] :=
    { toFun := fun q => q.comp (C γ * X)
      invFun := fun q => q.comp (C γ⁻¹ * X)
      left_inv := fun q => comp2 q γ γ⁻¹ (mul_inv_cancel₀ h0)
      right_inv := fun q => comp2 q γ⁻¹ γ (inv_mul_cancel₀ h0)
      map_mul' := fun a b => mul_comp a b _
      map_add' := fun a b => add_comp }
  obtain ⟨g, hg⟩ := (MoretBaillyTheory.placeExtension_holds Qb).2.2.2 θ
  exact ⟨g, hg⟩

lemma geo_poly {k : GK} (hk : Geo k) (q : Qb[X]) : k (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb q := by
  have : ((k : Kb →+* Kb).comp (algebraMap Qb[X] Kb)) = algebraMap Qb[X] Kb := by
    apply Polynomial.ringHom_ext
    · intro x
      exact hk.1 x
    · exact hk.2
  exact congrArg (fun f : Qb[X] →+* Kb => f q) this

def gT (Θ : GK) (E : Fld) : FunctionFieldGaloisGroup E →* GK where
  toFun h := Θ * h.1 * Θ⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

lemma galoisConj_apply (Θ : GK) (E : Fld) (h : FunctionFieldGaloisGroup E) (y : Kb) : gT Θ E h y = Θ (h.1 (Θ.symm y)) := rfl

lemma galois_fixes_variable₂ {E : Fld} (h : FunctionFieldGaloisGroup E) : h.1 tt = tt := by
  have := h.2 (X : E[X])
  simpa [tt] using this

end F

open F in
theorem gm : ConjugationTransportExists := by
  intro img N n u L c S par hK hc hc0
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hγ, zero_pow hN.ne'])
  obtain ⟨Θ, hΘ⟩ := ex_Θ h0
  have hΘc : ∀ x, Θ (kc x) = kc x := fun x => by
    simp only [kc]
    rw [hΘ, C_comp]
  have hΘt : Θ tt = kc γ * tt := by
    simp only [tt, kc]
    rw [hΘ, X_comp, map_mul]
  have hΘc' : ∀ x, Θ.symm (kc x) = kc x := fun x => by
    rw [RingEquiv.symm_apply_eq, hΘc]
  have hΘt' : Θ.symm tt = kc γ⁻¹ * tt := by
    rw [RingEquiv.symm_apply_eq, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul,
      inv_mul_cancel₀ h0, constEmbedding_one, one_mul]
  have ovr : ∀ h : FunctionFieldGaloisGroup (kp L), Over (gT Θ (kp L) h) (S.σ h) := fun h x => by
    rw [galoisConj_apply, hΘc', S.act, hΘc]
  have ht : ∀ h : FunctionFieldGaloisGroup (kp L), gT Θ (kp L) h tt = kc (γ / S.σ h γ) * tt := fun h => by
    rw [galoisConj_apply, hΘt', map_mul, S.act, galois_fixes_variable₂, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul, map_inv₀,
      div_eq_mul_inv, mul_comm γ]
  have hfix : ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h c = c := fun h => (S.mem h) ⟨c, hc⟩
  have hz : ∀ h : FunctionFieldGaloisGroup (kp L), (γ / S.σ h γ) ^ N = 1 := fun h => by
    rw [div_pow, ← map_pow, hγ, hfix, div_self hc0]
  refine ⟨⟨γ, gT Θ (kp L), hγ, ovr, ht, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h hσ
    obtain ⟨a, ha, hO⟩ := G.k0a N n u par (S.σ h) (Gal_anti hK hσ)
    exact ⟨S.σ h, a, γ / S.σ h γ, ovr h, ha, hO, hz h, ht h⟩
  · intro h hσ
    refine ⟨?_, ?_⟩
    · have := ovr h
      rwa [hσ] at this
    · rw [ht, hσ]
      simp [div_self h0, constEmbedding_one]
  · intro k hk
    have hg : MoretBaillyTheory.Geo (Θ⁻¹ * k * Θ : GK) := fun q => by
      show Θ.symm (k (Θ (algebraMap Qb[X] Kb q))) = _
      rw [hΘ, geo_poly hk, ← hΘ, RingEquiv.symm_apply_apply]
    refine ⟨⟨Θ⁻¹ * k * Θ, fun q => hg _⟩, (S.geo _).1 hg, ?_⟩
    show Θ * (Θ⁻¹ * k * Θ) * Θ⁻¹ = k
    group
  · intro T
    refine ⟨T.image Θ.symm, fun h hT y hy => ?_⟩
    rw [galoisConj_apply, hT _ (Finset.mem_image_of_mem _ hy), RingEquiv.apply_symm_apply]
  · intro a pl
    obtain ⟨p', hp'⟩ := img Θ (RingEquiv.refl _) a (a / γ) pl (fun q => by
      refine ⟨q.comp (C γ⁻¹ * X), ?_, ?_⟩
      · rw [hΘ, comp_assoc]
        have : (C γ⁻¹ * X : Qb[X]).comp (C γ * X) = X := by
          simp only [mul_comp, C_comp, X_comp]
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
        rw [this, comp_X]
      · show eval a (q.comp (C γ⁻¹ * X)) = _
        rw [eval_comp, eval_mul, eval_C, eval_X, div_eq_mul_inv, mul_comm])
    refine ⟨p', fun h hs => ⟨fun z => ?_, fun x _ => ovr h x⟩⟩
    rw [galoisConj_apply, hp', hs]
    have := hp' (Θ.symm z)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace G
variable {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}

lemma red_conj {R R' : Rep n (Ol q)} {W : GL (Fin n) (Ol q)} {s : G} (h : R' s = W * R s * W⁻¹) :
    red R' s = rd W * red R s * (rd W)⁻¹ := by
  show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (R' s) = _
  rw [h, map_mul, map_mul, map_inv]
  rfl

end G

theorem spc : SpecialisationStatement := by
  intro N n u q _ j J F L c S Θ Y hP hK hc hc0 a pl k ha hfd hLk hak
  have hck : c ∈ k := hLk ((inf_le_left : kp L ≤ L) hc)
  have hKk : K0 N n u ≤ k := hK.trans hLk
  have hrep := F.rep k c a hfd hKk hck hak hc0 ha
  have hGal : ∀ s, s ∈ Gal k → s ∈ Gal L := fun s hs =>
    IntermediateField.fixingSubgroup_antitone hLk hs
  refine ⟨fun x hx y hy => ?_, PolarisedDeformation.th2.sm_red_of_isRep hrep, ?_⟩
  · show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (F.R c a (x * y)) = _
    rw [hrep.1 x hx y hy, map_mul]
    rfl
  have hN : N ≠ 0 := by have := hP.three; omega
  have hγ0 : Θ.γ ≠ 0 := by
    intro h
    have := Θ.hγ
    rw [h, zero_pow hN] at this
    exact hc0 this.symm
  obtain ⟨p', hp'⟩ := Θ.plc a pl
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨p, hp⟩ : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
      have key : ∀ (b : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ b), b = 0 →
          (∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h)) →
          ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
        rintro b p rfl h
        exact ⟨p, h⟩
      exact key _ p' (zero_div _) hp'
    obtain ⟨X, hX⟩ := F.spec0 p
    obtain ⟨W, hW⟩ := F.v0c k c Θ.γ hfd hKk hck Θ.hγ hc0
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) _ (Θ.in0 g (hGal _ hgk)) (hp g hg) (Θ.ht g),
      G.red_conj (R := fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (hW _ hgk)]
    have hr : red (fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (S.σ g) = rd (F.V0 (S.σ g) (Θ.γ / S.σ g Θ.γ)) := rfl
    rw [hr]
    group
  · have ht0 : a / Θ.γ ≠ 0 := div_ne_zero ha0 hγ0
    have ht1 : (a / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro h
      exact ha ((div_eq_one_iff_eq hc0).1 h)
    obtain ⟨X, hX⟩ := F.spec _ p' ht0 ht1
    have e : ((a / Θ.γ) ^ N)⁻¹ = c / a ^ N := by rw [div_pow, Θ.hγ, inv_div]
    rw [e] at hX
    obtain ⟨W, hW⟩ := F.scale₃ k (c / a ^ N) 1 a hfd hKk (div_mem hck (pow_mem hak N)) k.one_mem hak ha0
    rw [div_mul_cancel₀ _ (pow_ne_zero N ha0), one_mul] at hW
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) (Θ.in0 g (hGal _ hgk)) (hp' g hg), G.red_conj (hW _ hgk)]
    group
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace I
section lin
variable {n : ℕ} {K : Type} [Field K]

lemma unit_det (U : GL (Fin n) K) : IsUnit U.val.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit

lemma inn_eq_id_of_scalar (U : GL (Fin n) K) {a : K} (ha : U.val = a • 1) : C.inn U.val = id := by
  funext M
  have hc : U.val * M = M * U.val := by rw [ha]; simp
  simp only [C.inn, id]
  rw [hc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (unit_det U), Matrix.mul_one]

lemma out_smul (J : Mat n K) (hJ : IsUnit J.det) {a : K} (ha : a ≠ 0) : C.out (a • J) = C.out J := by
  have hi : (a • J)⁻¹ = a⁻¹ • J⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.mul_nonsing_inv _ hJ]
  funext M
  simp only [C.out, hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]

lemma innerAut_outerAut (Z J : Mat n K) (hZ : IsUnit Z.det) (M : Mat n K) :
    C.inn Z (C.out J M) = C.out (Z * J * Zᵀ) (C.inn Z M) := by
  have hZt : IsUnit Zᵀ.det := by rwa [Matrix.det_transpose]
  have h1 : Zᵀ * Zᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hZt
  simp only [C.inn, C.out, Matrix.transpose_mul, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.mul_neg, Matrix.neg_mul]
  rw [← Matrix.transpose_nonsing_inv] at h1
  congr 1
  calc Z * (J * Mᵀ * J⁻¹) * Z⁻¹ = Z * J * (1 * Mᵀ * 1) * J⁻¹ * Z⁻¹ := by
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [← h1]
        simp only [Matrix.mul_assoc]
end lin
section st
variable {F : Fld} {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {g h : FunctionFieldGaloisGroup F}
lemma st_mul (hg : MemPlaceDecompositionGroup pl g) (hh : MemPlaceDecompositionGroup pl h) : MemPlaceDecompositionGroup pl (g * h) := fun z => by
  have e : (g * h).1 z = g.1 (h.1 z) := rfl
  rw [e, hg, hh]
lemma st_inv (hg : MemPlaceDecompositionGroup pl g) : MemPlaceDecompositionGroup pl g⁻¹ := fun z => by
  have e : g.1 (g⁻¹.1 z) = z := by
    have e' : (g * g⁻¹).1 z = z := by simp
    exact e'
  rw [← hg, e]
end st
section pr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K]

lemma ad_one (A : PolarisedRepWithAdjoint S L n K) {g : FunctionFieldGaloisGroup (kp L)} (hm : S.σ g ∈ Gal L) {a : K} (ha : (A.ρ g).val = a • 1) :
    A.Ad g = 1 := by
  apply DFunLike.coe_injective
  rw [A.adi g hm, inn_eq_id_of_scalar _ ha]
  rfl

lemma sym_J (A : PolarisedRepWithAdjoint S L n K) {g : FunctionFieldGaloisGroup (kp L)} (ho : S.σ g ∉ Gal L) (h : A.Ad (g * g) = 1)
    (h2 : (2 : K) ≠ 0) (hn : Odd n) : (A.J g).valᵀ = (A.J g).val := by
  have e : C.out (A.J g).val ∘ C.out (A.J g).val = id := by
    rw [← A.adjoint_eq_outer g ho]
    have := congrArg (fun f : Equiv.Perm (Mat n K) => (f : Mat n K → Mat n K)) ((map_mul A.Ad g g).symm.trans h)
    exact this
  exact (C.scale₃ n K 1 1 (A.J g) (A.J g) hn.pos).2.2.2 h2 hn e

lemma ad_eq (A : PolarisedRepWithAdjoint S L n K) {g g0 : FunctionFieldGaloisGroup (kp L)} (h : A.Ad (g0⁻¹ * g) = 1) : A.Ad g = A.Ad g0 := by
  rw [map_mul, map_inv] at h
  exact (inv_mul_eq_one.1 h).symm
end pr
section tf
variable {N p : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {n : ℕ} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
  {om : G →* (kl p)ˣ}

lemma hom_one {H : Subgroup G} {r : Rep n (kl p)} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact left_eq_mul.1 this

lemma isHom_red_and_exists_conj {A : PolarisedRepWithAdjoint S L n (kl p)} (tf : IsTransportedFamily A N c R om) (hN : 0 < N) (hc : c ≠ 0) (cm : CM (kp L) L)
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) : IsHom (Gal L) (red (R c 0)) ∧ ∃ X : GL (Fin n) (kl p),
      ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Gal L → A.ρ g = X * red (R c 0) (S.σ g) * X⁻¹ := by
  have h0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc.symm
  obtain ⟨h1, -, X, hX⟩ := tf.spc 0 p0 L h0 cm.fd le_rfl L.zero_mem
  exact ⟨h1, X, hX⟩

lemma adjoint_eq_one_at_zero_place {A : PolarisedRepWithAdjoint S L n (kl p)} (tf : IsTransportedFamily A N c R om) (hN : 0 < N) (hc : c ≠ 0) (cm : CM (kp L) L)
    {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {g : FunctionFieldGaloisGroup (kp L)} (hg : MemPlaceDecompositionGroup p0 g) (h1 : S.σ g = 1) : A.Ad g = 1 := by
  obtain ⟨hh, X, hX⟩ := isHom_red_and_exists_conj tf hN hc cm p0
  have hm : S.σ g ∈ Gal L := h1 ▸ (Gal L).one_mem
  have e : A.ρ g = 1 := by rw [hX g hg hm, h1, hom_one hh]; simp
  exact ad_one A hm (a := 1) (by rw [e]; simp)

lemma targetRep_adjoint_eq_one {B : PolarisedRepWithAdjoint S L n (kl p)} {T : Rep n (kl p)} (tg : IsTargetRep B T om) {g : FunctionFieldGaloisGroup (kp L)}
    (h1 : S.σ g = 1) : B.Ad g = 1 := by
  have hm : S.σ g ∈ Gal L := h1 ▸ (Gal L).one_mem
  have e : B.ρ g = 1 := by rw [tg.hρ g hm, h1, hom_one tg.hom]
  exact ad_one B hm (a := 1) (by rw [e]; simp)
end tf
lemma fix_one {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] : C.Fix p ((1 : GL (Fin n) K)).val := by
  intro i j
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases h : i = j <;> simp [h, hp]
end I
open I

protected theorem rfl : ReferencePointLocal := by
  intro N n p _ L S c R om A B ρb p0 P hN hc cm tf tg hle hsc
  refine ⟨1, fix_one p, fun g hst hσ => ?_⟩
  have hm : S.σ g ∈ Gal L := hle hσ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hsc _ (⟨hσ.1, hm⟩ : S.σ g ∈ Dec P ⊓ Gal L)
  obtain ⟨-, X, hX⟩ := isHom_red_and_exists_conj tf hN hc cm p0
  have e1 : A.Ad g = 1 := by
    refine ad_one A hm (a := b) ?_
    rw [hX g hst hm]
    have : (X * red (R c 0) (S.σ g) * X⁻¹).val = X.val * (red (R c 0) (S.σ g)).val * X⁻¹.val := rfl
    rw [this, hb]
    simp
  have e2 : B.Ad g = 1 := by
    refine ad_one B hm (a := a) ?_
    rw [tg.hρ g hm, ha]
  rw [e1, e2]
  rfl

theorem referencePointComplexConj_holds : ReferencePointComplexConj := by
  intro N n p _ L S c R om A B ρb p0 s hN hc hn hp cm tf tg hJA hJB hs
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, fix_one p, fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hs2 : s * s = 1 := AlgEquiv.ext fun z => φ.injective (by
    show φ (s (s z)) = φ z
    rw [hφ, hφ, star_star])
  have hσ2 : S.σ (g0 * g0) = 1 := by rw [map_mul, hσ0, hs2]
  have h2 : (2 : kl p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : kl p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (kl p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  have sA := sym_J A hout (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul hg0 hg0) hσ2) h2 hn
  have sB := sym_J B hout (targetRep_adjoint_eq_one tg hσ2) h2 hn
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  obtain ⟨Y, ν, hY, hdet, hν, -, hYJ⟩ := C.sym p (kl p) n 1 ((μB : kl p) • (B.J g0).val) ((μA : kl p) • (A.J g0).val)
    hp one_pos hn (by simpa using hFB) (by simpa using hFA) (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) (dsm _ _ dA)
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, by simpa using hY, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace J
variable {F : Fld} {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a}

lemma MemPlaceDecompositionGroup₂.mul {x y : FunctionFieldGaloisGroup F} (hx : MemPlaceDecompositionGroup pl x) (hy : MemPlaceDecompositionGroup pl y) : MemPlaceDecompositionGroup pl (x * y) := fun z =>
  (hx (y.1 z)).trans (hy z)

lemma MemPlaceDecompositionGroup₂.inv {x : FunctionFieldGaloisGroup F} (hx : MemPlaceDecompositionGroup pl x) : MemPlaceDecompositionGroup pl x⁻¹ := fun z => by
  have e : x.1 (x⁻¹.1 z) = z := x.1.apply_symm_apply z
  rw [← hx (x⁻¹.1 z), e]

lemma conj_mem {F L : Fld} (cm : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  have le : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_antitone cm.le
  by_cases h : s ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem h hg) ((Gal L).inv_mem h)
  · have h1 : s * g ∉ Gal L := fun e => h (by simpa using (Gal L).mul_mem e ((Gal L).inv_mem hg))
    have h2 : s⁻¹ ∉ Gal L := fun e => h (by simpa using (Gal L).inv_mem e)
    exact cm.two _ ((Gal F).mul_mem hs (le hg)) _ ((Gal F).inv_mem hs) h1 h2
end J

theorem targetRepModL_holds : TargetRepModL := by
  intro N n q _ L S c R om A p0 hN hc cm tf
  have h0 : (0 : Qb) ^ N ≠ c := by
    rw [zero_pow hN.ne']; exact hc.symm
  obtain ⟨hhom, hsm, X, hX⟩ := tf.spc 0 p0 L h0 cm.fd le_rfl (zero_mem L)
  have lift : ∀ h : FunctionFieldGaloisGroup (kp L), ∃ h', MemPlaceDecompositionGroup p0 h' ∧ S.σ h' = S.σ h := fun h =>
    S.lift 0 p0 (S.σ h) (S.mem h) (map_zero _)
  choose s0 hs0 hs0σ using lift
  have Thom : IsHom (Gal L) (fun τ => X * red (R c 0) τ * X⁻¹) := fun a ha b hb => by
    simp only [hhom a ha b hb]; group
  have kerAd : ∀ k, MemPlaceDecompositionGroup p0 k → S.σ k = 1 → A.Ad k = 1 := fun k hk hσ => by
    have hm : S.σ k ∈ Gal L := hσ ▸ (Gal L).one_mem
    have e1 : A.ρ k = 1 := by
      rw [hX k hk hm, hσ, hhom.one]; simp
    refine Equiv.ext fun M => ?_
    rw [A.adi k hm, e1]
    simp [C.inn]
  have eqAd : ∀ x y, MemPlaceDecompositionGroup p0 x → MemPlaceDecompositionGroup p0 y → S.σ x = S.σ y → A.Ad x = A.Ad y := fun x y hx hy e => by
    have := kerAd (x⁻¹ * y) (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv hx) hy) (by simp [e])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  have hσ3 : ∀ s g, S.σ (s0 s * s0 g * (s0 s)⁻¹) = S.σ (s * g * s⁻¹) := fun s g => by
    simp only [map_mul, map_inv, hs0σ]
  refine ⟨⟨fun h => X * red (R c 0) (S.σ h) * X⁻¹, fun h => om (S.σ h), fun h => A.J (s0 h),
    ⟨⟨fun h => A.Ad (s0 h), ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, X, ⟨?_, ?_, Thom, ?_⟩, ?_, ?_⟩
  · exact kerAd _ (hs0 1) (by rw [hs0σ, map_one])
  · intro x y
    show A.Ad (s0 (x * y)) = A.Ad (s0 x) * A.Ad (s0 y)
    rw [← map_mul]
    exact eqAd _ _ (hs0 _) (J.MemPlaceDecompositionGroup₂.mul (hs0 _) (hs0 _)) (by simp only [map_mul, hs0σ])
  · intro x y hx hy
    show X * red (R c 0) (S.σ (x * y)) * X⁻¹ = _
    rw [map_mul]
    exact Thom _ hx _ hy
  · intro x y _ _
    simp only [map_mul]
  · intro s g _
    simp only [map_mul, map_inv]
    rw [mul_comm (om (S.σ s)), mul_assoc, mul_inv_cancel, mul_one]
  · intro s g hs hg
    have hs' : S.σ (s0 s) ∉ Gal L := by rwa [hs0σ]
    have hg' : S.σ (s0 g) ∈ Gal L := by rwa [hs0σ]
    have hc3 : S.σ (s * g * s⁻¹) ∈ Gal L := by
      simpa only [map_mul, map_inv] using J.conj_mem cm (S.mem s) hg
    have e := A.pol (s0 s) (s0 g) hs' hg'
    rw [hX _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.mul (hs0 s) (hs0 g)) (J.MemPlaceDecompositionGroup₂.inv (hs0 s))) (by rwa [hσ3]), hσ3,
      hX _ (hs0 g) hg', hs0σ, tf.lamD 0 p0 h0 _ (hs0 g) hg', hs0σ] at e
    exact e
  · intro h hh
    show ⇑(A.Ad (s0 h)) = _
    rw [A.adi _ (by rwa [hs0σ]), hX _ (hs0 h) (by rwa [hs0σ]), hs0σ]
  · intro h hh
    exact A.adjoint_eq_outer _ (by rwa [hs0σ])
  · intro h _; rfl
  · intro h _; rfl
  · exact ⟨(hsm.choose), hsm.choose_spec.1, fun g hg hN' => by
      simp [hsm.choose_spec.2 g hg hN']⟩
  · exact fun h hh hm => hX h hh hm
  · intro h h' hh' e
    exact eqAd _ _ (hs0 h) hh' (by rw [hs0σ, e])

theorem targetRepModP_holds : TargetRepModP := by
  intro prx N n p _ L S ρb om cm ho ok rj
  have hJ : ∀ h : FunctionFieldGaloisGroup (kp L), ∃ Jm : GL (Fin n) (kl p), S.σ h ∉ Gal L → IsProjRational p Jm ∧
      ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
        ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (S.σ h * g * (S.σ h)⁻¹)).val =
          Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val := fun h => by
    by_cases hh : S.σ h ∈ Gal L
    · exact ⟨1, fun e => (e hh).elim⟩
    · obtain ⟨Jm, h1, h2⟩ := rj _ (S.mem h) hh
      exact ⟨Jm, fun _ => ⟨h1, h2⟩⟩
  choose Jf hJf using hJ
  obtain ⟨pl⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  have sur : ∀ τ ∈ Gal L, ∃ h, S.σ h = τ := fun τ hτ => by
    obtain ⟨h, -, e⟩ := S.lift 0 pl τ (IntermediateField.fixingSubgroup_antitone cm.le hτ) (map_zero _)
    exact ⟨h, e⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := prx L S n (kl p) (fun h => ρb (S.σ h)) (fun h => om (S.σ h)) Jf cm
    (fun a b ha hb => by
      simp only [map_mul]; exact ok.hom _ ha _ hb)
    (fun a b _ _ => by simp only [map_mul])
    (fun s g _ => by
      simp only [map_mul, map_inv]
      rw [mul_comm (om (S.σ s)), mul_assoc, mul_inv_cancel, mul_one])
    (fun s g hs hg => by
      obtain ⟨b, hb⟩ := ho.1 (S.σ g)
      have e1 := ho.2 _ b hb
      have e2 := (hJf s hs).2 _ hg b hb
      simp only [map_mul, map_inv]
      rw [← e2, smul_smul, e1, one_smul])
    (fun M hM => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by ext i; exact i.elim0⟩
      · refine ok.irr.schur hn M fun g hg => ?_
        obtain ⟨h, rfl⟩ := sur g hg
        exact hM h hg)
  refine ⟨A, ⟨fun h _ => by rw [hA1], fun h _ => by rw [hA2], ok.hom, ok.sm⟩, fun h hh => ?_,
    fun h hh => ?_⟩
  · obtain ⟨ρ₀, χ, -, hf, he⟩ := ok.fix
    refine ⟨(χ (S.σ h))⁻¹, ?_⟩
    rw [hA1]
    show C.Fix p (((χ (S.σ h))⁻¹ : (kl p)ˣ).val • (ρb (S.σ h)).val)
    rw [he _ hh, smul_smul, Units.inv_mul, one_smul]
    exact hf _ hh
  · rw [hA3]
    exact (hJf h hh).1
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace A
variable {F : Fld} (S : Sg F)

theorem constEmbedding_cancel {x y : Qb} (h : kc x = kc y) : x = y := MoretBaillyTheory.SimpleRootsOfFibre.cH_injective x y h

theorem decOn_iff {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (τ : G) :
    MoretBaillyTheory.DecOn p g.1 Set.univ τ ↔ MemPlaceDecompositionGroup p g ∧ S.σ g = τ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, AlgEquiv.ext fun x => constEmbedding_cancel ?_⟩
    rw [← S.act]
    exact h2 x trivial
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, fun c _ => S.act g c⟩

theorem decOn_id {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (h : MoretBaillyTheory.DecOn p g.1 Set.univ id) : MemPlaceDecompositionGroup p g ∧ S.σ g = 1 :=
  (decOn_iff S p g 1).1 h

theorem decOn_N {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (N : Fld) (h1 : MemPlaceDecompositionGroup p g) (h2 : S.σ g ∈ Gal N) :
    MoretBaillyTheory.DecOn p g.1 N id := ⟨h1, fun c hc => by
  have h3 : S.σ g c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h2 c hc
  have h4 := S.act g c
  rw [h3] at h4
  exact h4⟩

theorem poly (g : FunctionFieldGaloisGroup F) (q : Qb[X]) :
    g.1 (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb (q.map (S.σ g : Qb →+* Qb)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial n a =>
    have h := S.act g a
    unfold kc at h
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, MoretBaillyTheory.SimpleRootsOfFibre.ar_apply_X, h]
    simp

theorem img (hI : PlaceImageStatement) (g : FunctionFieldGaloisGroup F) (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a) :
    ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ (S.σ g a), ∀ z, g.1 z ∈ p'.O ↔ z ∈ p.O := by
  refine hI g.1 (S.σ g).toRingEquiv a _ p fun q => ⟨q.map ((S.σ g).symm : Qb →+* Qb), ?_, ?_⟩
  · rw [poly S, Polynomial.map_map]
    congr 1
    ext n
    simp
  · have h := Polynomial.eval_map_apply (p := q.map ((S.σ g).symm : Qb →+* Qb)) (S.σ g : Qb →+* Qb) a
    rw [Polynomial.map_map] at h
    have e : q.map ((S.σ g : Qb →+* Qb).comp ((S.σ g).symm : Qb →+* Qb)) = q := by
      ext n
      simp
    rw [e] at h
    exact h.symm

theorem fontaineMazurStatement_conj {a a' : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (p' : MoretBaillyTheory.PlaceOverPoint₂ a') (u g : FunctionFieldGaloisGroup F) (h : ∀ z, u.1 z ∈ p'.O ↔ z ∈ p.O)
    (hg : MemPlaceDecompositionGroup p g) : MemPlaceDecompositionGroup p' (u * g * u⁻¹) := fun z => by
  obtain ⟨y, rfl⟩ := u.1.surjective z
  have e : (u * g * u⁻¹).1 (u.1 y) = u.1 (g.1 y) := by
    show u.1 (g.1 (u.1.symm (u.1 y))) = _
    rw [RingEquiv.symm_apply_apply]
  rw [e, h, h, hg]

theorem mv_inv {a a' : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (p' : MoretBaillyTheory.PlaceOverPoint₂ a') (u : FunctionFieldGaloisGroup F) (h : ∀ z, u.1 z ∈ p'.O ↔ z ∈ p.O) (z : Kb) :
    (u⁻¹).1 z ∈ p.O ↔ z ∈ p'.O := by
  rw [← h]
  have e : u.1 ((u⁻¹).1 z) = z := u.1.apply_symm_apply z
  rw [e]

theorem exists_place_of_eq_zero (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (b : Qb) (hb : b = 0) : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ b, p.O = p0.O := by
  subst hb
  exact ⟨p0, rfl⟩

variable {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q)

abbrev XX : Type := {x : Q // ∃ k, S.σ k = 1 ∧ x = Ad k}

variable (hk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h)

include hk in
theorem stay (h : FunctionFieldGaloisGroup F) (x : XX S Ad) : ∃ k, S.σ k = 1 ∧ Ad h * x.1 * (B h)⁻¹ = Ad k := by
  obtain ⟨k, h1, h2⟩ := x.2
  obtain ⟨k', h3, h4⟩ := hk h
  refine ⟨h * k * h⁻¹ * k', by simp [h1, h3], ?_⟩
  have h5 : Ad k' = Ad h * (B h)⁻¹ := by rw [h4]; simp
  rw [h2, map_mul, map_mul, map_mul, map_inv, h5]
  group

@[reducible] def ma : MulAction (FunctionFieldGaloisGroup F) (XX S Ad) where
  smul h x := ⟨Ad h * x.1 * (B h)⁻¹, stay S Ad B hk h x⟩
  one_smul x := Subtype.ext (by
    show Ad 1 * x.1 * (B 1)⁻¹ = x.1
    simp)
  mul_smul g h x := Subtype.ext (by
    show Ad (g * h) * x.1 * (B (g * h))⁻¹ = Ad g * (Ad h * x.1 * (B h)⁻¹) * (B g)⁻¹
    rw [map_mul, map_mul]
    group)

def ac : FunctionFieldGaloisGroup F →* Equiv.Perm (XX S Ad) := @MulAction.toPermHom _ _ _ (ma S Ad B hk)

theorem ac_val (h : FunctionFieldGaloisGroup F) (x : XX S Ad) : (ac S Ad B hk h x).1 = Ad h * x.1 * (B h)⁻¹ := rfl

theorem fin (K : Subgroup (FunctionFieldGaloisGroup F)) [K.Normal] [Finite (FunctionFieldGaloisGroup F ⧸ K)] (hK : ∀ h ∈ K, Ad h = 1) : Finite (XX S Ad) := by
  let f := QuotientGroup.lift K Ad (fun h hh => hK h hh)
  have h1 : (Set.range f).Finite := Set.finite_range f
  have h2 : {x : Q | ∃ k, S.σ k = 1 ∧ x = Ad k}.Finite := h1.subset (by
    rintro x ⟨k, -, rfl⟩
    exact ⟨QuotientGroup.mk k, rfl⟩)
  exact h2.to_subtype
end A
open A

theorem moretBaillyAdjointAction_holds : MoretBaillyAdjointAction := by
  intro hI hF F S Q _ Ad B K p0 Ss d k₀ hTR hmax hsame hd hN hO hin hK hB hk hk0 hc
  have := hF F K hO
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (XX S Ad) := fin S Ad K fun h hh => (hK h hh).1
  let ψ : FunctionFieldGaloisGroup F ⧸ K →* Equiv.Perm (XX S Ad) := QuotientGroup.lift K (ac S Ad B hk) (fun h hh => by
    show ac S Ad B hk h = 1
    ext x
    rw [ac_val, (hK h hh).1, (hK h hh).2]
    simp)
  let _ : MulAction (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) := MulAction.compHom (XX S Ad) ψ
  let φ : FunctionFieldGaloisGroup F →* FunctionFieldGaloisGroup F ⧸ K := QuotientGroup.mk' K
  have hφ : ∀ (h : FunctionFieldGaloisGroup F) (x : XX S Ad), (φ h • x).1 = Ad h * x.1 * (B h)⁻¹ := fun _ _ => rfl
  have hφ1 : ∀ h, φ h = 1 ↔ h ∈ K := fun h => QuotientGroup.eq_one_iff h
  obtain ⟨p₀, hp₀⟩ := exists_place_of_eq_zero p0 (algebraMap F Qb 0) (map_zero _)
  have hst : ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup p₀ g ↔ MemPlaceDecompositionGroup p0 g := fun g => by unfold MemPlaceDecompositionGroup; rw [hp₀]
  have ref : ∀ (H : Set G) (k : FunctionFieldGaloisGroup F) (h1 : S.σ k = 1),
      (∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ H → Ad g * Ad k = Ad k * B g) →
      MoretBaillyTheory.ReferencePoint φ d H 0 p₀ (⟨Ad k, k, h1, rfl⟩ : XX S Ad) := fun H k h1 h2 =>
    { unr := fun h hh => by
        obtain ⟨a1, a2⟩ := decOn_id S _ _ hh
        exact (hφ1 h).2 (hin h ((hst h).1 a1) a2)
      fix := fun σ hσ g hg => by
        obtain ⟨a1, a2⟩ := (decOn_iff S _ _ _).1 hg
        apply Subtype.ext
        rw [hφ]
        show Ad g * Ad k * _ = Ad k
        rw [h2 g ((hst g).1 a1) (a2 ▸ hσ)]
        simp
      ne := hd }
  let x₀ : Ideal Zb → XX S Ad := fun P =>
    if h : P ∈ Ss then ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ else ⟨Ad 1, 1, map_one _, rfl⟩
  have hx₀ : ∀ P (h : P ∈ Ss), x₀ P = ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ := fun P h => dif_pos h
  obtain ⟨N, a, p, x, hG, hT, ha, hda, hfix, hP⟩ := MoretBaillyTheory.moretBaillyTotallyReal_holds F hTR Ss hmax hsame (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) φ d
    (by
      obtain ⟨T, hT⟩ := hO
      exact ⟨T, fun g hg => (hφ1 g).2 (hT g hg)⟩)
    (by
      rintro ⟨_, k₁, a1, rfl⟩ ⟨_, k₂, a2, rfl⟩
      have e : S.σ (k₂ * k₁⁻¹) = 1 := by simp [a1, a2]
      refine ⟨k₂ * k₁⁻¹, (S.geo _).2 e, Subtype.ext ?_⟩
      rw [hφ, hB _ e]
      simp)
    (fun _ => 0) (fun _ => 1) (fun _ => p₀) x₀
    (fun P h => ⟨one_ne_zero, by
      rw [hx₀ P h]
      exact ref (AutomorphyLiftingStatement.loc F P) (k₀ P) (hk0 P h).1 (hk0 P h).2⟩)
    (fun c hc' => by
      obtain ⟨k, a1, a2⟩ := hc c hc'
      exact ⟨0, p₀, _, ref {c} k a1 a2⟩)
  obtain ⟨x, k, hk1, rfl⟩ := x
  have hki : S.σ k⁻¹ = 1 := by simp [hk1]
  obtain ⟨pb, hpb⟩ : ∃ pb : MoretBaillyTheory.PlaceOverPoint₂ a, ∀ z, (k⁻¹).1 z ∈ pb.O ↔ z ∈ p.O := by
    have h := img S hI k⁻¹ a p
    rw [hki] at h
    exact h
  refine ⟨N, a, pb, hG, hT, ha, hda, fun g g1 g2 => ?_, fun P hPs s hs => ?_⟩
  · have h1 := fontaineMazurStatement_conj pb p k⁻¹⁻¹ g (mv_inv p pb k⁻¹ hpb) g1
    rw [inv_inv] at h1
    have h2 : S.σ (k * g * k⁻¹) ∈ Gal N := by simpa [hk1] using g2
    have h3 := congrArg Subtype.val (hfix _ (decOn_N S p _ N h1 h2))
    rw [hφ] at h3
    simp only [map_mul, map_inv, hB k hk1, one_mul, inv_one, mul_one, inv_mul_cancel_right] at h3
    rw [mul_assoc, mul_eq_left, mul_inv_eq_one] at h3
    exact h3
  · obtain ⟨hP1, hP2⟩ := hP P hPs
    refine ⟨(hP1 s hs).1, fun O hO' => by simpa using (hP1 s hs).2 O hO', ?_⟩
    obtain ⟨t, -, ht⟩ := S.lift 0 p0 s hs (map_zero s)
    obtain ⟨p', hp'⟩ := img S hI t⁻¹ a pb
    obtain ⟨δ, d1, d2, d3⟩ := hP2 (t⁻¹ * k⁻¹) _ p' fun z => by
      rw [← hpb, ← hp']
      rfl
    have d1' := (S.geo δ).1 d1
    refine ⟨t * δ, by simp [ht, d1'], ?_, fun g g₂ g1 g2 g3 g4 => ?_⟩
    · have h3 := congrArg Subtype.val d2
      rw [hφ, hφ, hx₀ P hPs] at h3
      simp only [map_mul, map_inv, hB k hk1, hB δ d1', inv_one, mul_one, inv_mul_cancel_right, inv_inv] at h3 ⊢
      rw [mul_assoc, h3]
      simp
    · have h1 := fontaineMazurStatement_conj pb p' t⁻¹ g hp' g1
      have h2 : S.σ (t⁻¹ * g * t⁻¹⁻¹) = S.σ g₂ := by
        simp only [map_mul, map_inv, ht, g4]
        group
      have h3 := d3 _ g3 _ g₂ ((decOn_iff S _ _ _).2 ⟨h1, h2⟩) ((decOn_iff S _ _ _).2 ⟨(hst g₂).2 g2, rfl⟩)
      rw [← hφ1]
      simp only [map_mul, map_inv] at h3 ⊢
      have h4 : φ g = φ t * (φ δ * φ g₂ * (φ δ)⁻¹) * (φ t)⁻¹ := by
        rw [← h3]
        group
      rw [h4]
      group
end DworkFamily.R
end
end
