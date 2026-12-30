import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.LeafBundleTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Splitting

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def actionIsRingAutHom (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  ∃ act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp), ∀ σ f, act' σ f = Y.act σ f

def leafActionSetting (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  ∀ act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp), (∀ σ f, act' σ f = Y.act σ f) →
    isPolydiscActionSetting p (MulSemiringAction.toRingAut G Cp) act' (vectorFieldDerivation Y.gc)

def invarianceAllOpenSubgroups (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  W4Norm S → S.taAreMonomialVariables → openSubgroupLatticeActionStatement S → almostInvariantTheoremMonomial →
  ∀ act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp), (∀ σ f, act' σ f = Y.act σ f) →
    ∀ H : Subgroup G, IsOpen (H : Set G) → invariantsBoundAllOpenSubgroups (act'.comp H.subtype)

def connectionTwistFactor (S : W4Base p Cp G) (cs : Cp) (σ : G) : Cp :=
  S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * cs / (σ • cs)

def twistFactorNearOne (S : W4Base p Cp G) (cs : Cp) : Prop :=
  cs ≠ 0 → Continuous (connectionTwistFactor S cs) ∧ connectionTwistFactor S cs 1 = 1 ∧
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ σ ∈ H, ‖connectionTwistFactor S cs σ - 1‖ ≤ (p : ℝ)⁻¹

def componentSpectralBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    (∀ x ∈ S.A n ⊤, ∃ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤) ∧
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) ∧
      x = ∑ a ∈ s, S.mono a (f a)) ∧
    ∃ Cn : ℝ, ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (f a) ≤ Cn * S.snorm (∑ b ∈ s, S.mono b (f b))


def latticeModPowRep (h j : ℕ) (κ : Fin h → Fin (p ^ j)) : padicRationalSpace p h := fun i => ((κ i : ℕ) : ℚ_[p])

def levelExtensionFree (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ n j : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    (∀ x ∈ S.A (n + j) ⊤, ∃ c : (Fin S.h → Fin (p ^ j)) → S.Ainf, (∀ κ, c κ ∈ S.A n ⊤) ∧
      x = ∑ κ, S.mono (((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ) 1 * c κ) ∧
    ∃ C : ℝ, ∀ c : (Fin S.h → Fin (p ^ j)) → S.Ainf, (∀ κ, c κ ∈ S.A n ⊤) →
      ∀ κ, S.snorm (c κ) ≤ C * S.snorm (∑ κ', S.mono (((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ') 1 * c κ')

def isogenyComponentsExist (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  W4Norm S → ∀ j n : ℕ, L.n0 + j ≤ n → ∃ C : ℝ, ∀ g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n),
    ∃ hκ : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp,
      (∀ κ, hκ κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j))) ∧
      (∀ κ, polyradiusGaussNorm (fun _ : Fin S.g => Y.rk (n - j)) (hκ κ) ≤
        C * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) g) ∧
      g = ∑ κ, Y.ua (latticeModPowRep S.h j κ) * MvPowerSeries.subst (S.powerSeriesFamilyIterate L.pp j) (hκ κ)

def isogenyComponentsUnique (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  W4Norm S → ∀ (j : ℕ) (hκ : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp),
    (∀ κ, hκ κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) →
    ∑ κ, Y.ua (latticeModPowRep S.h j κ) * MvPowerSeries.subst (S.powerSeriesFamilyIterate L.pp j) (hκ κ) = 0 → ∀ κ, hκ κ = 0

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def idempotentColumn (N : leafBundle S L Y) (n : ℕ) (j : Fin N.B.n) : Fin N.B.n → S.Ainf :=
  fun i => Y.jt n (N.B.e (Y.rho n) i j)

def connectionOfColumn (N : leafBundle S L Y) (n : ℕ) (j : Fin N.B.n) : Fin N.B.n → S.Ainf :=
  fun i => Y.jt n (N.B.na (fun k => N.B.e (Y.rho n) k j) i)

def levelConnection (N : leafBundle S L Y) (n : ℕ) :
    (Fin N.B.n → S.Ainf) →+ (Fin N.B.n → S.Ainf) where
  toFun v := ∑ j, (Y.dA n (v j) • idempotentColumn N n j + v j • connectionOfColumn N n j)
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Pi.add_apply, map_add, add_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    abel

def levelConnectionProps (N : leafBundle S L Y) : Prop :=
  ∀ n, L.n0 ≤ n →
    (∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), levelConnection N n v ∈ subbundleTowerSections N n (N.B.e (Y.rho n))) ∧
    (∀ c ∈ S.A n ⊤, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
      levelConnection N n (c • v) = Y.dA n c • v + c • levelConnection N n v) ∧
    (∀ w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n),
      levelConnection N n (fun i => Y.jt n (w i)) = fun i => Y.jt n (N.B.na w i)) ∧
    (∀ E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
      (∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) → E * E = E →
      N.B.e (Y.rho n) * E = E → E * N.B.e (Y.rho n) = E →
      (∀ w ∈ subbundleSections N E (Y.rho n), N.B.na w ∈ subbundleSections N E (Y.rho n)) →
      ∀ v ∈ subbundleTowerSections N n E, levelConnection N n v ∈ subbundleTowerSections N n E)

def isExponentDecomposition (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ) : Prop :=
  (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) ∧
  (∀ x ∈ XX, 0 < mx x) ∧ ∑ x ∈ XX, mx x = N.B.m ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ XX,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ E x r * E x r = E x r ∧
      N.B.e r * E x r = E x r ∧ E x r * N.B.e r = E x r ∧
      (∀ y ∈ XX, y ≠ x → E x r * E y r = 0) ∧
      (E x r).trace = (mx x : MvPowerSeries (Fin S.g) Cp) ∧
      (∀ w ∈ subbundleSections N (E x r) r, N.B.na w ∈ subbundleSections N (E x r) r)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ XX,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ XX, E x r = N.B.e r)

def exponentTriangularization (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  ∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ r ∈ admissibleNormRadii Cp p,
    ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
      (∀ j, ws j ∈ subbundleSections N (E x r) r ∧
        N.B.na (ws j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • ws j) ∧
      ∀ w ∈ subbundleSections N (E x r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
        (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • ws j

def exponentEquivariance (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  ∀ σ : N.H, ∀ x ∈ XX, ∃ x' ∈ XX, chiTwistedAction S σ x - x' ∈ leafClassLattice S ∧
    ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (E x r) r, N.B.ρ σ w ∈ subbundleSections N (E x' r) r


def sectionFromDirectImage (Y : leafFunctionData S L) (j : ℕ) {n : ℕ}
    (w : Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : Fin n → MvPowerSeries (Fin S.g) Cp :=
  fun i => ∑ κ, Y.ua (latticeModPowRep S.h j κ) * MvPowerSeries.subst (S.powerSeriesFamilyIterate L.pp j) (w (i, κ))

def directImageBundle (N : leafBundle S L Y) (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H) : Prop :=
  ∃ (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)) (_ : ∀ σ f, act' σ f = Y.act σ f)
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))),
    P.m = N.B.m * p ^ (j * S.h) ∧ isAdmissibleBundleFactor P ∧ (∃ la0 : ℝ, connectionSplittingBound P la0) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ σ : H', ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.ρ σ w ∘ eqv.symm) = N.B.ρ ⟨σ, hH σ.2⟩ (sectionFromDirectImage Y j (w ∘ eqv.symm)))

def directImagesExist (N : leafBundle S L Y) : Prop :=
  W4Norm S → ∃ (H' : Subgroup G) (hH : H' ≤ N.H), IsOpen (H' : Set G) ∧ ∀ j, directImageBundle N j H' hH

def projectorLimitOfTriangular (N : leafBundle S L Y) : Prop :=
  W4Norm S → ∀ (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ),
    isExponentDecomposition N XX E mx → exponentTriangularization N XX E →
    ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
      ∀ x ∈ XX, ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial Cp, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
        vectorSpectralNorm S (((E x (Y.rho n)).map (Y.jt n)).mulVec v - polynomialOperatorApply S P (levelConnection N n) v) ≤
          ε * vectorSpectralNorm S v

def fibreBijectiveOfTriangular (N : leafBundle S L Y) : Prop :=
  W4Norm S → S.sDom → ∀ (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ),
    isExponentDecomposition N XX E mx → exponentTriangularization N XX E →
    ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
    ∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ φ : S.Ainf → Cp,
      (∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b) →
      (∀ c : Cp, φ (S.mono 0 (MvPowerSeries.C c)) = c) →
      (∀ f ∈ S.PolydiscTateAlgebra ⊤, MvPowerSeries.constantCoeff f = 0 → φ (S.mono 0 f) = 0) →
      (∀ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        levelConnection N n v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) →
        (∀ i, φ (v i) = 0) → v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n)))) ∧
      (∀ v₀ ∈ subbundleTowerSections N n (E x (Y.rho n)), ∃ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        levelConnection N n v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) ∧
        ∀ i, φ (v i) = φ (v₀ i))

def exponentDecompositionExists (N : leafBundle S L Y) : Prop :=
  ∃ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (mx : Cp → ℕ), isExponentDecomposition N XX E mx ∧ exponentTriangularization N XX E ∧ exponentEquivariance N XX E

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
