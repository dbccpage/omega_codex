import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AdmissibleLoci
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
def ComplexGaloisHeckeProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ g, GalK D g → ∀ t t' : bT D c, ActRel g t t' → ∀ n,
      ChainHomotopic (C.d n) (fun i => C.opG n g i * C.opT n (t.at n) i) (fun i => C.opT n (t'.at n) i * C.opG n g i)

def H0_hmul : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ h h' : RamifiedHeckeFunction D c W0, ∃ h'' : RamifiedHeckeFunction D c W0, ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h' i) (C.opH n h'')

def ComplexHeckeOneProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∃ h : RamifiedHeckeFunction D c W0, ∀ n, ChainHomotopic (C.d n) (C.opH n h) 1

def ComplexGaloisSubgroupProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ g ∈ Gal D.K, ∀ n, ChainHomotopic (C.d n) (C.opG n g) 1

def ComplexGaloisMulProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ g g', GalK D g → GalK D g' → ∀ n, ChainHomotopic (C.d n) (C.opG n (g * g')) (fun i => C.opG n g i * C.opG n g' i)

def H0_form : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
      IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
      (∀ i < D.β, ¬ C.OccursInDegree i y) ∧ C.OccursInDegree D.β y ∧ C.IsHeckeIrreducibleCohomology y D.β

def H0_sign : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  D.IsGal → ∃ (m : ℕ) (ρ : AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql B.p)),
      (∀ g ∈ Gal D.K, ρ g = 1) ∧ (∀ g g', GalK D g → GalK D g' → ρ (g * g') = ρ g * ρ g') ∧
      (∀ v : Fin m → Ql B.p, (∀ g, GalK D g → ρ g *ᵥ v = v) → v = 0) ∧
      ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
        IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → IsInv φ → EvF n χ φ f → y = f.comp (prT D c n) →
        ∃ ι : (Fin (rankAtPoint y fun k => C.rk k (D.β + 1)) → Ql B.p) →ₗ[Ql B.p] (Fin m → Fin (rankAtPoint y fun k => C.rk k D.β) → Ql B.p),
          (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j, ι x j ∈ C.GeneralizedEigenvectorsAtPoint y D.β) ∧ (∀ x ∈ C.Bc y (D.β + 1), ∀ j, ι x j ∈ C.Bc y D.β) ∧
          (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), (∀ j, ι x j ∈ C.Bc y D.β) → x ∈ C.Bc y (D.β + 1)) ∧
          (∀ (h : RamifiedHeckeFunction D c W0), ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j, ι (C.hY y h (D.β + 1) *ᵥ x) j - C.hY y h D.β *ᵥ ι x j ∈ C.Bc y D.β) ∧
          ∀ g, GalK D g → ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j,
            ι (C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x) j - ∑ k, ρ g j k • (C.galoisMatrixAtPoint y g D.β *ᵥ ι x k) ∈ C.Bc y D.β

def ComplexLevelZeroProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (y : bT D c →+* Ql B.p), IsOfFinOrder χ.μ → χ.δ = 1 → EvS χ 0 f0 →
      LiesOverCharacter χ y → ∀ i,
      ∃ ι, IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι ∧
        (∀ (h : RamifiedHeckeFunction D c W0), ∀ x ∈ C.CyclesAtPoint y i, ι (C.hY y h i *ᵥ x) - (C.opH 0 h i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i) ∧
        ∀ g, GalK D g → ∀ x ∈ C.CyclesAtPoint y i, ι (C.galoisMatrixAtPoint y g i *ᵥ x) - (C.opG 0 g i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i

def ComplexOldformProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p), IsOfFinOrder χ.μ → IsForm 0 χ φ → ArtinGalois.Aut.Sph φ → EvF 0 χ φ f →
      (IsOld χ φ ↔ ∀ᶠ n in NatHyperfilter₂, ∀ w : PlaceOutsideLevel D 0, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1 → ∀ k,
        ‖((LevelHeckePolynomial D c 0 w).map f).coeff k - (((1 - Polynomial.X) ^ (B.b + 1) * (1 + Polynomial.X) ^ B.b : Polynomial (Ql B.p))).coeff k‖ < 1)

def ComplexIsobaricProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), χ.Lev n → IsOfFinOrder χ.μ →
      EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (prT D c n)) →
      ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S (fun w j => (f.comp (prT D c n)) (heckeOperatorFamily w j)) ∧
        (S.r = 1 → ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f)

def ComplexLevelZeroIsobaricProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p) (i : ℕ), χ.δ = 1 → IsOfFinOrder χ.μ →
      EvS χ 0 f0 → C.OccursAtLevelZero f0 s i →
      ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S s ∧ (S.r = 1 → ∃ φ f, IsForm 0 χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF 0 χ φ f ∧
        ∃ E0 : Set (RamanujanSelberg.Pl D.K), E0.Finite ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = s w.1 j)

def H0_bern : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
      ∃ (h : RamifiedHeckeFunction D c W0) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) ∧
        ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
          IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
          ((∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ x ∉ C.Bc y D.β) ↔ SameInertialClass w φ φ0)

def ComplexBernsteinProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
      ∃ (h : RamifiedHeckeFunction D c W0) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) ∧
        ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
          IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
          ((∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ x ∉ C.Bc y D.β) ↔ UnrAt w φ)

def H0_toral : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ χ0 : Arith D) (φ φ0 : RamanujanSelberg.G D.K D.N → ℂ) (f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
      IsOfFinOrder χ.μ → IsOfFinOrder χ0.μ → IsForm n χ φ → IsForm n χ0 φ0 → EvF n χ φ f → EvF n χ0 φ0 f0 → (∀ w, Toral w φ0) →
      (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
      (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w φ φ0) →
      C.hdim (f.comp (prT D c n)) D.β = C.hdim (f0.comp (prT D c n)) D.β → ∀ w, Toral w φ

def ComplexAuxPlaceOperatorProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
      ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
        e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
        ∃ s : Bool → ℕ → Ql B.p,
          (∀ pl j, j ≤ (if pl then B.b + 1 else B.b) → ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.opL k w pl j D.β) *ᵥ x - s pl j • x ∈
            C.Bc (f.comp (prT D c n)) D.β) ∧
          let α (j : Fin D.N) : Ql B.p := if PlaceLiesAbove w (D.qt i n) then B.iC.symm ((U j).ρ Φ 0 0) else (B.iC.symm ((U j).ρ Φ 0 0))⁻¹
          let q : Ql B.p := (Ideal.absNorm w.asIdeal : ℕ)
          (∑ j ∈ Finset.range (B.b + 2), monomial j ((-1) ^ j * q ^ (((j * (j - 1) / 2 : ℕ) : ℤ) - (j * B.b : ℕ)) * s true j) =
            ∏ j with j.val < B.b + 1, (1 - Polynomial.C (α j) * X)) ∧
          ∑ j ∈ Finset.range (B.b + 1), monomial j ((-1) ^ j * q ^ (j * (j + 1) / 2) * (s false j / s true (B.b + 1))) =
            ∏ j with B.b + 1 ≤ j.val, (1 - Polynomial.C (α j) * X)

def H9_iso : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), χ.δ = 1 →
      (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → LiesOverCharacter χ y → C.OccursInDegree D.β y →
      ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ ∀ w, ¬ D.LiesAbovePlaceSet₂ D.S0 w → ∃ a, S.HasIsobaricSatakeParameters w a ∧ (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a

def H9_tr : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
      ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W) (m : Fin D.N → ℤ),
      (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 → StrictAnti m →
      ∃ (h : RamifiedHeckeFunction D c W0) (κ : Ql B.p), κ ≠ 0 ∧ ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ →
        EvF n χ φ f → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V →
        (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u) →
        C.TrOn (f.comp (prT D c n)) h (κ * (C.hdim (f.comp (prT D c n)) D.β : Ql B.p) *
          ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (s j) u = θ j u),
            ∏ j, B.iC.symm ((U (s j)).ρ Φ 0 0) ^ m j)

def CanHypN2 : Prop := RkBd → ComplexGaloisHeckeProperty → H0_hmul → ComplexHeckeOneProperty → ComplexGaloisSubgroupProperty → ComplexGaloisMulProperty → H0_form → H0_sign → ComplexLevelZeroProperty → ComplexOldformProperty → ComplexIsobaricProperty → ComplexLevelZeroIsobaricProperty → H0_bern → ComplexBernsteinProperty → H0_toral → ComplexAuxPlaceOperatorProperty → H9_iso → H9_tr → @CanHyp canSpec
end ArtinGalois.Fam
