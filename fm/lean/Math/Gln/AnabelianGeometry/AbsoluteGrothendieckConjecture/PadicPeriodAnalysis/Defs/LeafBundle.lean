import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def leafClassLattice (S : W4Base p Cp G) : Set Cp := S.be '' (S.lat 0 : Set (padicRationalSpace p S.h))

def chiTwistedAction (S : W4Base p Cp G) (σ : G) (x : Cp) : Cp := S.ι (S.chi σ : ℤ_[p]) * σ • x

structure leafFunctionData (S : W4Base p Cp G) (L : LeafData S) where
  gc : Fin S.g → MvPowerSeries (Fin S.g) Cp
  gc_int : ∀ i I, ‖MvPowerSeries.coeff I (gc i)‖ ≤ 1
  cs : Cp
  cs_ne : cs ≠ 0
  ds : Derivation Cp (MvPowerSeries (Fin S.g) Cp) (MvPowerSeries (Fin S.g) Cp)
  derivationEq : ∀ f, ds f = MvPowerSeries.C cs * vectorFieldDerivation gc f
  dprime_invariant : ∀ (f : S.integralPowerSeries) (hf : vectorFieldDerivation gc (f : MvPowerSeries (Fin S.g) Cp) ∈ S.integralPowerSeries) I,
    ((MvPowerSeries.coeff I (L.De ⟨_, hf⟩) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      vectorFieldDerivation gc ((MvPowerSeries.coeff I (L.De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp)
  dprime_mulP_pullback : ∀ f : MvPowerSeries (Fin S.g) Cp,
    vectorFieldDerivation gc (MvPowerSeries.subst L.pp f) =
      MvPowerSeries.C (p : Cp) * MvPowerSeries.subst L.pp (vectorFieldDerivation gc f)
  act : G → MvPowerSeries (Fin S.g) Cp → MvPowerSeries (Fin S.g) Cp
  act_int : ∀ (σ : G) (f : S.integralPowerSeries), act σ f = (L.actR σ f : MvPowerSeries (Fin S.g) Cp)
  act_subst : ∀ (σ : G) (f : MvPowerSeries (Fin S.g) Cp),
    act σ f = MvPowerSeries.subst (fun i => act σ (MvPowerSeries.X i))
      ((fun I => σ • MvPowerSeries.coeff I f : MvPowerSeries (Fin S.g) Cp))
  leafDeriv_equivariant : ∀ (σ : G) (f : MvPowerSeries (Fin S.g) Cp),
    act σ (ds f) = MvPowerSeries.C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * ds (act σ f)
  ua : padicRationalSpace p S.h → MvPowerSeries (Fin S.g) Cp
  unit_integral : ∀ a ∈ S.lat 0, ua a ∈ S.integralPowerSeries
  unit_constantCoeff : ∀ a ∈ S.lat 0, MvPowerSeries.constantCoeff (ua a) = 1
  unit_zero₂ : ua 0 = 1
  unit_add₂ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, ua (a + b) = ua a * ua b
  unit_character : ∀ a ∈ S.lat 0, ∀ (h : ua a ∈ S.integralPowerSeries) I,
    ((MvPowerSeries.coeff I (L.De ⟨ua a, h⟩) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      MvPowerSeries.C (MvPowerSeries.coeff I (ua a)) * ua a
  unit_subst_mulP : ∀ a ∈ S.lat 0, MvPowerSeries.subst L.pp (ua a) = ua ((p : ℚ_[p]) • a)
  mulP_act : ∀ (σ : G) (f : MvPowerSeries (Fin S.g) Cp),
    act σ (MvPowerSeries.subst L.pp f) = MvPowerSeries.subst L.pp (act σ f)
  leafDeriv_unit : ∀ a ∈ S.lat 0, ds (ua a) = MvPowerSeries.C (S.be a) * ua a
  act_unit₂ : ∀ (σ : G), ∀ a ∈ S.lat 0, act σ (ua a) = ua (S.act σ a)
  sF : MvPowerSeries (Fin S.g) Cp
  uF : Fin S.e → MvPowerSeries (Fin S.g) Cp
  leafCoord_mem : ∀ r ∈ admissibleNormRadii Cp p, sF ∈ tateAlgebraEqualRadius Cp S.g r
  leafFunctionMem : ∀ r ∈ admissibleNormRadii Cp p, ∀ l, uF l ∈ tateAlgebraEqualRadius Cp S.g r
  leafCoord_constantCoeff : MvPowerSeries.constantCoeff sF = 0
  transverseCoord_constantCoeff : ∀ l, MvPowerSeries.constantCoeff (uF l) = 0
  leafDeriv_leafCoord : ds sF = 1
  leafDeriv_transverseCoord : ∀ l, ds (uF l) = 0
  lin_basis : IsUnit (Matrix.det (Matrix.of fun (i j : Fin S.g) =>
    MvPowerSeries.coeff (Finsupp.single j 1) ((Fin.cons sF uF : Fin S.g → MvPowerSeries (Fin S.g) Cp) i)))
  rho : ℕ → ℝ
  rho_mem : ∀ n, rho n ∈ admissibleNormRadii Cp p
  jt : ℕ → MvPowerSeries (Fin S.g) Cp → S.Ainf
  levelRestriction_mem₂ : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n), jt n f ∈ S.A n ⊤
  jt_add : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n), ∀ f' ∈ tateAlgebraEqualRadius Cp S.g (rho n),
    jt n (f + f') = jt n f + jt n f'
  jt_mul : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n), ∀ f' ∈ tateAlgebraEqualRadius Cp S.g (rho n),
    jt n (f * f') = jt n f * jt n f'
  jt_C : ∀ n, L.n0 ≤ n → ∀ c : Cp, jt n (MvPowerSeries.C c) = S.mono 0 (MvPowerSeries.C c)
  levelRestriction_integral : ∀ n (hn : L.n0 ≤ n) (f : S.integralPowerSeries), jt n f = (L.j n hn f : S.Ainf)
  levelRestriction_unit : ∀ n, L.n0 ≤ n → ∀ a ∈ S.lat 0, jt n (ua a) = S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1
  levelRestriction_leafCoord : ∀ n, L.n0 ≤ n →
    jt n sF = S.mono 0 (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0)
  levelRestriction_transverseCoord : ∀ n, L.n0 ≤ n → ∀ l,
    jt n (uF l) = S.mono 0 (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X (Fin.succ l))
  levelRestriction_mulP : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n),
    jt (n + 1) (MvPowerSeries.subst L.pp f) = jt n f
  levelRestriction_norm : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n),
    S.snorm (jt n f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => rho n) f
  jt_act : ∀ n, L.n0 ≤ n → ∀ (σ : G), ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n),
    L.actA σ (jt n f) = jt n (act σ f)
  dA : ℕ → S.Ainf →+ S.Ainf
  levelDeriv_monomial : ∀ n a (f : S.PS), dA n (S.mono a f) =
    S.mono a (MvPowerSeries.C ((p : Cp) ^ n) *
      (MvPowerSeries.C (S.be a) * f + MvPowerSeries.pderiv (R := Cp) 0 f))
  levelRestriction_leafDeriv : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n), jt n (ds f) = dA n (jt n f)
  rk : ℕ → ℝ
  rk_mem : ∀ n, rk n ∈ admissibleNormRadii Cp p
  rk_tend : Filter.Tendsto rk Filter.atTop (nhds 1)
  k : ℕ → S.Ainf → MvPowerSeries (Fin S.g) Cp
  k_mem : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, k n x ∈ tateAlgebraEqualRadius Cp S.g (rk n)
  k_add : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, k n (x + y) = k n x + k n y
  k_mul : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, k n (x * y) = k n x * k n y
  k_norm : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, polyradiusGaussNorm (fun _ : Fin S.g => rk n) (k n x) ≤ S.snorm x
  k_levelRestriction : ∀ n, L.n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n), k n (jt n f) = f
  k_levelDeriv : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, k n (dA n x) = ds (k n x)
  k_inj : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, k n x = 0 → x = 0
  k_succ_eq_subst_mulP : ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, k (n + 1) x = MvPowerSeries.subst L.pp (k n x)

structure leafBundle (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) where
  H : Subgroup G
  H_open : IsOpen (H : Set G)
  B : polydiscConnectionBundle p Cp S.g (fun (σ : H) f => Y.act σ f) Y.ds
  v_eq : ∀ σ : H, B.v σ = S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  la0 : ℝ
  bound : connectionSplittingBound B la0

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def subbundleSections (N : leafBundle S L Y) (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (r : ℝ) : Set (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) :=
  {w | w ∈ idempotentBundleSections (N.B.e r) r ∧ E.mulVec w = w}

def subbundleTowerSections (N : leafBundle S L Y) (n : ℕ)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Set (Fin N.B.n → S.Ainf) :=
  {v | (∀ i, v i ∈ S.A n ⊤) ∧ (E.map (Y.jt n)).mulVec v = v}

def vectorSpectralNorm (S : W4Base p Cp G) {k : ℕ} (v : Fin k → S.Ainf) : ℝ := ⨆ i, S.snorm (v i)

def polynomialOperatorApply (S : W4Base p Cp G) {k : ℕ} (P : Polynomial Cp) (T : (Fin k → S.Ainf) → (Fin k → S.Ainf))
    (v : Fin k → S.Ainf) : Fin k → S.Ainf :=
  P.sum fun j a => S.mono 0 (MvPowerSeries.C a) • T^[j] v

def uIdealMulModule (S : W4Base p Cp G) {k : ℕ} (M : Set (Fin k → S.Ainf)) : Set (Fin k → S.Ainf) :=
  {v | ∃ m : Fin S.e → Fin k → S.Ainf, (∀ l, m l ∈ M) ∧
    v = ∑ l, S.mono 0 (MvPowerSeries.X (Fin.succ l)) • m l}

def leafDecompositionConnectionProperty (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
  ∃ naA : (Fin N.B.n → S.Ainf) →+ (Fin N.B.n → S.Ainf),
    (∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA v ∈ subbundleTowerSections N n (N.B.e (Y.rho n))) ∧
    (∀ c ∈ S.A n ⊤, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA (c • v) = Y.dA n c • v + c • naA v) ∧
    (∀ w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n),
      naA (fun i => Y.jt n (w i)) = fun i => Y.jt n (N.B.na w i)) ∧
    (∀ x ∈ XX, ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial Cp, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
      vectorSpectralNorm S (((E x (Y.rho n)).map (Y.jt n)).mulVec v - polynomialOperatorApply S P naA v) ≤
        ε * vectorSpectralNorm S v) ∧
    (∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ φ : S.Ainf → Cp,
      (∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b) →
      (∀ c : Cp, φ (S.mono 0 (MvPowerSeries.C c)) = c) →
      (∀ f ∈ S.PolydiscTateAlgebra ⊤, MvPowerSeries.constantCoeff f = 0 → φ (S.mono 0 f) = 0) →
      (∀ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        naA v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) →
        (∀ i, φ (v i) = 0) → v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n)))) ∧
      (∀ v₀ ∈ subbundleTowerSections N n (E x (Y.rho n)), ∃ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        naA v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) ∧
        ∀ i, φ (v i) = φ (v₀ i)))

def leafBundleDecomposes (N : leafBundle S L Y) : Prop :=
  ∃ XX : Finset Cp, (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) ∧
  ∃ E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
  ∃ mx : Cp → ℕ, (∀ x ∈ XX, 0 < mx x) ∧ ∑ x ∈ XX, mx x = N.B.m ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ XX,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ E x r * E x r = E x r ∧
      N.B.e r * E x r = E x r ∧ E x r * N.B.e r = E x r ∧
      (∀ y ∈ XX, y ≠ x → E x r * E y r = 0) ∧
      (E x r).trace = (mx x : MvPowerSeries (Fin S.g) Cp) ∧
      (∀ w ∈ subbundleSections N (E x r) r, N.B.na w ∈ subbundleSections N (E x r) r)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ XX,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ XX, E x r = N.B.e r) ∧
    (∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ r ∈ admissibleNormRadii Cp p,
      ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
        (∀ j, ws j ∈ subbundleSections N (E x r) r ∧
          N.B.na (ws j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • ws j) ∧
        ∀ w ∈ subbundleSections N (E x r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
          (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • ws j) ∧
    (∀ σ : N.H, ∀ x ∈ XX, ∃ x' ∈ XX, chiTwistedAction S σ x - x' ∈ leafClassLattice S ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (E x r) r,
        N.B.ρ σ w ∈ subbundleSections N (E x' r) r) ∧
    leafDecompositionConnectionProperty N XX E

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
