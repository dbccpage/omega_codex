import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesesAndModel
noncomputable section
namespace MaassForm.ExplicitHypotheses
section model
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison
structure Model where
  W : AutomorphicData
  D : AutomorphicComparison.AutomorphicDictionary W
  W9 : ∀ m : ℕ, m.Prime → m ≠ 2 → AutomorphyLiftingStatement.World m
  J : ℕ → ℕ
  Q : ℕ → ℕ → ℕ
  C9 : ∀ (m : ℕ) (h : m.Prime) (h2 : m ≠ 2), GaloisComparison.SelfDualFormsDictionary (W9 m h h2) W
section A
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀)
structure CitedTransferHypotheses : Prop where
  ab : SymplecticTransfer.InputsAB G.ψ G.m
  ext : SymplecticTransfer.InputsExt K.K {v₀} n
  lb : SymplecticTransfer.LBasic G.ψ G.m G.σ0 G.ℒ
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
  xi : XiLow n
  alg : SymplecticTransfer.InHowe n ∧ SymplecticTransfer.InSchurBd n ∧ SymplecticTransfer.InSchurDual n
  ck : SymplecticTransfer.GenericExponentBound G.ψ G.m G.σ0 ∧ SymplecticTransfer.CasselmanShalikaSp G.ψ G.m G.σ0 G.ℒ
  loc : ∀ v : SymplecticTransfer.Pf K.K {v₀}, SymplecticTransfer.IwasawaDecompositionMeasure n v.1 ∧ SymplecticTransfer.LeviBruhatDecomposition v.1 n ∧ SymplecticTransfer.CasselmanCriterionGL v.1 ∧ SymplecticTransfer.CasselmanCriterionLevi v.1 n ∧
    SymplecticTransfer.GindikinKarpelevichConvergence v.1 n ∧ SymplecticTransfer.InvariantIntegralParabolic v.1 n ∧ SymplecticTransfer.InSep n v.1 ∧ SymplecticTransfer.InGen n (G.ψ.loc v) ∧
    SymplecticTransfer.InSupp n (G.ψ.loc v) ∧ SymplecticTransfer.KirillovRestrictionOnto n (G.ψ.loc v) ∧ ∀ 𝔣 : SymplecticTransfer.Fam n v.1, SymplecticTransfer.InAdm 𝔣 ∧
      SymplecticTransfer.KirillovModelInduced 𝔣 (G.ψ.loc v) ∧ SymplecticTransfer.CasselmanShalikaGL 𝔣 (G.ψ.loc v) ∧ SymplecticTransfer.SunFourierJacobiUniqueness (G.M v) 𝔣
  eps : SymplecticTransfer.IsEps G.C G.M G.ε
  gam : SymplecticTransfer.InGamMul G.ψ G.m G.σ0 G.ℒ
  gl : SymplecticTransfer.InSpecL G.l ∧ SymplecticTransfer.InFourier G.ψ G.l ∧ SymplecticTransfer.FlathUniquenessGL G.ψ G.l ∧ SymplecticTransfer.InBddL G.l
  rs : SymplecticTransfer.RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l
  meas : SymplecticTransfer.PeterWeylDensity ∧ SymplecticTransfer.InProdHaar ∧
    ∃ ν E, SymplecticTransfer.IsQ (SymplecticTransfer.ΓG {v₀} n) (SymplecticTransfer.adelicUnipotentRadicalSp (F := K.K) {v₀} (SymplecticTransfer.maximalParabolicWeight n n)) ν E
structure ArguedTransferHypotheses : Prop where
  jac : ∀ (v : SymplecticTransfer.Pf K.K {v₀}) (𝔣 : SymplecticTransfer.Fam n v.1), SymplecticTransfer.InJac 𝔣 (G.ψ.loc v)
  bern : ∀ v : SymplecticTransfer.Pf K.K {v₀}, SymplecticTransfer.InBern n v.1
  whR : SymplecticTransfer.WhittakerUniquenessSemilocal G.ψ G.m G.σ0
  eis : SymplecticTransfer.InEis G.ψ G.M G.C G.l G.ε
end A
end model

section nine
open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison
variable {m : ℕ} (W : AutomorphyLiftingStatement.World m)
structure CitedLocalFacts : Prop where
  stable_potentiallyDiagonalisable : Stable W.pd
  stable_cris : Stable W.cris
  stable_eta : Stable W.eta
  stable_special₂ : Stable W.sp
  fontaineLaffaille_potDiagonalisable : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    UnramAt P (W.fld π) → W.unr π P → W.wt π + 2 ≤ l → W.pd l (W.fld π) P (W.r π l ι)
  ord_lift : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → loc k P ≤ Gal (cyc l) → ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, red ρ g = 1) ∧ W.pd l k P ρ ∧ W.cris l k P ρ ∧ W.eta l k P ρ
  simB_eq : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', (l : Zb) ∈ P → W.simB l k P ρ ρ' →
    (W.pd l k P ρ' → W.pd l k P ρ) ∧ (W.cris l k P ρ' → W.cris l k P ρ) ∧
      (W.eta l k P ρ' → W.eta l k P ρ)
  typeAt_of_connects : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' q t θ, P.IsMaximal → (l : Zb) ∉ P →
    t.Prime → orderOf (q : ZMod t) = m → Tame P t θ → Dec P ≤ Gal k → W.simB l k P ρ ρ' →
    TypeAt k P ρ' q θ → TypeAt k P ρ q θ
  ss : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (V : Submodule (Ql l) (Fin m → Ql l)),
    (∀ g ∈ Gal (W.fld π), ∀ v ∈ V, (gen (W.r π l ι) g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Ql l) (Fin m → Ql l),
      (∀ g ∈ Gal (W.fld π), ∀ v ∈ V', (gen (W.r π l ι) g).val *ᵥ v ∈ V') ∧ IsCompl V V'
  special_regular : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → W.sp l k P ρ → ∃ σ ∈ Ine P ⊓ Gal k,
      IsNilpotent ((gen ρ σ).val - 1) ∧ ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0
  sp_of : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ →
    (∀ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1)) →
    (∃ σ ∈ Ine P ⊓ Gal k, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0) → W.sp l k P ρ
  pure : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (P : Ideal Zb) φ,
    P.IsMaximal → (l : Zb) ∉ P → IsFrob (F ⊔ E₀) P φ →
    ∃ (N : Matrix (Fin m) (Fin m) (Ql l)) (t : G → Ql l) (w : ℝ), IsNilpotent N ∧
      (∀ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), ∃ (g : Matrix (Fin m) (Fin m) (Ql l)) (n : ℕ), 0 < n ∧ g ^ n = 1 ∧
        Commute g N ∧ (gen (W.r π l ι) σ).val = g * IsNilpotent.exp (t σ • N)) ∧
      (∃ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), t σ ≠ 0) ∧
      N * (gen (W.r π l ι) φ⁻¹).val = (qq (F ⊔ E₀) P : Ql l) • ((gen (W.r π l ι) φ⁻¹).val * N) ∧
      ResidualImage.IsPure (qq (F ⊔ E₀) P) (Matrix.toLin' ((gen (W.r π l ι) φ⁻¹).val.map ι))
        (Matrix.toLin' (N.map ι)) w
structure CitedGlobalFacts : Prop where
  bc222 : ∀ (F F' E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)), TR F → TR F' → ImaginaryQuadratic E₀ →
    SolStep F F' → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (W.Auto F E₀ l ι R ↔ W.Auto F' E₀ l ι R)
  big421 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, W.RC F E₀ π →
    2 * (m + 1) < l → NoZeta l (F ⊔ E₀) → Adm F E₀ R →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      W.pd l (F ⊔ E₀) P R ∧ W.unr π P ∧ W.pd l (F ⊔ E₀) P (W.r π l ι)) →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
    W.Auto F E₀ l ι R
  lev : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι π (T : Finset (Ideal Zb))
    (ρ : Ideal Zb → Rep m (Ol l)), W.RC F E₀ π →
    (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀) → 2 * (m + 1) < l →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₀) → NoZeta l (F ⊔ E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.pd l (F ⊔ E₀) P (W.r π l ι)) →
    Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) →
    (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F E₀) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ W.unr π P) → ∃ P' ∈ T, Same F P' P) →
    (∀ P ∈ T, IsRep (loc (F ⊔ E₀) P) (ρ P) ∧
      Iso (loc (F ⊔ E₀) P) (red (ρ P)) (red (W.r π l ι)) ∧
      ((l : Zb) ∈ P → W.pd l (F ⊔ E₀) P (ρ P))) →
    ∃ π', W.RC F E₀ π' ∧ Iso (Gal (F ⊔ E₀)) (red (W.r π' l ι)) (red (W.r π l ι)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) → W.unr π' P) ∧
      ∀ P ∈ T, W.simB l (F ⊔ E₀) P (W.r π' l ι) (ρ P)
  same_l : ∀ F E₀ π (l : ℕ) [Fact l.Prime] ι P P', W.RC F E₀ π → Same F P P' →
    (W.pd l (F ⊔ E₀) P (W.r π l ι) → W.pd l (F ⊔ E₀) P' (W.r π l ι)) ∧
    (W.eta l (F ⊔ E₀) P (W.r π l ι) → W.eta l (F ⊔ E₀) P' (W.r π l ι))
  sp_st : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
    W.sp l (W.fld π) P (W.r π l ι) → W.st π P
  den : ∀ F E₀ π (N : Fld), W.RC F E₀ π → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    (∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, l ∉ B → Irr (Gal N) (gen (W.r π l ι))) →
    ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] ι, l ∈ 𝓛 → Irr (Gal N ⊓ Gal (cyc l)) (red (W.r π l ι))
  ac_up : ∀ F E₀ τ, TR F → ImaginaryQuadratic E₀ → W.fld τ = F → τ ≠ W.tw E₀ τ →
    ∃ π, W.fld π = F ⊔ E₀ ∧ W.bc τ π ∧ W.cj π = π
  ac_down : ∀ F E₀ π, TR F → ImaginaryQuadratic E₀ → W.fld π = F ⊔ E₀ → W.cj π = π → ∃ τ, W.fld τ = F ∧ W.bc τ π
  ac_fibre : ∀ F E₀ τ τ' π, TR F → ImaginaryQuadratic E₀ → W.fld π = F ⊔ E₀ → W.fld τ = F → W.fld τ' = F →
    W.bc τ π → W.bc τ' π → τ' = τ ∨ τ' = W.tw E₀ τ
  baseChange_dual₂ : ∀ τ π, W.bc τ π → W.bc (W.dual τ) (W.dual π)
  baseChange_unique₃ : ∀ τ π π', W.bc τ π → W.bc τ π' → W.fld π = W.fld π' → π = π'
  fld_dual : ∀ τ, W.fld (W.dual τ) = W.fld τ
  baseChange_galoisRep : ∀ F E₀ τ π, W.SD F τ → W.RC F E₀ π → W.bc τ π → ∀ (l : ℕ) [Fact l.Prime] ι,
    Iso (Gal (F ⊔ E₀)) (gen (W.r τ l ι)) (gen (W.r π l ι))
  ω_dual : ∀ τ φ, W.ω (W.dual τ) φ = (W.ω τ φ)⁻¹
  ω_tw : ∀ F E₀ τ φ, TR F → ImaginaryQuadratic E₀ → W.fld τ = F →
    W.ω (W.tw E₀ τ) φ (-1) = (-1) ^ m * W.ω τ φ (-1)
  tw_sd : ∀ F E₀ τ, W.SD F τ → ImaginaryQuadratic E₀ → W.SD F (W.tw E₀ τ) ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
    ∃ X : GL (Fin m) (Ql l), ∀ g ∈ Gal F,
      (g ∈ Gal E₀ → gen (W.r (W.tw E₀ τ) l ι) g = X * gen (W.r τ l ι) g * X⁻¹) ∧
      (g ∉ Gal E₀ → gen (W.r (W.tw E₀ τ) l ι) g = -(X * gen (W.r τ l ι) g * X⁻¹))
  smo : ∀ F E₀ π (l : ℕ) [Fact l.Prime] ι, W.RC F E₀ π → ∀ s ∈ Gal F, s ∉ Gal E₀ →
    Iso (Gal (F ⊔ E₀)) (gen (W.r π l ι)) (fun g => gen (W.r π l ι) (s * g * s⁻¹)) → W.cj π = π
structure CitedGaloisHypotheses : Prop where
  compat : W.GaloisRepCompatibility
  loc : CitedLocalFacts W
  printed : CitedGlobalFacts W
structure ArguedGaloisHypotheses (J : ℕ) (Q : ℕ → ℕ) : Prop where
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  prop73 : ∀ (q : ℕ) [Fact q.Prime] (t : ℕ) (k : Fld) (P : Ideal Zb) ρ ρ' θ, t.Prime → t ≡ 1 [MOD m] →
    Q t < q → orderOf (q : ZMod t) = m → P.IsMaximal → (q : Zb) ∈ P → FiniteDimensional ℚ k →
    Dec P ≤ Gal k → Tame P t θ → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.pct q k P ρ q θ → W.pct q k P ρ' q θ → W.sim q k P ρ ρ'
  sim_unr : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ', k ≤ k' → FiniteDimensional ℚ k' →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → Unram k' P (gen ρ) → Unram k' P (gen ρ') → W.sim l k P ρ ρ'
  connects_of_fontaineLaffaille : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∈ P → UnramAt P k → m + 1 ≤ l → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.cris l k P ρ → W.cris l k P ρ' → W.eta l k P ρ →
    W.eta l k P ρ' → W.sim l k P ρ ρ'
  sim_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ' ρ'', k ≤ k' →
    FiniteDimensional ℚ k' → Iso (loc k' P) ρ' ρ'' → W.sim l k P ρ ρ' → W.sim l k' P ρ ρ''
  steinbergDeformation : SteinbergDeformationData W
  sim_down : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ', k ≤ k' →
    FiniteDimensional ℚ k' → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.sim l k' P ρ ρ' → W.sim l k P ρ ρ'
  geom72 : TrivialResidualLiftGeometry W
  seed : ∀ (F E₀ N : Fld), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
      W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
      (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
        Irr (Gal N') (gen (W.r π₀ l ι))) ∧
      ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
  ind : IndLift m
  p92 : ResidualImageStructure W J
  p63 : W.UnitaryHeckeAlgebraExists
  lift : W.AutomorphyLiftingAllPrimes ∨ ∃ pcr, W.Odd pcr
end nine

open SymmetricPowerDeduction in
structure CitedHypotheses (X : Model) : Prop where
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  A : ∀ K n lam v₀ h1 h2 h3, CitedTransferHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m h h2, CitedGaloisHypotheses (X.W9 m h h2)

structure AssumedArguments (X : Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  A : ∀ K n lam v₀ h1 h2 h3, ArguedTransferHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m h h2, ArguedGaloisHypotheses (X.W9 m h h2) (X.J m) (X.Q m)

def SelbergRamanujanOfMaassDictionary : Prop := ∀ X : Model, CitedHypotheses X → AssumedArguments X → MaassDictionary X.W →
  Selberg ∧ Ramanujan
end MaassForm.ExplicitHypotheses
