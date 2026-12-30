import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory

abbrev IrrF (x : Pt) : Type := BoundedIrreducibleWeilCharacter x.k x.P × ℕ
def seg (x : Pt) (j : ℕ) (s : ℂ) : G → ℂ := ∑ i ∈ Finset.range (j + 1), nrm x.k x.P (s + (j : ℂ) / 2 - i)
def indecomposableEpsilon (x : Pt) (ψ : AddChar x.K Circle) (a : IrrF x) (s : ℂ) : ℂ :=
  deligneEpsilon x ψ (sd x ψ) (a.1.1 * seg x a.2 s) * if IsUnramifiedIrreducible a.1 then
    ∏ i ∈ Finset.range a.2, -(a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2 - (i + 1 : ℕ)))) else 1
def locOf (x : Pt) : SymmetricPowerDeduction.Loc where
  Irr := IrrF x
  dim a := ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
  one := (trivialIrreducibleWeilCharacter x.k x.P, 0)
  dual a := (mk0 x.k x.P fun g => a.1.1 g⁻¹, a.2)
  ten a b := (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind fun c =>
    (Multiset.range (min a.2 b.2 + 1)).map fun i => (c, a.2 + b.2 - 2 * i)
  cu a := (a.1, 0)
  len a := a.2 + 1
  unr a := a.2 = 0 ∧ IsUnramifiedIrreducible a.1
  ev a := a.1.1 (Phi x.k x.P)
  q := x.q
  Linv a s := if IsUnramifiedIrreducible a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1
  eps := indecomposableEpsilon x (psi x)
abbrev Par (x : Pt) : Type := (locOf x).Par
def parameterOfCharacter (x : Pt) (θ : G → ℂ) : Par x := (dec x.k x.P θ).map fun c => ((c.1, 0), c.2)
def parameterOfQuasicharacter (x : Pt) (χ : x.Kˣ →* ℂˣ) : Par x := parameterOfCharacter x (chQ x χ)
def chP (x : Pt) (φ : Par x) : G → ℂ := (φ.map fun a => a.1.1.1 * seg x a.1.2 a.2).sum
def epsPsi (x : Pt) (ψ : AddChar x.K Circle) (φ : Par x) (s : ℂ) : ℂ :=
  (φ.map fun a => indecomposableEpsilon x ψ a.1 (s + a.2)).prod
def wdPar (x : Pt) {l n : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)) : Par x :=
  ((wd x.k x.P r).map ι.toRingHom).par
def restrictIndecomposable (x y : Pt) (s : G) (a : IrrF x) : Multiset (IrrF y) :=
  (boundedConstituents y.k y.P (restrictConjCharacter y.W s a.1.1)).map fun c => (c, a.2)
def induceIndecomposable (x y : Pt) (s : G) (a : IrrF y) : Multiset (IrrF x) :=
  (boundedConstituents x.k x.P (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W a.1.1))).map fun c => (c, a.2)
def mv (x y : Pt) : G := Classical.epsilon fun s => s ∈ Gal x.k ∧ y.P = s • x.P
def localLambdaFactor (x y : Pt) : ℂ :=
  standardEpsilon x (restrictConjCharacter x.W (mv x y)⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / standardEpsilon y (triv y.W)

def realEpsilon : SymmetricPowerDeduction.RI → ℂ → ℂ
  | .inl a, _ => Complex.I ^ a.1.toNat
  | .inr a, _ => Complex.I ^ ((a.1 : ℕ) + 1)
def locR : SymmetricPowerDeduction.Loc where
  Irr := SymmetricPowerDeduction.RI
  dim := SymmetricPowerDeduction.RI.dim
  one := .inl (false, 0)
  dual := SymmetricPowerDeduction.RI.dual
  ten := SymmetricPowerDeduction.RI.realWeilTensorDecomposition
  cu a := a
  len _ := 1
  unr _ := False
  ev _ := 0
  q := 0
  Linv := SymmetricPowerDeduction.RI.RealWeilLFactorInv
  eps := realEpsilon

theorem exists_over (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal := by
  have := v.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 k) Zb)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  exact ⟨P, h1, h2⟩
def ptV (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) : Pt :=
  ⟨k, inferInstance, v, (exists_over k v).choose, (exists_over k v).choose_spec.1,
    (exists_over k v).choose_spec.2⟩
def ptP (k : Fld) (fd : FiniteDimensional ℚ k) (P : Ideal Zb) (hP : P.IsMaximal) : Pt :=
  haveI : NumberField k := { to_finiteDimensional := fd }
  haveI : (P.under (𝓞 k)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  ⟨k, fd, ⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, P, hP, rfl⟩

open SymmetricPowerDeduction
abbrev pt (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) : Pt := ptV K.K v
def loc (K : TotallyRealSubfield) : SymmetricPowerDeduction.Pl K → Loc
  | .inl v => locOf (pt K v)
  | .inr _ => locR
def res (F K : TotallyRealSubfield) : ∀ v w, (loc F v).Irr → Multiset (loc K w).Irr
  | .inl v, .inl w => restrictIndecomposable (pt F v) (pt K w) (mv (pt F v) (pt K w))
  | .inr _, .inr _ => fun a => {a}
  | .inl _, .inr _ => fun _ => 0
  | .inr _, .inl _ => fun _ => 0
def ind (F K : TotallyRealSubfield) : ∀ v w, (loc K w).Irr → Multiset (loc F v).Irr
  | .inl v, .inl w => induceIndecomposable (pt F v) (pt K w) (mv (pt F v) (pt K w))
  | .inr _, .inr _ => fun a => {a}
  | .inl _, .inr _ => fun _ => 0
  | .inr _, .inl _ => fun _ => 0
def lam {F K : TotallyRealSubfield} (h : F ≤ K) : SymmetricPowerDeduction.Pl K → ℂ
  | .inl w => localLambdaFactor (pt F (finitePlaceBelow h w)) (pt K w)
  | .inr _ => 1
structure Rest where
  Cusp : TotallyRealSubfield → Type
  rank : ∀ {K}, Cusp K → ℕ
  par : ∀ {K}, Cusp K → ∀ v, (loc K v).Par
  one : ∀ K, Cusp K
  dual : ∀ {K}, Cusp K → Cusp K
  tw : ∀ {K}, Cusp K → Cusp K → Cusp K
  T : ∀ (K : TotallyRealSubfield) (n : ℕ), (TotallyRealFieldInfinitePlace K → Fin n → ℕ) → TotallyRealFieldFinitePlace K → Set (Cusp K)
  gal : ∀ (ι : PrimeWithPadicComplexIso) {K}, Cusp K → MatrixGaloisRep ι K
  IsHT : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → Prop
  HT : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → TotallyRealFieldInfinitePlace K → Multiset ℤ
  WCS : ∀ {K}, (∀ ι : PrimeWithPadicComplexIso, MatrixGaloisRep ι K) → Prop
  art : ∀ {K}, (GG K →* ℂˣ) → Cusp K
def world (R : Rest) : AutomorphicData where
  loc := loc
  re _ := Equiv.refl _
  res {F K} _ := res F K
  ind {F K} _ := ind F K
  lam := lam
  WD {ι K} r v := wdPar (pt K v) ι.e (subgroupExtendByZero₃ fun g => r.ρ g)
  Cusp := R.Cusp
  rank := R.rank
  par := R.par
  one := R.one
  dual := R.dual
  tw := R.tw
  T := R.T
  gal := R.gal
  IsHT := R.IsHT
  HT := R.HT
  WCS := R.WCS
  art := R.art
def artinLocalParameters (K : TotallyRealSubfield) (θ : G → ℂ) : ∀ v, (loc K v).Par
  | .inl v => parameterOfCharacter (pt K v) (restrictConjCharacter (pt K v).W 1 θ)
  | .inr v =>
    Multiset.replicate ⌊((θ 1 + θ (Classical.epsilon (IsConjAt K.K v))) / 2).re⌋₊ (.inl (false, 0), 0) +
    Multiset.replicate ⌊((θ 1 - θ (Classical.epsilon (IsConjAt K.K v))) / 2).re⌋₊ (.inl (true, 0), 0)
def ArtinMapCompatible (R : Rest) : Prop := ∀ {K} (χ : GG K →* ℂˣ) (L : TotallyRealSubfield), TrivOn χ L →
  R.rank (R.art χ) = 1 ∧ R.par (R.art χ) = artinLocalParameters K (subgroupExtendByZero₃ fun g => (χ g : ℂ))
end WeilDeligneTheory
