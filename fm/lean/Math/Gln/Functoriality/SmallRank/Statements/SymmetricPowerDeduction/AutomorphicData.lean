import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.LocalParameters
open NumberField IsDedekindDomain Filter Topology
namespace SymmetricPowerDeduction
open Loc

structure AutomorphicData where
  loc : ∀ K : TotallyRealSubfield, Pl K → Loc
  re : ∀ {K : TotallyRealSubfield} (v : TotallyRealFieldInfinitePlace K), (loc K (.inr v)).Irr ≃ RI
  res : ∀ {F K : TotallyRealSubfield}, F ≤ K → ∀ v w, (loc F v).Irr → Multiset (loc K w).Irr
  ind : ∀ {F K : TotallyRealSubfield}, F ≤ K → ∀ v w, (loc K w).Irr → Multiset (loc F v).Irr
  lam : ∀ {F K : TotallyRealSubfield}, F ≤ K → Pl K → ℂ
  Cusp : TotallyRealSubfield → Type
  rank : ∀ {K}, Cusp K → ℕ
  par : ∀ {K}, Cusp K → ∀ v, (loc K v).Par
  one : ∀ K, Cusp K
  dual : ∀ {K}, Cusp K → Cusp K
  tw : ∀ {K}, Cusp K → Cusp K → Cusp K
  T : ∀ (K : TotallyRealSubfield) (n : ℕ), (TotallyRealFieldInfinitePlace K → Fin n → ℕ) → TotallyRealFieldFinitePlace K → Set (Cusp K)
  gal : ∀ (ι : PrimeWithPadicComplexIso) {K}, Cusp K → MatrixGaloisRep ι K
  WD : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → ∀ v : TotallyRealFieldFinitePlace K, (loc K (.inl v)).Par
  IsHT : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → Prop
  HT : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → TotallyRealFieldInfinitePlace K → Multiset ℤ
  WCS : ∀ {K}, (∀ ι : PrimeWithPadicComplexIso, MatrixGaloisRep ι K) → Prop
  art : ∀ {K}, (GG K →* ℂˣ) → Cusp K

namespace AutomorphicData
variable (W : AutomorphicData) {F K : TotallyRealSubfield}
abbrev Fam (K : TotallyRealSubfield) : Type := ∀ v : Pl K, (W.loc K v).Par
abbrev IsobaricSumRealShifts (K : TotallyRealSubfield) : Type := Multiset (W.Cusp K × ℝ)
variable {W}
def restrictParameter (h : F ≤ K) (v w) (φ : (W.loc F v).Par) : (W.loc K w).Par :=
  φ.bind fun a => (W.res h v w a.1).map fun c => (c, a.2)
def induceParameter (h : F ≤ K) (v w) (φ : (W.loc K w).Par) : (W.loc F v).Par :=
  φ.bind fun a => (W.ind h v w a.1).map fun c => (c, a.2)
noncomputable def RestrictFamily (h : F ≤ K) (φ : W.Fam F) : W.Fam K :=
  fun w => restrictParameter h (below h w) w (φ (below h w))
noncomputable def InduceFamily (h : F ≤ K) (φ : W.Fam K) : W.Fam F :=
  fun v => ∑ w ∈ above h v, induceParameter h v w (φ w)
def tensorFamily₂ (φ ψ : W.Fam K) : W.Fam K := fun v => tenP (φ v) (ψ v)
def dualFamily₂ (φ : W.Fam K) : W.Fam K := fun v => dualP (φ v)
def shiftFamily (x : ℝ) (φ : W.Fam K) : W.Fam K := fun v => shift x (φ v)
def isobaricParameter (S : W.IsobaricSumRealShifts K) : W.Fam K := fun v => S.bind fun p => shift p.2 (W.par p.1 v)
def isobaricRank (S : W.IsobaricSumRealShifts K) : ℕ := (S.map fun p => W.rank p.1).sum
def Unitary (S : W.IsobaricSumRealShifts K) : Prop := ∀ p ∈ S, p.2 = 0
def reP (φ : W.Fam K) (v : TotallyRealFieldInfinitePlace K) : Multiset (RI × ℝ) := (φ (.inr v)).map fun a => (W.re v a.1, a.2)
noncomputable def realPlaceExponents (φ : W.Fam K) (v : TotallyRealFieldInfinitePlace K) : Multiset ℂ := DirichletSeriesPositivity.holomorphicExponents (toRealWeilRep (reP φ v))
def Datum (n : ℕ) (b : ℝ) (φ : W.Fam K) : Prop := (∀ v, parameterDim (φ v) = n) ∧
  (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl v))) ∧ ∀ v, ∀ a ∈ φ v, |a.2| ≤ b
noncomputable def tr (φ : W.Fam K) (v : TotallyRealFieldFinitePlace K) (k : ℕ) : ℂ := DirichletSeriesPositivity.trPow (sat (φ (.inl v))) k

abbrev Out (S : Finset (Pl K)) : Type := {v : TotallyRealFieldFinitePlace K // Sum.inl v ∉ S}
noncomputable def term (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (Pl K)) (s : ℂ) (x : Out S × ℕ) : ℂ :=
  c x.1.1 (x.2 + 1) * (qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
def HasPartialEulerProduct (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (Pl K)) (s z : ℂ) : Prop :=
  ∃ y, HasSum (term c S s) y ∧ z = Complex.exp y
def IsLam (φ : W.Fam K) (P f : ℂ → ℂ) : Prop := ∀ᶠ S : Finset (Pl K) in atTop, ∃ x₀ : ℝ,
  ∀ s : ℂ, x₀ < s.re → ∃ z, HasPartialEulerProduct (tr φ) S s z ∧ f s * ∏ v ∈ S, ParameterLFactorInv (φ v) s = P s * z
def IsEps (φ : W.Fam K) (e : ℂ → ℂ) : Prop :=
  ∀ᶠ S : Finset (Pl K) in atTop, ∀ s, e s = ∏ v ∈ S, parameterEpsilon (φ v) s
def Nice (φ : W.Fam K) : Prop := ∃ f g e : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
  IsLam φ 1 f ∧ IsLam (dualFamily₂ φ) 1 g ∧ IsEps φ e ∧ (∀ s, f s = e s * g (1 - s)) ∧
  ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C
def HasMeromorphicFunctionalEq (φ : W.Fam K) : Prop := ∃ f g e P Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
  Differentiable ℂ P ∧ Differentiable ℂ Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ IsLam φ P f ∧ IsLam (dualFamily₂ φ) Q g ∧
  IsEps φ e ∧ ∀ s, f s * Q (1 - s) = e s * P s * g (1 - s)
def Ord (φ : W.Fam K) (d : ℕ) : Prop := ∀ᶠ S : Finset (Pl K) in atTop, ∃ (L : ℝ → ℂ) (c : ℂ),
  c ≠ 0 ∧ (∀ s : ℝ, 1 < s → HasPartialEulerProduct (tr φ) S s (L s)) ∧
  Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ d * L s) (𝓝[>] 1) (𝓝 c)

def IsTemperedAt (ρ : W.Cusp K) (v : Pl K) : Prop := IsTemperedParameter₂ (W.par ρ v)
def TemperedAlmostEverywhere (ρ : W.Cusp K) : Prop := ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, IsTemperedAt ρ (.inl v)
def IsRegularAlgebraicOddRank (τ : W.Cusp K) : Prop := ∀ v, ∃ M : Multiset ℤ, M.Nodup ∧ realPlaceExponents (W.par τ) v = M.map (↑)
def SD (τ : W.Cusp K) : Prop := W.dual τ = τ
def HasTrivialCentralCharacter (τ : W.Cusp K) : Prop := ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, (sat (W.par τ (.inl v))).prod = 1
def IsSupercuspidalAt₃ (τ : W.Cusp K) (u : TotallyRealFieldFinitePlace K) : Prop :=
  ∃ a, W.par τ (.inl u) = {(a, 0)} ∧ (W.loc K (.inl u)).len a = 1
def InRegularSelfDualClass (m : ℕ) (τ : W.Cusp K) : Prop :=
  W.rank τ = m ∧ IsRegularAlgebraicOddRank τ ∧ SD τ ∧ HasTrivialCentralCharacter τ ∧ ∃ u, Dv u 2 ∧ IsSupercuspidalAt₃ τ u
def Aut {ι : PrimeWithPadicComplexIso} (r : MatrixGaloisRep ι K) : Prop :=
  ∃ ρ : W.Cusp K, Odd (W.rank ρ) ∧ IsRegularAlgebraicOddRank ρ ∧ SD ρ ∧ (W.gal ι ρ).Iso r
def WeaklyMatchesAtPlace (φ : W.Fam K) (S : W.IsobaricSumRealShifts K) (v : TotallyRealFieldFinitePlace K) : Prop :=
  sup (isobaricParameter S (.inl v)) = sup (φ (.inl v)) ∧ (Unr (φ (.inl v)) → isobaricParameter S (.inl v) = φ (.inl v)) ∧
  (Unitary S → isobaricParameter S (.inl v) = φ (.inl v))
end AutomorphicData

def Spread {n : ℕ} (L : ℕ) (lam : Fin n → ℕ) : Prop := StrictAnti lam ∧ (∀ i, 0 < lam i) ∧
  ∀ ε : Fin n → ℤ, (∀ i, ε i = 0 ∨ ε i = 1 ∨ ε i = -1) → ε ≠ 0 → (L : ℤ) ≤ |∑ i, ε i * lam i|
noncomputable def symmetricWeights {n : ℕ} (lam : Fin n → ℕ) : Multiset ℂ :=
  0 ::ₘ (Finset.univ.val.map (fun i => (lam i : ℂ)) + Finset.univ.val.map fun i => -(lam i : ℂ))
open Classical in
def NoPair (t : Multiset ℂ) : Prop :=
  (∀ α ∈ t, α * α ≠ 1) ∧ ∀ α ∈ t, ∀ β ∈ t.erase α, α * β ≠ 1

end SymmetricPowerDeduction
