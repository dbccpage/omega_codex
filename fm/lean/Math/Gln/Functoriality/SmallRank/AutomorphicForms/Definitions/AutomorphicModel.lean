import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction
section gen
variable {K : Type} [Field K] [NumberField K]
def chV (χ : Hecke K) : Submodule ℂ (GA K (Fin 1) → ℂ) := Submodule.span ℂ {fun g => (χ.χ (adelicDet g) : ℂ)}
def CharCusp : Prop := ∀ (K : Type) [Field K] [NumberField K] (χ : Hecke K), IsCusp (chV χ)
def Hecke.one (K : Type) [Field K] [NumberField K] : Hecke K := ⟨1, continuous_const, fun _ => rfl⟩
def Hecke.loc (χ : Hecke K) (v : AdelicSymplecticBasics.Pl K) : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ :=
  Classical.epsilon fun c => ∀ x, c x = χ.χ (localIdeleEmbedding₂ v x)
def IsArt {k : CharactersWithLocalConditions.Fld} [NumberField k] (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (c : Hecke k) : Prop :=
  ∀ a, c.χ a = WeilDeligneTheory.hecke k χ a
variable (K) in
def UC : Type := {p : Σ n : ℕ, Cusp K (Fin n) // 0 < p.1 ∧ p.2.Unitary}
open Classical in
def UC.or (d : UC K) {n : ℕ} (π : Cusp K (Fin n)) : UC K :=
  if h : 0 < n ∧ π.Unitary then ⟨⟨n, π⟩, h⟩ else d
variable [h : Fact CharCusp]
def Hecke.cusp (χ : Hecke K) : Cusp K (Fin 1) := ⟨chV χ, h.out K χ⟩
def UC.one (K : Type) [Field K] [NumberField K] : UC K := ⟨⟨1, (Hecke.one K).cusp⟩, one_pos, 0, rfl,
  fun φ hφ t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    simp [Hecke.one]⟩
open Classical in
def UC.tw (ρ χ : UC K) : UC K := if h : ∃ c, χ.1.2.IsChar c then ρ.or (ρ.1.2.tw h.choose) else ρ
end gen
def UC.par {K : TotallyRealSubfield} (π : UC K.K) : ∀ v, (WeilDeligneTheory.loc K v).Par
  | .inl v => π.1.2.par (WeilDeligneTheory.pt K v)
  | .inr w => π.1.2.parR ⟨w, K.tr.isReal w⟩
structure GaloisHodgeTateData where
  T : ∀ (K : TotallyRealSubfield) (n : ℕ), (TotallyRealFieldInfinitePlace K → Fin n → ℕ) → TotallyRealFieldFinitePlace K → Set (UC K.K)
  gal : ∀ (ι : PrimeWithPadicComplexIso) {K : TotallyRealSubfield}, UC K.K → MatrixGaloisRep ι K
  IsHodgeTate₂ : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → Prop
  HT : ∀ {ι : PrimeWithPadicComplexIso} {K}, MatrixGaloisRep ι K → TotallyRealFieldInfinitePlace K → Multiset ℤ
  IsWeaklyCompatible : ∀ {K}, (∀ ι : PrimeWithPadicComplexIso, MatrixGaloisRep ι K) → Prop
variable [Fact CharCusp]
open Classical in
def rest (R : GaloisHodgeTateData) : WeilDeligneTheory.Rest where
  Cusp K := UC K.K
  rank π := π.1.1
  par := UC.par
  one K := UC.one K.K
  dual π := π.or π.1.2.dual
  tw := UC.tw
  T := R.T
  gal := R.gal
  IsHT := R.IsHodgeTate₂
  HT := R.HT
  WCS := R.IsWeaklyCompatible
  art {K} χ := if h : ∃ c, IsArt (k := K.K) χ c then (UC.one K.K).or h.choose.cusp else UC.one K.K
abbrev world (R : GaloisHodgeTateData) : AutomorphicData := WeilDeligneTheory.world (rest R)
end AutomorphicRepresentationsGL
