import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.Towers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne tn CyP)

section
variable {k : Type} [Field k] [NumberField k]
def Bd (φ : Pl k → ℂ) : Prop := ∃ C, ∀ v, ‖φ v‖ ≤ C
def HasDirichletMean₂ (φ : Pl k → ℂ) (c : ℂ) : Prop := Tendsto (mean ∅ φ) (𝓝[>] 1) (𝓝 c)
def HasMeanInnerProduct (φ ψ : Pl k → ℂ) (c : ℂ) : Prop := HasDirichletMean₂ (fun v => φ v * conj (ψ v)) c
def Close (φ ψ : Pl k → ℂ) : Prop := HasMeanInnerProduct (φ - ψ) (φ - ψ) 0
def tr (α : Sys k) (v : Pl k) : ℂ := (α v).sum
def Tm (α : Sys k) : Prop := ∃ n, ∀ᶠ v in cofinite, (α v).card = n ∧ ∀ z ∈ α v, ‖z‖ = 1
def IsUnimodularCuspidalOff (S : Finset (Pl k)) (c : Sys k) : Prop := satakeSystemTheory.Cusp S c ∧ ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1
def IsWeaklyAutomorphic (γ : Sys k) : Prop := ∃ (S : Finset (Pl k)) (m : Multiset (Sys k)), (∀ c ∈ m, IsUnimodularCuspidalOff S c) ∧ ∀ v ∉ S, γ v = m.bind (· v)
def Chr (e : Pl k → ℂ) : Prop := satakeSystemTheory.Cusp ∅ (ch e)
def Free (e : Pl k → ℂ) : Prop := ∀ n : ℕ, 0 < n → ¬ ∀ᶠ v in cofinite, e v ^ n = 1
abbrev inductionToRat (α : Sys k) : Sys ℚ := WhittakerExponentBound.ind k α
def In (α : Sys k) : Prop := Tm α ∧ ∀ e, Chr e → IsWeaklyAutomorphic (inductionToRat (tw α e))
structure Ring (R : Sys k → Prop) : Prop where
  tm : ∀ α, R α → Tm α
  congr : ∀ α β, R α → α =ᶠ[cofinite] β → R β
  tn : ∀ α β, R α → R β → R (tn α β)
  cj : ∀ α, R α → R (cj α)
  tw : ∀ α e, R α → Chr e → R (tw α e)
  ind : ∀ α, R α → IsWeaklyAutomorphic (inductionToRat α)
  res : ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → R (res k γ)
  split : ∀ α, R α → ∃ (r : ℕ) (ρ : Fin r → Sys k), (∀ t, R (ρ t) ∧ HasMeanInnerProduct (tr (ρ t)) (tr (ρ t)) 1) ∧ tr α =ᶠ[cofinite] ∑ t, tr (ρ t)
variable (k)
def AllRanksTemperedAE : Prop := ∀ n, TemperedAlmostEverywhereInRank k n
structure PlaceMeanRules : Prop where
  one : HasDirichletMean₂ (fun _ : Pl k => 1) 1
  add : ∀ (φ ψ : Pl k → ℂ) c d, Bd φ → Bd ψ → HasDirichletMean₂ φ c → HasDirichletMean₂ ψ d → HasDirichletMean₂ (φ + ψ) (c + d)
  sum : ∀ (ι : Type) (s : Finset ι) (φ : ι → Pl k → ℂ) (c : ι → ℂ), (∀ i ∈ s, Bd (φ i) ∧ HasDirichletMean₂ (φ i) (c i)) → HasDirichletMean₂ (∑ i ∈ s, φ i) (∑ i ∈ s, c i)
  mul : ∀ (φ : Pl k → ℂ) c a, HasDirichletMean₂ φ c → HasDirichletMean₂ (fun v => a * φ v) (a * c)
  star : ∀ (φ : Pl k → ℂ) c, HasDirichletMean₂ φ c → HasDirichletMean₂ (fun v => conj (φ v)) (conj c)
  ae : ∀ (φ ψ : Pl k → ℂ) c, Bd φ → φ =ᶠ[cofinite] ψ → HasDirichletMean₂ φ c → HasDirichletMean₂ ψ c
  off : ∀ (S : Finset (Pl k)) (φ : Pl k → ℂ) c, Bd φ → Tendsto (mean S φ) (𝓝[>] 1) (𝓝 c) → HasDirichletMean₂ φ c
  le : ∀ (φ ψ : Pl k → ℂ) c d, Bd φ → Bd ψ → (∀ᶠ v in cofinite, (φ v).re ≤ (ψ v).re) → HasDirichletMean₂ φ c → HasDirichletMean₂ ψ d → c.re ≤ d.re
  zero : ∀ φ : Pl k → ℂ, (∀ ε > 0, ∃ ψ c, Bd ψ ∧ (∀ᶠ v in cofinite, ‖φ v‖ ≤ (ψ v).re) ∧ HasDirichletMean₂ ψ c ∧ c.re ≤ ε) → HasDirichletMean₂ φ 0
  bd : ∀ (φ : Pl k → ℂ) C, (∀ᶠ v in cofinite, ‖φ v‖ ≤ C) → Bd φ
  tm : ∀ α : Sys k, Tm α → Bd (tr α)
structure DegreeOnePlaceRules : Prop where
  deg : ∀ v : Pl k, primeDegreeK v = v.asIdeal.inertiaDeg (𝓞 ℚ) ∧ ((Ideal.absNorm v.asIdeal).Prime ↔ HasResidueDegreeOne ℚ v)
  mem : ∀ (p : Nat.Primes) (w : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → ∀ v : Pl k, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal ↔ v.under (𝓞 ℚ) = w
  fib : ∀ w : Pl ℚ, ∃ T : Finset (Pl k), T.card ≤ Module.finrank ℚ k ∧ ∀ v, v ∈ T ↔ v.under (𝓞 ℚ) = w
  evP : ∀ P : Pl ℚ → Prop, (∀ᶠ w in cofinite, P w) → ∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → P w
  up : ∀ P : Pl ℚ → Prop, (∀ᶠ w in cofinite, P w) → ∀ᶠ v : Pl k in cofinite, P (v.under (𝓞 ℚ))
  down : ∀ P : Pl k → Prop, (∀ᶠ v in cofinite, P v) → ∀ᶠ w : Pl ℚ in cofinite, ∀ v : Pl k, v.under (𝓞 ℚ) = w → P v
  small : ∀ φ : Pl k → ℂ, Bd φ → (∀ᶠ v in cofinite, HasResidueDegreeOne ℚ v → φ v = 0) → HasDirichletMean₂ φ 0
  inf : ∃ᶠ v : Pl k in cofinite, HasResidueDegreeOne ℚ v
structure CuspidalSumRules : Prop where
  cuspCondition₂ : ∀ S (c : Sys k), IsUnimodularCuspidalOff S c → IsWeaklyAutomorphic c ∧ HasMeanInnerProduct (tr c) (tr c) 1
  congr : ∀ γ δ : Sys k, IsWeaklyAutomorphic γ → γ =ᶠ[cofinite] δ → IsWeaklyAutomorphic δ
  sum : ∀ (ι : Type) (s : Finset ι) (γ : ι → Sys k), (∀ i ∈ s, IsWeaklyAutomorphic (γ i)) → IsWeaklyAutomorphic (∑ i ∈ s, γ i)
  tw : ∀ S (γ : Sys k) e, Chr e → (IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (tw γ e)) ∧ (IsUnimodularCuspidalOff S γ → IsUnimodularCuspidalOff S (tw γ e))
  tm : ∀ γ : Sys k, IsWeaklyAutomorphic γ → Tm γ
  ofI : AllRanksTemperedAE k → ∀ (Y : RealIsobaricSum k) (γ : Sys k), (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) → (∃ᶠ v in cofinite, ∀ z ∈ γ v, ‖z‖ = 1) → IsWeaklyAutomorphic γ
  toI : ∀ γ : Sys k, IsWeaklyAutomorphic γ → ∃ Y : RealIsobaricSum k, ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)
  eig : AllRanksTemperedAE k → ∀ f : Form k, Eigen f → ∃ S c, Par f S c ∧ IsUnimodularCuspidalOff S c
structure UnramifiedCharacterRules : Prop where
  one : Chr fun _ : Pl k => 1
  mul : ∀ e e' : Pl k → ℂ, Chr e → Chr e' → Chr (e * e')
  inv : ∀ e : Pl k → ℂ, Chr e → Chr e⁻¹
  pow : ∀ (e : Pl k → ℂ) (n : ℕ), Chr e → Chr (e ^ n)
  norm : ∀ e : Pl k → ℂ, Chr e → ∀ v, ‖e v‖ = 1
  ae : ∀ e : Pl k → ℂ, Chr e → (∀ᶠ v in cofinite, e v = 1) → ∀ v, e v = 1
  idele : ∀ e : Pl k → ℂ, Chr e → ∃ χ : IdeleClassGroup (𝓞 k) k →ₜ* Circle, ∀ v, charAt v χ = e v
end

def Mns : Prop := ∀ (k : Type) [Field k] [NumberField k], PlaceMeanRules k
def Degs : Prop := ∀ (k : Type) [Field k] [NumberField k], DegreeOnePlaceRules k
def AllFieldsUnramifiedCharacterRules : Prop := ∀ (k : Type) [Field k] [NumberField k], UnramifiedCharacterRules k
def Was : Prop := ∀ (k : Type) [Field k] [NumberField k], CuspidalSumRules k
def DirichletMeanRulesImplication : Prop := AllFieldsUnramifiedCharacterRules → Mns
def St_deg : Prop := Mns → Degs
def St_chr : Prop := AllFieldsUnramifiedCharacterRules
def CuspidalSumRulesImplication : Prop := Mns → AllFieldsUnramifiedCharacterRules → Was
def InducedDirichletMeans : Prop := ∀ (K : Type) [Field K] [NumberField K] (α β : Sys K), Tm α → (∀ c, HasDirichletMean₂ (tr (inductionToRat α)) c → HasDirichletMean₂ (tr α) c) ∧
  (Tm β → Close (tr α) (tr β) → Close (tr (inductionToRat α)) (tr (inductionToRat β))) ∧ ∀ᶠ w in cofinite, ∀ z ∈ inductionToRat α w, ‖z‖ = 1
def InducedMeansImplication : Prop := Mns → Degs → InducedDirichletMeans
def WaP : Prop := ∀ (k : Type) [Field k] [NumberField k] (γ δ : Sys k), IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → (∃ n : ℕ, HasMeanInnerProduct (tr γ) (tr δ) n) ∧ (Close (tr γ) (tr δ) → γ =ᶠ[cofinite] δ) ∧
  ∀ e, Chr e → Free e → {j : ℕ | ¬ HasMeanInnerProduct (tr γ) (tr (tw δ (e ^ j))) 0}.Finite
def DistinctTwistsImplication : Prop := Mns → AllFieldsUnramifiedCharacterRules → Was → WaP
def Avg : Prop := ∀ (k : Type) [Field k] [NumberField k] (c : Pl k → ℂ) (e : ℕ → Pl k → ℂ) (r : ℕ) (ρ : Fin r → Pl k → ℂ) (C : ℝ), Bd c → (∀ j, ∀ᶠ v in cofinite, ‖e j v‖ ≤ C) →
  HasMeanInnerProduct c c 1 → (∀ j, ∃ n : ℕ, HasMeanInnerProduct c (e j) n) → (∀ i j, ∃ n : ℕ, HasMeanInnerProduct (e i) (e j) n) → {j | ¬ HasMeanInnerProduct c (e j) 0}.Finite → (∀ i, {j | ¬ HasMeanInnerProduct (e i) (e j) 0}.Finite) →
  c + e 0 =ᶠ[cofinite] ∑ t, ρ t → (∀ t, Bd (ρ t) ∧ HasMeanInnerProduct (ρ t) (ρ t) 1 ∧ ∀ j, ∃ n : ℕ, HasMeanInnerProduct (ρ t) (c + e j) n) → ∃ t, Close (ρ t) c
def St_avg : Prop := Mns → Avg

def St_fg : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (r : ℕ) (m : Fin r → (K →+* ℂ) → ℤ) (t : Fin r → (K →+* ℂ) → ℝ), (∀ i (u : (𝓞 K)ˣ), Hk.ac (m i) (t i) ((u : 𝓞 K) : K) = 1) ∧
  ∀ β : K, |Algebra.norm ℚ β| = 1 → (∀ n : ℕ, 0 < n → ∀ u : (𝓞 K)ˣ, β ^ n ≠ ((u : 𝓞 K) : K)) → ∃ i, ¬ IsOfFinOrder (Hk.ac (m i) (t i) β)
def Fam : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (r : ℕ) (μ : Fin r → Pl K → ℂ), (∀ i, Chr (μ i)) ∧ ∀ v w : Pl K, v ≠ w → q v = q w → ∃ i, ¬ IsOfFinOrder (μ i v / μ i w)
def St_fam : Prop := St_fg → Fam
def Sep : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (α β : Sys K), Tm α → Tm β → (∀ e, Chr e → inductionToRat (tw α e) =ᶠ[cofinite] inductionToRat (tw β e)) → α =ᶠ[cofinite] β
def St_sep : Prop := Degs → AllFieldsUnramifiedCharacterRules → Fam → Sep
def SystemClassClosureAndUniqueness : Prop := ∀ (K : Type) [Field K] [NumberField K], (AllRanksTemperedAE ℚ → WeakInduction ℚ K → ∀ γ : Sys K, IsWeaklyAutomorphic γ → In γ) ∧ (∀ R : Sys K → Prop, Ring R → ∀ α, R α → In α ∧ ∀ β, R β → ∃ n : ℕ, HasMeanInnerProduct (tr α) (tr β) n) ∧
  ∀ [IsGalois ℚ K] (α β : Sys K), In α → In β → Close (tr α) (tr β) → α =ᶠ[cofinite] β
def SystemUniquenessImplication : Prop := Mns → Degs → AllFieldsUnramifiedCharacterRules → Was → InducedDirichletMeans → WaP → Sep → SystemClassClosureAndUniqueness

def Chi : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ χ : Pl K → ℂ, ∀ σ : Gal(K/ℚ), Chr (fun v => χ (Hk.gal σ v)) ∧ (σ ≠ 1 → Free fun v => χ (Hk.gal σ v) / χ v)) ∧
  (∀ᶠ v : Pl K in cofinite, ∀ b : Sys K, res K (inductionToRat b) v = ∑ σ : Gal(K/ℚ), b (Hk.gal σ v)) ∧ (AllRanksTemperedAE K → ∀ S (c : Sys K) (σ : Gal(K/ℚ)), IsUnimodularCuspidalOff S c → IsWeaklyAutomorphic fun v => c (Hk.gal σ v))
def St_chi : Prop := Degs → AllFieldsUnramifiedCharacterRules → Was → Chi
def Match : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (R : Sys K → Prop), Ring R → AllRanksTemperedAE ℚ → AllRanksTemperedAE K → WeakInduction ℚ K → ∀ S c, IsUnimodularCuspidalOff S c → R c
def St_match : Prop := Mns → AllFieldsUnramifiedCharacterRules → Was → WaP → Avg → SystemClassClosureAndUniqueness → Chi → Match
def GalP : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (R : Sys K → Prop), Ring R → AllRanksTemperedAE ℚ → FieldsBelow.ProductsExactOffLevelPlaces ℚ → WeakInduction ℚ K → WeakBaseChange ℚ K → WPr K
def St_gal : Prop := Mns → Degs → Was → SystemClassClosureAndUniqueness → Match → GalP

def Cut : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] (d : ℕ) (ρ : Param H d) (P : Matrix (Fin d) (Fin d) ℂ), IsStarProjection P → (∀ g, Commute P (ρ g).val) →
  ∃ (e : ℕ) (σ : Param H e) (V : Matrix (Fin d) (Fin e) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P ∧ ∀ g, (σ g).val = Vᴴ * (ρ g).val * V
def Dec : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] (d : ℕ) (ρ : Param H d), ∃ (r : ℕ) (e : Fin r → ℕ) (σ : ∀ i, Param H (e i)), (∀ g, (ρ g).val.trace = ∑ i, (σ i g).val.trace) ∧
  ∀ i, Schur (σ i) ∧ ∃ V : Matrix (Fin d) (Fin (e i)) ℂ, Vᴴ * V = 1 ∧ ∀ g, (ρ g).val * V = V * (σ i g).val
def St_dec : Prop := Cut ∧ Dec
def AdP : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] (d : ℕ) (ρ : Param H d), Schur ρ → ∃ (r : ℕ) (e : Fin r → ℕ) (τ : ∀ i, Param H (e i)),
  (∀ g, (ρ g).val.trace * conj (ρ g).val.trace = 1 + ∑ i, (τ i g).val.trace) ∧ ∀ i, Schur (τ i) ∧ (fun g => (τ i g).val.trace) ≠ 1 ∧ ∀ z, (∀ g, z * g = g * z) → τ i z = 1
def St_ad : Prop := Cut → Dec → AdP
def AbelLocalAveragesToDirichletMean : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : Pl K → ℝ), Bd (fun v => (φ v : ℂ)) → (∀ u : ℝ → ℝ, Continuous u → HasCompactSupport u →
  Tendsto (fun x : ℝ => ∑' v : DegOne K, Real.log (q v.1) / q v.1 * φ v.1 * u (Real.log (q v.1) - x)) atTop (𝓝 0)) → HasDirichletMean₂ (fun v => (φ v : ℂ)) 0
def St_abel : Prop := Mns → Degs → AbelLocalAveragesToDirichletMean
def TemperedAndSplit : Prop := ∀ (K : Type) [Field K] [NumberField K] (R : Sys K → Prop) (_ : Level K R) α, R α → Tm α ∧
  ∃ (r : ℕ) (ρ : Fin r → Sys K), (∀ t, R (ρ t) ∧ HasMeanInnerProduct (tr (ρ t)) (tr (ρ t)) 1) ∧ tr α =ᶠ[cofinite] ∑ t, tr (ρ t)
def St_split : Prop := St_uni → Mns → Degs → Dec → AdP → AbelLocalAveragesToDirichletMean → TemperedAndSplit
def RationalParametersAutomorphic : Prop := ∀ (F : Frame2) (γ : Sys ℚ), AllRanksTemperedAE ℚ → (F.RepK ℚ γ ↔ IsWeaklyAutomorphic γ)
def RationalParametersImplication : Prop := ToE → OfE → Was → RationalParametersAutomorphic
def Rng : Prop := ∀ (F : Frame2) (K : Type) [Field K] [NumberField K], AllRanksTemperedAE ℚ → Ring (F.RepK K)
def St_ring : Prop := Degs → AllFieldsUnramifiedCharacterRules → InducedDirichletMeans → TemperedAndSplit → RationalParametersAutomorphic → Rng

def St_eig : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ (f : Form K) S a, Par f S a → ∃ E : EigenformK f.n K, ∀ v ∉ S, E.params v = a v) ∧
  ∀ n ≥ 1, ∀ E : EigenformK n K, ∃ f : Form K, Par f E.S E.params
def GaussianFieldWeakTransfers : Prop := Frame2 → AllRanksTemperedAE ℚ → WeakInduction ℚ GaussianRationalField ∧ WeakBaseChange ℚ GaussianRationalField
def St_gauss : Prop := ToE → St_eig → Degs → Was → Rng → GaussianFieldWeakTransfers

def St_tow : Prop := PrimeSteps → ∀ (k : Type) [Field k] [NumberField k], Tower k → (WeakInduction ℚ k ∧ WeakBaseChange ℚ k) ∧ (CyP ℚ → WPr k) ∧
  ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Group.IsSolvable Gal(L/k) → WeakInduction k L ∧ WeakBaseChange k L
def TowerFieldConclusionImplication : Prop := Main.Everywhere ℚ → AllRanksTemperedAE ℚ ∧ WPr ℚ ∧ InfinitesimalCharactersAdd ℚ ∧
  ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → WPr K → InfinitesimalCharactersAdd K → EndsOver K

end GeneralLinearForms.LanglandsGroupStatements
