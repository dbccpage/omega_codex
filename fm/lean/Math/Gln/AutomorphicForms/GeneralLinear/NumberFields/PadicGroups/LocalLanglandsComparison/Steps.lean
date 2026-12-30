import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Statement
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

open NumberField Filter RamanujanSelberg
open scoped ComplexConjugate

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ SU2)
open WeilDeligneTheory (Pt Par IrrF)
open AutomorphicRepresentationsGL (rec' IsIsomorphicRep)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf Family IsRec)
open GeneralLinearForms.LocalBijection
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)
open GaussianFoundations.Lie (S3)

def St_good : Prop := ∀ (x : Pt) (n : ℕ), (0 < n → ∀ ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v), ρ.Good → ∃ π : Irr x.v n, underlyingRep π = ρ) ∧ ∀ π π' : Irr x.v n,
  (underlyingRep π).Good ∧ (π.Iso π' → IsIsomorphicRep (underlyingRep π) (underlyingRep π')) ∧ ∀ s : ℂ, π.Twist π' (absPow s) → IsIsomorphicRep ((underlyingRep π).tw s) (underlyingRep π')
def St_prime : Prop := ∀ x : Pt, ∃ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i
def St_weil : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i → PlaceOf (emb x i) x.v ∧ ∃ e : Weil (emb x i) ≃* x.W,
  (∀ (w : Weil (emb x i)) σ, Over i w σ ↔ σ = e w) ∧ (∀ (g : CompletionLanglandsSubgroup (emb x i)) s, nu s g⁻¹ = WeilDeligneTheory.nrm x.k x.P s (e (toWeil g))) ∧
  ∀ n (ρ : x.W →* WeilDeligneTheory.Mat n ℂ), WeilDeligneTheory.Smooth ρ → Continuous fun w => ρ (e w)
def St_term : Prop := St_weil → ∀ (x : Pt), (∀ φ : Par x, character x φ 1 1 = (SymmetricPowerDeduction.Loc.parameterDim φ : ℕ)) ∧
  ∀ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i → ∀ a : IrrF x, ∃ θ, Eff θ ∧ θ ≠ 0 ∧ DualOf i θ ({(a, 0)} : Par x)
def St_family : Prop := AdelicTransferComparison.Transfers → ∃ R : Family, IsRec R ∧ ∀ (K : Type) [Field K] [NumberField K], GoodFieldModel.GoodField K ∧ GoodFieldModel.IsRecAt K R
def St_canon : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ε : Constants) (par : Map v t) (R : Family), GoodFieldModel.GoodField K →
  IsArtinMap t v a → IsDeligneLanglands ε → IsCorrespondence a ε par → GoodFieldModel.IsRecAt K R → IsGlobal R par
def St_component : Prop := Down → HkL → SatakeLocalComponentProperties → LinkedFormLocalComparison → ∀ (K : Type) [Field K] [NumberField K] (f : Form K) (v : Pl K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin f.n) v)) j,
  GodementJacquetLocalFactors.IsComponent f ρ.π j → ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin f.n), π.Unitary ∧ (π.loc v).Good ∧ IsIsomorphicRep (π.loc v) ρ ∧ ∀ᶠ u in cofinite, Sat u f.φ (satR π u)
def St_global : Prop := St_weil → St_component → Given → Langlands.Tied → ∀ R : Family, IsRec R → ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i →
  ∀ n (π : Irr x.v n) γ, π.Global γ → (∀ a ∈ rec' x _ (underlyingRep π), a.2 = 0) ∧
    ∀ (g : CompletionLanglandsSubgroup (emb x i)) σ, Over i g.1.1 σ → R (emb x i) γ g = conj (character x (rec' x _ (underlyingRep π)) σ (S3.equivSU2 g.1.2))
def St_single : Prop := St_weil → St_term → ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i → ∀ (θ : CompletionLanglandsSubgroup (emb x i) → ℂ) (φ : Par x), Cuspidal.Irred θ → (∀ a ∈ φ, a.2 = 0) →
  (∀ (g : CompletionLanglandsSubgroup (emb x i)) σ, Over i g.1.1 σ → θ g = conj (character x φ σ (S3.equivSU2 g.1.2))) → DualOf i θ φ ∧ ∃ a, φ = {(a, 0)}
def St_embeds : Prop := St_good → ∀ (x : Pt) (r : AutomorphicRepresentationsGL.RecFun x), LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Rc x r → ∀ n m m' (h : m + m' = n) (π : Irr x.v n) (τ : Irr x.v m) (τ' : Irr x.v m'),
  π.Embeds h τ τ' → LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters r (r _ (underlyingRep π)) [r _ (underlyingRep τ), r _ (underlyingRep τ')]
def St_split : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v (par : Map v t), PlaceOf t v → IsBijection par → ∀ n (π : Irr v n),
  Slopes (par π) Set.univ ∧ ∀ S, Slopes (par π) S → ∃ s ∈ S, (∃ π₀ : Irr v n, π₀.Discrete ∧ π₀.Twist π (absPow s)) ∨
    ∃ (m m' : ℕ) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), π.Embeds h τ τ' ∧ par π = par τ + par τ' ∧ Slopes (par τ) {s} ∧ Slopes (par τ') (S ∩ Set.Ici s)
def St_local : Prop := St_good → St_weil → St_embeds → St_split → ∀ (x : Pt) (r : AutomorphicRepresentationsGL.RecFun x) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) (par : Map x.v (emb x i)),
  AutomorphicRepresentationsGL.IsRec x r → Induces x i → IsBijection par → (∀ n (π : Irr x.v n), π.Discrete → DualOf i (par π) (r _ (underlyingRep π)) ∧ ∃ a, r _ (underlyingRep π) = {(a, 0)}) →
  ∀ n (π : Irr x.v n), DualOf i (par π) (r _ (underlyingRep π))
def St_artin : Prop := St_good → St_weil → ∀ (x : Pt) (r : AutomorphicRepresentationsGL.RecFun x) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (par : Map x.v (emb x i)),
  AutomorphicRepresentationsGL.IsRec x r → Induces x i → IsBijection par → KeepsDeterminants a par → (∀ π : Irr x.v 1, DualOf i (par π) (r _ (underlyingRep π))) →
  ∀ (w : Weil (emb x i)) (σ : x.W), Over i w σ → WeilDeligneTheory.weilReciprocityMap x σ = (a w)⁻¹

end GeneralLinearForms.LocalLanglandsComparisonSteps
