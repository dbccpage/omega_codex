import Gln.GaussianModel.Ramanujan.Statement
import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Basic
import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement

noncomputable section
namespace GeneralLinearForms.RamanujanBridge

def eps (E : Type) [Field E] [NumberField E] : Ad E := (1, 0)
def Iso {T T' : Type} [CommRing T] [CommRing T'] [TopologicalSpace T] [TopologicalSpace T'] (Φ : T ≃+* T') : Prop := Continuous Φ ∧ Continuous Φ.symm

def St_uniq : Prop := ∀ (D T T' : Type) [CommRing D] [CommRing T] [CommRing T'] [TopologicalSpace T] [TopologicalSpace T'] (j : D →+* T) (j' : D →+* T'), IsTop T → IsTop T' →
  DenseRange j → DenseRange j' → comap j (𝓝 0) = comap j' (𝓝 0) → ∃ Φ : T ≃+* T', Iso Φ ∧ ∀ x, Φ (j x) = j' x
def ComplexNumbersModel : Prop := IsComplex ![1, Complex.I] ∧ (∀ z : ℂ, Small z ↔ ‖z‖ < 1) ∧ ∀ (q : ℕ) (s : ℂ), (s * s = nat q ∧ s ∈ closure {x | ∃ M m, nat (M + 1) * x = nat m}) ↔ s = (√(q : ℝ) : ℝ)
def ComplexNumbersUnique : Prop := ∀ (C : Type) [CommRing C] [TopologicalSpace C] (c : Fin 2 → C), IsComplex c → ∃ Ψ : C ≃+* ℂ, Iso Ψ
def St_ad : Prop := ∀ (E : Type) [Field E] [NumberField E], (∃ (d : ℕ) (b : Fin d → E), ∀ x, Box b 0 x) ∧
  ∀ (d : ℕ) (b : Fin d → E), (∀ x, Box b 0 x) → IsAdeles b (algebraMap E (Ad E)) (eps E)
def AdelesUnique : Prop := ∀ (E T : Type) [Field E] [CommRing T] [TopologicalSpace T] (d : ℕ) (b : Fin d → E) (ι : E → T) (ε : T), IsAdeles b ι ε →
  ∃ (_ : NumberField E) (Φ : T ≃+* Ad E), Iso Φ ∧ (∀ x, Φ (ι x) = algebraMap E _ x) ∧ Φ ε = eps E
def St_tr : Prop := ∀ (n : ℕ) (E T T' C C' : Type) [CommRing E] [CommRing T] [CommRing T'] [CommRing C] [CommRing C'] [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace C] [TopologicalSpace C']
  (Φ : T ≃+* T') (Ψ : C ≃+* C') (e : T) (φ : Mat n T → C), Iso Φ → Iso Ψ → (∀ x, Small (Ψ x) ↔ Small x) ∧ (∀ ε q, IsPlace e ε q → IsPlace (Φ e) (Φ ε) q) ∧
    (∀ ι : E → T, IsCusp ι φ → IsCusp (fun x => Φ (ι x)) fun g : Mat n T' => Ψ (φ fun a b => Φ.symm (g a b))) ∧
    ∀ s α, IsSat e s φ α → IsSat (Φ e) (Ψ s) (fun g : Mat n T' => Ψ (φ fun a b => Φ.symm (g a b))) fun i => Ψ (α i)
def St_loc : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : Pl E) (x : Ad E), (InFactorPrimeIdeal (adeleAt v 1) x ↔ ∃ y, Valued.v y < 1 ∧ x = adeleAt v y) ∧
  (In (adeleAt v 1) x ↔ ∃ y ∈ v.adicCompletionIntegers E, x = adeleAt v y) ∧ (Unif (adeleAt v 1) x ↔ ∃ ϖ : (v.adicCompletion E)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) ∧ x = adeleAt v ϖ.1)
def PlaceIdempotentCharacterisation : Prop := ∀ (E : Type) [Field E] [NumberField E] (e : Ad E) (q : ℕ), IsPlace e (eps E) q ↔ ∃ v : Pl E, e = adeleAt v 1 ∧ q = v.asIdeal.absNorm
def St_sat : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (v : Pl E) (φ : Mat n (Ad E) → ℂ) (α : Fin n → ℂ),
  IsSat (adeleAt v 1) ((√(v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) φ α ↔ HasSatake v (fun g : G E n => φ g.val) α
def CuspidalityIntegralOfAverages : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (φ : Mat n (Ad E) → ℂ), IsCusp (algebraMap E (Ad E)) φ → RamanujanBound.Statement.IsCuspForm fun g : G E n => φ g.val
def CuspidalityAveragesOfIntegral : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (φ : Mat n (Ad E) → ℂ), (RamanujanBound.Statement.IsCuspForm fun g : G E n => φ g.val) → IsCusp (algebraMap E (Ad E)) φ

end GeneralLinearForms.RamanujanBridge
