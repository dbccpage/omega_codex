import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]

abbrev pQ (g : ι → Gen K) : Set (Pl K) := Set.range fun j => (g j).w

variable (N) in
def adelicPermMatrix (σ : Equiv.Perm (Fin N)) : GA K N :=
  ⟨σ.permMatrix (Af K), σ⁻¹.permMatrix (Af K), by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

variable (N) in
def weylElementAtPrimes (g : ι → Gen K) (σ : ι → Equiv.Perm (Fin N)) : GA K N :=
  ((Finset.univ : Finset ι).toList.map fun j => part {(g j).w} (adelicPermMatrix N (σ j))).prod

variable (p N R) in
def norm (g : ι → Gen K) : perm R (iwQ p N g) ⟶ perm R (iwQ p N g) := ∑ σ : ι → Equiv.Perm (Fin N), hk N R (iwQ p N g) (weylElementAtPrimes N g σ)

variable [Algebra ℤ_[p] R]

def baseFn (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) (x : GA K N) : R :=
  if h : ∃ (q b : GA K N) (t : Fin N → (Af K)ˣ), q ∈ iwQ p N g ∧ X.IsTri (part (pQ g) b) t ∧ x = q * b then
    (X.wt (pQ g) δ h.choose_spec.choose_spec.choose : R) else 0

def baseVec (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) : ps X (pQ g) δ :=
  if h : (baseFn X g δ : GA K N → Rep.trivial R Unit R) ∈ indSub (psRel X (pQ g) δ) (Rep.trivial R Unit R) then ⟨_, h⟩ else 0

def toPs (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) : perm R (iwQ p N g) ⟶ ps X (pQ g) δ :=
  lin _ _ ⇑(Finsupp.linearCombination R fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ))

def piMap (X : Side p K) (g : ι → Gen K) (η : ι → Polynomial R) (δ : Fin N → (Af K)ˣ →* Rˣ) : chart p N g η ⟶ ps X (pQ g) δ :=
  lin _ _ fun c => (norm p N R g ≫ toPs X g δ).hom c.out

def chartKoszulOperator (g : ι → Gen K) (η : ι → Polynomial R) (δ : Fin N → (Af K)ˣ →* Rˣ) (x : ι × Fin N) : chart p N g η ⟶ chart p N g η :=
  chartT p N g η x.1 x.2 - (fun j => esym fun i => (δ i (g j).ϖ : R)) x.1 x.2 • 𝟙 _

end ArtinAllFieldsProofs.ChartPrincipalSeriesMap
