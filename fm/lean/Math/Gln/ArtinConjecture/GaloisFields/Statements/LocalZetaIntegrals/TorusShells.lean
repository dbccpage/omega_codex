import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.CompanionMatrix
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGalois.LocalZetaUnfolding
variable {x : LF} {n : ℕ}
def InSh (D : Ms x) (a : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∃ v, ∃ k ∈ RamanujanSelberg.KO x.v n, M = unip v * diagonal (fun i => (D.ϖ ^ a i).val) * k.val
def CompanionTorusMatrix (θ : x.K) (ρ : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K :=
  (cm (n := n) fun i => if i.val = 0 then 1 else 0)⁻¹ * dg θ⁻¹ * uR ρ
def fc (D : Ms x) (f : x.K → ℂ) (y : x.K) : ℂ := ∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx
def r0 (ρ : Fin (n - 1) → x.K) : x.K := ∑ i, if i.val = 0 then ρ i else 0
def itg (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (z : x.K × (Fin (n - 1) → x.K)) : ℂ :=
  ev W (CompanionTorusMatrix z.1 z.2) * fc D f (r0 z.2) * (‖z.1‖ : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1)
def vU (D : Ms x) : ℝ := (D.dx {y | ‖y‖ = 1}).toReal
def TorusShellTerm (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) : ℂ :=
  (∏ i, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) * ∫ k, ev (fun g : x.G n => W g *
    (‖(g⁻¹).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) *
      ∫ c, psiL D c * Φ (cm c * g.val) ∂Measure.pi fun _ => D.dx)) (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk n
def ElementaryShellIdentity : Prop := HaarMeasureIwasawaFormula → Swap → ForAllElementaryFunctions fun x n _ D W f m Φ => ∀ (s : ℂ) (a : Fin n → ℤ), TorusShellTerm D W Φ s a =
  cst D n m * ((D.dk 1 Set.univ).toReal / vU D : ℝ) *
    ∫ z, (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) ∂D.dx.prod (Measure.pi fun _ => D.dx)
def ElementaryIntegrable : Prop := GrW → LocalCorrespondence.Checks → ForAllElementaryFunctions fun x n _ D W f _ _ => ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  Integrable (itg D W f s) (D.dx.prod (Measure.pi fun _ => D.dx)) ∧
  (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) * ∫ z, itg D W f s z ∂D.dx.prod (Measure.pi fun _ => D.dx) =
    RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (fun _ : x.G 1 => 1) s
def ElementaryIdentityOfShells : Prop := ElementaryShellIdentity → ElementaryIntegrable → ElementaryDualZetaIdentity
end ArtinGalois.LocalZetaUnfolding
