import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.ShellFunctionIntegrals
variable {x : LF} {n : ℕ}

def Ctx (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n) : Prop :=
  2 ≤ n ∧ IsElementaryFunction D f m Φ ∧ (∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) ∧ (∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g)

def C0 (t : x.K) : Matrix (Fin n) (Fin n) x.K := cm (n := n) fun i => if i.val = 0 then t else 0

def pw (D : Ms x) (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) x.K := diagonal fun i => (D.ϖ ^ a i).val

def wt (x : LF) (a : Fin n → ℤ) : ℂ := ∏ i, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)
def wtR (x : LF) (a : Fin n → ℤ) : ℝ := ∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)

def ShellFunction (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K)
    (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if InSh D a M then ev W M * (‖M.det‖ : ℂ) ^ ((n : ℂ) - (s + ((n : ℂ) - 1) / 2)) * Φ (C0 t * M) else 0

def ShellUnipotentIntegral₂ (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℂ :=
  wt x a * ∫ k, ∫ v, ShellFunction D W Φ s a t (uL (n := n) v * (pw D a * k.1.val)) ∂Measure.pi (fun _ => D.dx) ∂D.dk n

def shellAbsoluteLintegral (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ v, ‖ShellFunction D W Φ s a t (uL (n := n) v * (pw D a * k.1.val))‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dk n

def ShellUnipotentIntegral (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℂ :=
  ∑' b : Fin n → ℤ, wt x b * ∫ k, ∫ r, ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := n) r * (pw D b * k.1.val))
    ∂Measure.pi (fun _ => D.dx) ∂D.dk n

def RtE (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℝ≥0∞ :=
  iwasawaLintegral D fun M => ∫⁻ r, ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := n) r * M)‖ₑ ∂Measure.pi (fun _ => D.dx)

def cc (D : Ms x) (n m : ℕ) : ℂ := cst D n m * ((D.dk 1 Set.univ).toReal / vU D : ℝ)

def ShellQuotientIntegral (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℂ :=
  ∫ τ, ((‖τ‖ ^ (-(n : ℤ)) : ℝ) : ℂ) * ∫ r, ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := n) r * dg (n := n) τ)
    ∂Measure.pi (fun _ => D.dx) ∂D.dx

def QtE (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) (a : Fin n → ℤ) (t : x.K) : ℝ≥0∞ :=
  ∫⁻ τ, ENNReal.ofReal (‖τ‖ ^ (-(n : ℤ))) * ∫⁻ r, ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := n) r * dg (n := n) τ)‖ₑ
    ∂Measure.pi (fun _ => D.dx) ∂D.dx

def ShellIntegralFinite : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n) (s : ℂ)
  (a : Fin n → ℤ), Ctx D W f m Φ →
    (∀ t : x.K, t ≠ 0 → shellAbsoluteLintegral D W Φ s a t ≠ ∞) ∧ ∫⁻ t, shellAbsoluteLintegral D W Φ s a t ∂D.dx ≠ ∞

def ShellIntegralUnfolding : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n) (s : ℂ)
  (a : Fin n → ℤ), Ctx D W f m Φ → ∫⁻ t, shellAbsoluteLintegral D W Φ s a t ∂D.dx ≠ ∞ →
    TorusShellTerm D W Φ s a = ∫ t, ShellUnipotentIntegral₂ D W Φ s a t ∂D.dx

def ShellFunctionSwap : Prop := HaarMeasureIwasawaFormula → Swap → ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n)
  (s : ℂ) (a : Fin n → ℤ), Ctx D W f m Φ → ∀ t : x.K, t ≠ 0 → shellAbsoluteLintegral D W Φ s a t ≠ ∞ →
    ShellUnipotentIntegral₂ D W Φ s a t = ShellUnipotentIntegral D W Φ s a t ∧ RtE D W Φ s a t = ENNReal.ofReal (wtR x a) * shellAbsoluteLintegral D W Φ s a t

def SwappedFunctionIntegral : Prop := HaarMeasureIwasawaFormula → Swap → ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n)
  (s : ℂ) (a : Fin n → ℤ), Ctx D W f m Φ → ∀ t : x.K, t ≠ 0 →
    RtE D W Φ s a t = ‖cc D n m‖ₑ * QtE D W Φ s a t ∧
    (RtE D W Φ s a t ≠ ∞ → ShellUnipotentIntegral D W Φ s a t = cc D n m * ShellQuotientIntegral D W Φ s a t)

def SwappedIntegralFubini : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n) (s : ℂ)
  (a : Fin n → ℤ), Ctx D W f m Φ → ∫⁻ t, QtE D W Φ s a t ∂D.dx ≠ ∞ →
    ∫ t, ShellQuotientIntegral D W Φ s a t ∂D.dx =
      ∫ z, (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) ∂D.dx.prod (Measure.pi fun _ => D.dx)

def EquivariantShellOfSwap : Prop := ShellIntegralFinite → ShellIntegralUnfolding → ShellFunctionSwap → SwappedFunctionIntegral → SwappedIntegralFubini → EquivariantShellIdentity
end ArtinGalois.ShellFunctionIntegrals
