import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {H : Type} [Group H]

def gm (M : Mx n 𝕜) : GL (Fin n) 𝕜 := if h : IsUnit (of M) then h.unit else 1
def mp (t : 𝕜) (s : ℂ) : ℂ := exp (s * Real.log (md t))
def pm (π : Equiv.Perm (Fin n)) : GL (Fin n) 𝕜 := ⟨(1 : Matrix _ _ 𝕜).submatrix π (Equiv.refl _), (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) π,
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
def sg (n : ℕ) : GL (Fin n) 𝕜 := pm (finRotate n)
def IsUnitaryGL (o : GL (Fin n) 𝕜) : Prop := o.val * o.val.conjTranspose = 1
def lastRow₃ (x : GL (Fin n) 𝕜) : Fin n → 𝕜 := fun b => ∑ a : Fin n, if a.val + 1 = n then x.val a b else 0
def nN (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : GL (Fin n) 𝕜 := gm fun a b => if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0
def hY (h : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : GL (Fin n) 𝕜 := gm fun a b =>
  if ha : a.val < r then (if hb : b.val < r then h.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : r < b.val then Y ⟨a, ha⟩ ⟨b.val - r - 1, by omega⟩ else 0)
  else if a = b then 1 else 0

def HasGaugeBound (r : ℕ) (B : ℕ → ℝ) (W : GL (Fin n) 𝕜 → ℂ) : Prop := ∀ (N : ℕ) (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y → IsUnitaryGL o →
  ‖W (y * dg t * o)‖ * ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1) ≤ B N * hgt t ^ r
def IsWhittakerTypeWithGauges (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) : Prop := Continuous W ∧ (∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (c * sup 0 y) * W g) ∧
  ∃ (r : ℕ) (B : ℕ → ℝ) (M : ℕ → ℕ), ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound r (fun N => B N * C ^ M N) fun x => W (x * g)
def fld (p : Fin n × Fin n × Bool) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ :=
  lie (MonoidHom.id _) (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)) f
def wordDerivative (w : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := w.foldr fld f
def PBk (N : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (B : ℝ) : Prop := ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → ∀ x, IsUnitaryGL x → ‖wordDerivative w f x‖ ≤ B
def Ctk (V : Set (GL (Fin n) 𝕜 → ℂ)) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop := ∃ (N : ℕ) (C : ℝ), ∀ f ∈ V, ∀ B, PBk N f B → ‖l f‖ ≤ C * B
def NormalisedPrincipalSeries (L : List CharacterEntry) : Set (GL (Fin n) 𝕜 → ℂ) := {f | SmoothAt (MonoidHom.id _) f ∧ ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜), Uni y →
  f (y * dg t * g) = (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * f g}
def auxiliaryItem₄ (L : List CharacterEntry) (z : Fin n → ℂ) : List CharacterEntry := List.ofFn fun i : Fin n => ((L.getD i 0).1, (L.getD i 0).2 + z i)
def Hol (f : ℂ → GL (Fin n) 𝕜 → ℂ) : Prop := ∀ w, (∀ x, Differentiable ℂ fun s => wordDerivative w (f s) x) ∧
  Continuous fun p : ℂ × GL (Fin n) 𝕜 => wordDerivative w (f p.1) p.2
def lfl (X : Matrix (Fin n) (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ :=
  deriv (fun t : ℝ => f ((Matrix.isUnit_exp ((t : 𝕜) • X)).unit * g)) 0

section
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def GG (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ) : Prop := LG j w ∧ ∀ i k₀, IsRapidDecayAtZeroAndInfinity k₀ → FEk μ j (leftListKernel μ i k₀ L) (rightListKernel μ i k₀ L) w
def UnipotentIntegral₂ (F : GL (Fin n) 𝕜 → ℂ) : ℂ := ∫ x, F (nN x) ∂Measure.pi fun _ => μ
structure IsLam (c : 𝕜) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop where
  nrm : ∀ L, l L = l (auxiliaryItem₄ L (0 : Fin n → ℂ))
  cts : ∀ (L : List CharacterEntry) (R : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ z : Fin n → ℂ, ‖z‖ ≤ R → ∀ f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L z), ∀ B, PBk N f B → ‖l (auxiliaryItem₄ L z) f‖ ≤ C * B
  typ : ∀ L, ∀ f ∈ NormalisedPrincipalSeries L, ∀ y, Uni y → l L (fun x => f (x * y)) = ek (c * sup 0 y) * l L f
  hol : ∀ L (v : Fin n → ℂ) f, Hol f → (∀ s, f s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) → Differentiable ℂ fun s => l (auxiliaryItem₄ L (s • v)) (f s)
  int : ∀ L, ∀ f ∈ NormalisedPrincipalSeries L, Integrable (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) →
    l L f = UnipotentIntegral₂ μ fun y => f (wl n * y) * ek (-(c * sup 0 y))
def lam (c : 𝕜) : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ := if h : ∃ l, IsLam μ c l then h.choose else 0
def Wf (c : 𝕜) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ := lam μ c L fun x => f (x * g)
def Sub (n : ℕ) (c : 𝕜) (L' L : List CharacterEntry) : Prop := ∀ f' ∈ NormalisedPrincipalSeries (n := n) L', ∃ f ∈ NormalisedPrincipalSeries L, Wf μ c L' f' = Wf μ c L f
def NuK (ν : Measure (GL (Fin n) 𝕜)) : Prop := IsProbabilityMeasure ν ∧ (∀ᵐ o ∂ν, IsUnitaryGL o) ∧ ∀ κ, IsUnitaryGL κ → ν.map (κ * ·) = ν ∧ ν.map (· * κ) = ν
variable (ν : Measure (GL (Fin r) 𝕜))
def inI (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : ℂ := if h : ∀ i, t i ≠ 0 then
  F (dg (fun i => Units.mk0 _ (h i)) * o) * ∏ i : Fin r, mp (t i) (2 * i.val - r) else 0
def UnipotentQuotientIntegral₄ (F : GL (Fin r) 𝕜 → ℂ) : ℂ := ∫ o, ∫ t, inI F o t ∂(Measure.pi fun _ => μ) ∂ν
def INi (F : GL (Fin r) 𝕜 → ℂ) : Prop := Integrable (fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI F p.1 p.2) (ν.prod (Measure.pi fun _ => μ))
def archZetaIntegrand (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (x : GL (Fin r) 𝕜) : ℂ :=
  W (up h x) * W' x * mp x.val.det (s - ((n : ℂ) - r) / 2)
def archDualZetaIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (x : GL (Fin r) 𝕜) : ℂ :=
  (∫ Y, W (sg n ^ r * hY x Y) ∂muM μ r (n - r - 1)) * W' x * mp x.val.det (s - ((n : ℂ) - r) / 2)
def ze (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) : ℂ := UnipotentQuotientIntegral₄ μ ν (archZetaIntegrand h W W' s)
def zd (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) : ℂ := UnipotentQuotientIntegral₄ μ ν (archDualZetaIntegrand μ W W' s)
def IsWeightedSquareIntegrable (W' : GL (Fin r) 𝕜 → ℂ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℕ, INi μ ν fun x => (‖W' x‖ ^ 2 / (1 + ‖lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)
end

end GeneralLinearForms.ArchimedeanWhittaker
