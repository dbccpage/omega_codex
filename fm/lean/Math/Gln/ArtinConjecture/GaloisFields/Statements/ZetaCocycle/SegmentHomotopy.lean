import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DerivativeGrowth
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.ConeSegmentHomotopy
open ArtinGalois.Z

section defs
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

def coneKernelIntegral (s : ℂ) {n : ℕ} (om : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin n → X.H) : X.δ → ℂ := ∫ x' in X.cone,
  (((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ *
    cexp (-∑ σ, (X.u x x' 1 σ).trace)) • ∑ τ : Equiv.Perm (X.ι ⊕ Fin n),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ om x x' a fun i => w (.inr i)
def pr2 {n : ℕ} (η : X.ValuedDifferentialForm n) : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ :=
  fun _ x' a w => η x' a fun i => (w i).2
def pr1 {n : ℕ} (η : X.ValuedDifferentialForm n) : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ :=
  fun x _ a w => η x a fun i => (w i).1
def kernelIntegrand (s : ℂ) {n : ℕ} (om : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin n → X.H) (x' : X.H) : X.δ → ℂ :=
  (((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ *
    cexp (-∑ σ, (X.u x x' 1 σ).trace)) • ∑ τ : Equiv.Perm (X.ι ⊕ Fin n),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ om x x' a fun i => w (.inr i)


abbrev TwoVariableForm (n : ℕ) : Type := FiniteAdelicGeneralLinear₂ K N → X.H × X.H → (X.H × X.H) [⋀^Fin n]→L[ℝ] (X.δ → ℂ)

def raw {n : ℕ} (Ω : TwoVariableForm X n) : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ :=
  fun x x' a W => Ω a (x, x') W

def dΩ {n : ℕ} (Ω : TwoVariableForm X n) : TwoVariableForm X (n + 1) := fun a => extDeriv (Ω a)

def diagonalActionOnPair (g : GL (Fin N) K) (w : X.H × X.H) : X.H × X.H := (X.act g w.1, X.act g w.2)

structure IsEqv2 {n : ℕ} (Ω : TwoVariableForm X n) : Prop where
  eqv : ∀ g, ∀ z ∈ X.cone ×ˢ X.cone, ∀ a W,
    Ω (iK K N g * a) (diagonalActionOnPair X g z) (fun i => diagonalActionOnPair X g (W i)) = X.ρ false g *ᵥ Ω a z W
  lev : ∀ u ∈ X.U, ∀ z ∈ X.cone ×ˢ X.cone, ∀ a, Ω (a * u) z = Ω a z
  scale : ∀ r : ℝ, 0 < r → ∀ z ∈ X.cone ×ˢ X.cone, ∀ a W, Ω a (r • z) (r • W) = Ω a z W
  basic : ∀ z ∈ X.cone ×ˢ X.cone, ∀ a W i, W i = z → Ω a z W = 0

def TwoVariableFormGrowth {n : ℕ} (M : ℕ) (Ω : TwoVariableForm X n) : Prop := ∀ a, ∀ x₀ ∈ X.cone,
  (∀ k : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
    ‖iteratedFDeriv ℝ k (fun y => Ω a (y, x')) x‖ ≤ C * X.sz x' ^ M * (1 + ‖x'‖) ^ L) ∧
  ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
    ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ C * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ L

def segΩ {m : ℕ} (η : X.ValuedDifferentialForm (m + 1)) : TwoVariableForm X m := fun a z =>
  ∫ t in (0 : ℝ)..1, ((η ((1 - t) • z.2 + t • z.1) a).curryLeft (z.1 - z.2)).compContinuousLinearMap
    (t • ContinuousLinearMap.fst ℝ X.H X.H + (1 - t) • ContinuousLinearMap.snd ℝ X.H X.H)

def kc (s : ℂ) (x x' : X.H) : ℂ := ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace)

end defs

def GindikinIntegrable : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : ArtinGalois.Z.Setup K N), ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  ∀ x ∈ X.cone, ∀ a b, IntegrableOn (fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b) X.cone
def KerBdS : Prop := ForallSetups fun K _ _ N X => ∃ P : ℕ, ∀ s : ℂ, ∀ x₀ ∈ X.cone, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
  ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
    ‖iteratedFDeriv ℝ k (fun y => kc X s y x') x‖ ≤
      C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L ∧
    ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤
      C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * X.sz x' ^ P * (1 + ‖x'‖) ^ L ∧
    (∀ w σ i j, ‖iteratedFDeriv ℝ k (fun y => X.du y x' 1 w σ i j) x‖ ≤ C * (1 + ‖x'‖) * ‖w‖) ∧
    ∀ b b', ‖iteratedFDeriv ℝ k (fun y => X.Q y x' 1 b b') x‖ ≤ C * X.sz x' ^ P ∧
      ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ C * X.sz x' ^ P

def GindikinIntegrableOfGamma : Prop := ArtinGalois.Z.GamInt → GindikinIntegrable

def SegmentHomotopyFormula : Prop := ArtinGalois.Z.DifferentialFormLemmas → ForallSetups fun K _ _ N X => ∀ m (η : X.ValuedDifferentialForm (m + 1)), X.Closed false η →
  ∀ a, ContDiffOn ℝ ∞ (segΩ X η a) (X.cone ×ˢ X.cone) ∧
    ∀ z ∈ X.cone ×ˢ X.cone, ∀ W : Fin (m + 1) → X.H × X.H,
      extDeriv (segΩ X η a) z W = η z.1 a (fun i => (W i).1) - η z.2 a (fun i => (W i).2)

def SegmentHomotopyEquivariant : Prop := ForallSetups fun K _ _ N X => ∀ m (η : X.ValuedDifferentialForm (m + 1)), X.Closed false η → IsEqv2 X (segΩ X η)

def SegmentHomotopyGrowth : Prop := ArtinGalois.Z.EtaGr2 → ForallSetups fun K _ _ N X => ∀ m, ∃ M : ℕ, ∀ η : X.ValuedDifferentialForm (m + 1), X.Closed false η →
  TwoVariableFormGrowth X M (segΩ X η)

def FibreIntegralDifferentiation : Prop := ArtinGalois.Z.DifferentialFormLemmas → ArtinGalois.Z.GamInt → KerBdS → ForallSetups fun K _ _ N X => ∀ M : ℕ, ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  ∀ m (Ω : TwoVariableForm X m), (∀ a, ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) → TwoVariableFormGrowth X M Ω → ∀ a,
    ∃ B : X.H → X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ), ContDiffOn ℝ ∞ B X.cone ∧
      (∀ x ∈ X.cone, ∀ v, B x v = coneKernelIntegral X s (raw X Ω) x a v) ∧
      ∀ x ∈ X.cone, ∀ v : Fin (m + 1) → X.H, extDeriv B x v = ∫ x' in X.cone, ∑ i : Fin (m + 1),
        ((-1 : ℂ) ^ (i : ℕ)) • fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x') x (v i)

def StokesCP : Prop := ArtinGalois.Z.GamInt → ForallSetups fun K _ _ N X => ∀ P : ℕ, ∃ r : ℝ, ∀ t c : ℝ, r < t → 0 < c →
  ∀ G : X.H → X.δ → ℂ, ContDiffOn ℝ 1 G X.cone →
    (∃ C : ℝ, ∀ x' ∈ X.cone, ‖G x'‖ ≤ C * X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ∧
      ‖fderiv ℝ G x'‖ ≤ C * X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) →
    ∀ w : X.H, IntegrableOn (fun x' => fderiv ℝ G x' w) X.cone ∧ ∫ x' in X.cone, fderiv ℝ G x' w = 0

def KernelWedgeLeibnizPointwise : Prop := KerBdS → ArtinGalois.Z.GamInt → ForallSetups fun K _ _ N X => ∀ M : ℕ, ∃ (P : ℕ) (r : ℝ), ∀ s : ℂ, r < s.re →
  ∀ m (Ω : TwoVariableForm X m), (∀ a, ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) → TwoVariableFormGrowth X M Ω → ∀ a, ∀ x ∈ X.cone,
    ∀ v : Fin (m + 1) → X.H, IntegrableOn (kernelIntegrand X s (raw X (dΩ X Ω)) x a v) X.cone ∧ ∃ c : ℝ, 0 < c ∧
      ∃ G : X.ι → X.H → X.δ → ℂ, (∀ j, ContDiffOn ℝ 1 (G j) X.cone) ∧
        (∀ j, ∃ C : ℝ, ∀ x' ∈ X.cone,
          ‖G j x'‖ ≤ C * X.sz x' ^ P * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ∧
          ‖fderiv ℝ (G j) x'‖ ≤ C * X.sz x' ^ P * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) ∧
        ∀ x' ∈ X.cone, ∑ i : Fin (m + 1),
          ((-1 : ℂ) ^ (i : ℕ)) • fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x') x (v i) =
        kernelIntegrand X s (raw X (dΩ X Ω)) x a v x' - ∑ j, fderiv ℝ (G j) x' (X.e j)

def KernelWedgeFibreStokes : Prop := ArtinGalois.Z.DifferentialFormLemmas → ArtinGalois.Z.GamInt → KerBdS → ForallSetups fun K _ _ N X => ∀ M : ℕ, ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  ∀ m (Ω : TwoVariableForm X m), (∀ a, ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) → TwoVariableFormGrowth X M Ω → ∀ a, ∀ x ∈ X.cone,
    ∀ v : Fin (m + 1) → X.H, IntegrableOn (kernelIntegrand X s (raw X (dΩ X Ω)) x a v) X.cone ∧
      ∫ x' in X.cone, ∑ i : Fin (m + 1),
        ((-1 : ℂ) ^ (i : ℕ)) • fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x') x (v i) =
      coneKernelIntegral X s (raw X (dΩ X Ω)) x a v

def KernelIntegralEquivariant : Prop := ForallSetups fun K _ _ N X => ∀ (s : ℂ) m (Ω : TwoVariableForm X m), IsEqv2 X Ω → ∀ x ∈ X.cone, ∀ a (v : Fin m → X.H),
  (∀ g, coneKernelIntegral X s (raw X Ω) (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) =
    X.ρ false g *ᵥ coneKernelIntegral X s (raw X Ω) x a v) ∧
  (∀ u ∈ X.U, coneKernelIntegral X s (raw X Ω) x (a * u) v = coneKernelIntegral X s (raw X Ω) x a v) ∧
  (∀ r : ℝ, 0 < r → coneKernelIntegral X s (raw X Ω) (r • x) a (r • v) = coneKernelIntegral X s (raw X Ω) x a v) ∧
  (∀ i, v i = x → coneKernelIntegral X s (raw X Ω) x a v = 0)

def HomotopyFormulaOfSegmentHomotopy : Prop := GindikinIntegrableOfGamma → SegmentHomotopyFormula → SegmentHomotopyEquivariant → SegmentHomotopyGrowth → KerBdS → FibreIntegralDifferentiation → KernelWedgeLeibnizPointwise → StokesCP → KernelIntegralEquivariant → ArtinGalois.Z.HomotopyFormulaOfDerivativeGrowth
end ArtinGalois.ConeSegmentHomotopy
