import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertObjects
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def IsNormalizedLocalFactors (x : LocalCorrespondence.LF) (P Pd ε : ℂ → ℂ) : Prop :=
  (∃ p : Polynomial ℂ, p.coeff 0 = 1 ∧ ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) ∧
  (∃ p : Polynomial ℂ, p.coeff 0 = 1 ∧ ∀ s, Pd s = p.eval ((x.q : ℂ) ^ (-s))) ∧
  ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, ε s = c * ((x.q : ℂ) ^ (-s)) ^ j

namespace QL
variable (Q : QL G) {n : ℕ}
def inertSuperdiagonalCharacter (u : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  (Q.Dx.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u i j else 0) : ℂ)
def absDetPow {r : ℕ} (a : Q.x.G r) (z : ℂ) : ℂ := ((‖a.val.det‖ : ℝ) : ℂ) ^ z
def s0 (n r : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i.val < r then (if j.val = i.val + (n - r) then 1 else 0)
  else if n - r ≤ i.val then (if i.val = j.val + (n - r) then 1 else 0)
  else if i = j then 1 else 0
def ul (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0
abbrev InertMiddleCoordinates (n r : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2 ∧ r ≤ p.1.val ∧ p.2.val < n - r}
abbrev OffBlockIndex (n r : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ ¬ p.2.val < r ∧ ¬ n - r ≤ p.1.val ∧ ¬ (r ≤ p.1.val ∧ p.2.val < n - r)}
def yU (n r : ℕ) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < n - r then Q.δv * Q.e.f (bM ⟨(i, j), h.1, h'.1, h'.2⟩)
      else bF ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
  else 0
def InertSliceIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Q.x.G r) : ℂ :=
  Q.absDetPow a (((n : ℂ) - r - 1) / 2) * ∫ b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K),
    Φ (Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r b.1 b.2)) * conj (Q.inertSuperdiagonalCharacter (Q.yU n r b.1 b.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dx.dx))
def uK (b : Tri n → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0
def slice (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ) (W' : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun a : Q.x.G r => ∫ b : Tri r → Q.x.K,
    LocalCorrespondence.ev (fun a' : Q.x.G r => if ‖a'.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a' * W' a' * Q.absDetPow a' s else 0)
      (Q.uK b * a.val) ∂Measure.pi fun _ => Q.Dx.dx
def IsSliceWhittakerSum (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (s J : ℂ) : Prop :=
  ∃ Wt : ℤ → Q.x.G (r' + 1) → ℂ, (∀ t, Wt t ∈ σ'.Wh Q.Dx.ψ⁻¹ ∧
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, Q.kirillovProduct₂ W' (Wt t) = Q.slice n (r' + 1) Φ t W' s) ∧ HasSum (fun t => conj (Wt t 1)) J
def KirillovPositiveInvariant {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) : Prop :=
  σ'.Generic ∧ (∀ W ∈ σ'.Wh Q.Dx.ψ⁻¹, W ≠ 0 → 0 < (Q.kirillovProduct₂ W W).re) ∧
    ∀ g, ∀ W ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ W₁ ∈ σ'.Wh Q.Dx.ψ⁻¹, Q.kirillovProduct₂ (Q.tr g W) (Q.tr g W₁) = Q.kirillovProduct₂ W W₁
def conjugateGL (g : Q.x.G n) : Q.x.G n := Matrix.GeneralLinearGroup.map Q.σ.toRingHom g
def IsCDual {r : ℕ} (σ σs : LocalCorrespondence.Irr Q.x r) : Prop :=
  ∃ B : σ.V →ₗ[ℂ] σs.V →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g a b, B (σ.π g a) (σs.π (Q.conjugateGL g) b) = B a b
def flickerIntegral {r' : ℕ} (W' : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G (r' + 1) => LocalCorrespondence.ev W' (Q.up h.val) * Fs (h.val (Fin.last r')) *
    ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ (z / 2)
def dualFlickerIntegral {r' : ℕ} (W' : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  Q.flickerIntegral (LocalCorrespondence.tilde W') (LocalCorrespondence.hat Q.Dy Fs) z
def AsI {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) : Set ((ℂ → ℂ) × (ℂ → ℂ)) :=
  {Ψ | ∃ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∃ Fs : (Fin (r' + 1) → Q.y.K) → ℂ, IsLocallyConstant Fs ∧ HasCompactSupport Fs ∧
    Ψ = (Q.flickerIntegral W' Fs, Q.dualFlickerIntegral W' Fs)}
def LAs {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (z : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalFactors Q.y (Q.AsI σ') P Pd ε ∧ IsNormalizedLocalFactors Q.y P Pd ε then 1 / h.choose z else 0
def gamAs {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (z : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalFactors Q.y (Q.AsI σ') P Pd ε ∧ IsNormalizedLocalFactors Q.y P Pd ε then
    h.choose_spec.choose_spec.choose z * h.choose z / h.choose_spec.choose (1 - z) else 0
def Lam (εf : LocalCorrespondence.EpsilonFactorFunction) (lam : ℂ) : Prop :=
  ∃ (D' : LocalCorrespondence.Ms Q.x) (U : LocalCorrespondence.WD Q.y 2) (V : LocalCorrespondence.WD Q.x 1), (∀ b, D'.ψ b = Q.Dy.ψ (Q.e.tr b)) ∧
    (∀ w, V.ρ w = 1) ∧ V.N = 0 ∧ LocalCorrespondence.WD.IsInd (fun _ : Unit => Q.e) (fun _ => V) U ∧
    lam = εf Q.y Q.Dy.ψ U.tr / εf Q.x D'.ψ V.tr
def inertProportionalityFactor (c : Fin 3 → kˣ) (j : ℤ) (lam : ℂ) (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  ((‖algebraMap k Q.x.K (c 0)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((‖algebraMap k Q.x.K (c 1)‖ : ℝ) : ℂ) ^ s *
    (ωP (Units.map (algebraMap k Q.x.K).toMonoidHom (c 2)) : ℂ) * lam ^ j
end QL

def rankinSelbergGamma {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε then
    h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s) else 0

structure Fam {G : Glob F k} (Q : QL G) (m : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [cpt : CompactSpace Ω]
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  τ : Ω → LocalCorrespondence.Irr Q.x (m + 1)
  temp : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o, (r Q.x (m + 1) (τ o)).IsTemperedParameter
  W : Ω → Q.x.G (m + 1) → ℂ
  wh : ∀ o, W o ∈ (τ o).Wh Q.Dx.ψ
  one : ∀ o, W o 1 = 1
  level : ∃ V ∈ 𝓝 (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), ∀ o (g h : Q.x.G (m + 1)), h.val ∈ V →
    W o (g * h) = W o g ∧ ∀ s, Φ (Q.act s h.val) = Φ s
  meas : ∀ g, Measurable (fun o => W o g)
  gmeas : ∀ (r : ℕ) (σ' : LocalCorrespondence.Irr Q.x r) (s : ℂ), Measurable (fun o => rankinSelbergGamma Q.Dx (τ o) σ' s)
  f : Ω → ℂ
  fmeas : Measurable f ∧ ∃ C, ∀ o, ‖f o‖ ≤ C
  integ : ∀ g, Integrable (fun o => f o * W o g) μ
  mean : ∀ g, Q.InertWhittakerOfTestFunction Φ g = ∫ o, f o * W o g ∂μ
attribute [instance] Fam.top Fam.cpt Fam.ms

namespace QL
variable (Q : QL G) {n : ℕ}
def nLow (n r l : ℕ) (X : Fin l × Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else if h : r ≤ i.val ∧ i.val < r + l ∧ c.val < r then X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩) else 0
def nRow (n r j : ℕ) (x : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else if h : i.val + 1 = j ∧ c.val < r then x ⟨c.val, h.2⟩ else 0
def nCol (n r j : ℕ) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else if h : c.val = j ∧ i.val < r then z ⟨i.val, h.2⟩ else 0
def LowerUnipotentWhittakerIntegral (n r j : ℕ) (W : Q.x.G n → ℂ) : ℂ :=
  ∫ X : Fin (j - r) × Fin r → Q.x.K, LocalCorrespondence.ev W (Q.nLow n r (j - r) X) ∂Measure.pi fun _ => Q.Dx.dx
def trM (M : Matrix (Fin n) (Fin n) Q.x.K) (W : Q.x.G n → ℂ) : Q.x.G n → ℂ := fun g => LocalCorrespondence.ev W (g.val * M)
def ww (n r : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if n - r ≤ i.val then (if i.val = c.val + (n - r) then 1 else 0) else (if c.val = i.val + r then 1 else 0)
end QL

open QL

def LAsSplit {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (σw σwb : LocalCorrespondence.Irr x r) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σw σwb P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε then 1 / h.choose s else 0
def gamAsSplit {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (σw σwb : LocalCorrespondence.Irr x r) (s : ℂ) : ℂ := rankinSelbergGamma D σw σwb s

namespace QL
variable (Q : QL G)
def ExtEta (χ : Q.x.Kˣ →* ℂˣ) : Prop := ∀ a : Q.y.Kˣ, (χ (Units.map Q.e.f.toMonoidHom a) : ℂ) =
  if ∃ b : Q.x.K, b * Q.σ b = Q.e.f a then 1 else -1
def LAsMinus {r' : ℕ} (σ : LocalCorrespondence.Irr Q.x (r' + 1)) (χ : Q.x.Kˣ →* ℂˣ) (σχ : LocalCorrespondence.Irr Q.x (r' + 1)) (s : ℂ) : ℂ :=
  if Q.ExtEta χ ∧ σ.IsDetCharacterTwist χ σχ then Q.LAs σχ s else 0
end QL
end ArtinGalois.EllipticWhittakerLocal
