import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Bump
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.EulerProduct
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.Tempered
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

def htAt {K : Type} [NormedField K] (ξ : Matrix (Fin r) (Fin r) K) : ℝ :=
  sSup ((fun A => ‖(ξ + A).det‖) '' {A | ∀ i j, ‖A i j‖ ≤ 1})
def htInf (ξ : Mat r r E) : ℝ := ∏ w : InfinitePlace E, htAt (ξ.map fun x => x.1 w) ^ w.mult
def ht (ξ : Mat r r E) : ℝ := htInf ξ * ∏ᶠ v : Place E, htAt (ξ.map (ev v))
def hts (ξ : ℕ → Mat r r E) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ht (ξ i)
def ordAt {v : Place E} (x : Loc v) : ℤ := -WithZero.log (Valued.v x)
def chi (c : Place E → ℂ) (x : GA r E) : ℂ := ∏ᶠ v, c v ^ (ordAt (ev v x.1.det)).toNat
def Bump (φ : RealMat r r E → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x ∈ tsupport φ, IsUnit (of x.curry)
def ker (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (ξ : Mat r r E) (x : GA r E) : ℂ :=
  cellTest φ ∅ 1 0 x.1 * psi (ξ * x.1).trace * chi c x * power R x
def act (k f : GA r E → ℂ) (g : GA r E) : ℂ := ∫ x, k x * f (g * x) ∂.haar
def convolutionOperatorL2 (k : GA r E → ℂ) : Spectral.Op r E := Classical.epsilon fun A => ∀ w, A w = ∫ x, k x • Spectral.right x w ∂.haar
def ops (a : ℕ → Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (ξ : ℕ → Mat r r E) : ℕ → (GA r E → ℂ) → GA r E → ℂ
  | 0, f => f
  | i + 1, f => ops a φ R ξ i (act (ker (a i) φ R (ξ i)) f)
def Bc (f : GA r E → ℂ) : Prop := Continuous f ∧ ∃ C, ∀ g, ‖f g‖ ≤ C
def Aut (f : GA r E → ℂ) : Prop := Bc f ∧ ∀ γ g, f (global γ * g) = f g
def IsUniformlyBoundedBy (f : GA r E → ℂ) (C : ℝ) : Prop := ∀ g, ‖f g‖ ≤ C
def wt (j : ℝ) (g : GA r E) : ℂ := Spectral.tentFunction₈ 1 (detPos g - j)
def wtL (j : ℝ) : Spectral.Op r E := Spectral.weight ((Spectral.tentFunction₈ 1).compContinuous ⟨(· - j), by fun_prop⟩)
def n2 (f : GA r E → ℂ) : ℝ≥0∞ := eLpNorm f 2 (vol r E)
def Bdd (a : ℕ → Place E → ℂ) : Prop := ∀ i v, ‖a i v‖ ≤ 1
def IsSmall (n : ℕ) (θ : ℝ) (P : (ℕ → Mat r r E) → ℝ → ℝ → Prop) : Prop :=
  ∃ B : ℝ, ∀ σ ≥ (0 : ℝ), ∃ C > 0, ∀ ξ x, P ξ x (C * hts ξ n ^ (θ * σ + B) * Real.exp (-σ * |x|))

variable (E) in
structure St_ht : Prop where
  fin (r : ℕ) (ξ : Mat r r E) (v : Place E) : 1 ≤ htAt (ξ.map (ev v)) ∧ (∀ i j, ‖ev v (ξ i j)‖ ≤ htAt (ξ.map (ev v))) ∧
    ((∀ i j, ‖ev v (ξ i j)‖ ≤ 1) → htAt (ξ.map (ev v)) = 1)
  inf (r : ℕ) (ξ : Mat r r E) : 1 ≤ htInf ξ ∧ ‖realMat ξ‖ ≤ htInf ξ
  det (K : Type) [NormedField K] (r : ℕ) (ξ A : Matrix (Fin r) (Fin r) K) (t : K) : 1 ≤ ‖t‖ → (∀ i j, ‖A i j‖ ≤ ‖t‖) →
    ‖(ξ + A).det‖ ≤ (3 * ‖t‖) ^ r * htAt ξ
  move (r : ℕ) (D : ℕ) (Ω : Set (GA r E)) : D ≠ 0 → IsCompact Ω → ∃ C : ℝ, ∀ κ ∈ Ω, ∀ κ' ∈ Ω, ∀ ξ A : Mat r r E, Fits D A →
    ht (κ.1 * (ξ + A) * κ'.1) ≤ C * (1 + ‖realMat A‖) ^ (r * Module.finrank ℚ E) * ht ξ
  block (r r' D : ℕ) : D ≠ 0 → ∃ C : ℝ, ∀ (ξ : Mat r r E) (ξ' : Mat r' r' E) A (A' : Mat r' r E), Fits D A' →
    ht ξ * ht ξ' ≤ C * (1 + ‖realMat A'‖) ^ ((r + r') * Module.finrank ℚ E) * ht (blocks ξ A A' ξ')
  one (r D : ℕ) : D ≠ 0 → ∃ C : ℝ, ∀ (c : E) (M : ℝ) (y b : Fin r → Adele E), c ≠ 0 → algebraMap E _ c ∈ cube E M →
    (∀ i, algebraMap E _ c * y i ∈ cube E M ∧ D * b i ∈ integral E) →
    ht (vecMulVec y b) ≤ C * (M * (1 + ‖fun i => arch (b i)‖)) ^ Module.finrank ℚ E

structure Good (C : ℝ) (k : GA r E → ℂ) : Prop where
  continuous : Continuous k
  mass : ∫⁻ x, ‖k x‖ₑ ∂.haar ≤ .ofReal C
  level : ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, k (κ * x) = k x ∧ k (x * κ) = k x
  low (x : GA r E) : k x ≠ 0 → -C ≤ detPos x
  compact (t : ℝ) : ∃ Ω, IsCompact Ω ∧ ∀ x, k x ≠ 0 → detPos x ≤ t → x ∈ Ω

variable (E) in
def St_ker : Prop := ∀ r ≥ 1, ∀ n ≥ 1, ∀ (φ : RealMat r r E → ℂ) (R : ℝ), Bump φ → r < R → ∃ C, ∀ a ξ, Bdd a →
  (∀ i, Good C (ker (a i) φ R (ξ i))) ∧ ∃ k : GA r E → ℂ, Good C k ∧ ∀ f, Bc f → ∀ w : ℂ, 0 ≤ w.re → ops a φ (R + w) ξ n f = act (fun x => power w x * k x) f
variable (E) in
def St_act : Prop := ∀ r (k : GA r E → ℂ), Integrable k .haar → ‖convolutionOperatorL2 k‖ ≤ ∫ x, ‖k x‖ ∂.haar ∧ star (convolutionOperatorL2 k) = convolutionOperatorL2 (fun x => conj (k x⁻¹)) ∧
  ∀ f, Bc f → Bc (act k f) ∧ ∀ w, Spectral.Rep w f → Spectral.Rep (convolutionOperatorL2 k w) (act k f)

def InClass (α : Place E → Fin r → ℂ) (f : GA r E → ℂ) : Prop :=
  (∃ S, IsForm S α f) ∧ ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ g, f (g * κ) = f g
def pol (β : Multiset ℂ) (X : ℂ) : ℂ := (β.map (1 - · * X)).prod
def placeNormNegPow (v : Place E) (s : ℂ) : ℂ := (pnorm v : ℂ) ^ (-s)
def eulerTw (c : Place E → ℂ) (β : Place E → Multiset ℂ) (s : ℂ) : ℂ := ∏' v, (pol (β v) (c v * placeNormNegPow v s))⁻¹
abbrev Mv (r : ℕ) (v : Place E) := Fin r → Fin r → Loc v

section
variable {v : Place E}
def intAt (F : GL (Fin r) (Loc v) → ℂ) : ℂ := (volume.real {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1})⁻¹ •
  ∫ x : Mv r v, if h : IsUnit (of x) then (‖(of x).det‖ ^ r)⁻¹ • F h.unit else 0
def ft (Ψ : Mv r v → ℂ) (y : Mv r v) : ℂ := ∫ x, Ψ x * psi (adeleAt v (-(of x * of y).trace))
def zl (e : ℤ) (Ψ : Mv r v → ℂ) (X : ℂ) (f : GA r E → ℂ) (g : GA r E) : ℂ :=
  intAt fun x => Ψ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ) * f (g * matrixAt v (x ^ e))
def IsLocalZetaExpansion (β : Multiset ℂ) (Ψ : Mv r v → ℂ) (f : GA r E → ℂ) (Y : ℤ →₀ GA r E → ℂ) : Prop :=
  ∀ X : ℂ, X ≠ 0 → ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1 → pol β X • zl 1 Ψ X f = Y.sum fun e y => X ^ e • y
def yl (β : Multiset ℂ) (Ψ : Mv r v → ℂ) (X : ℂ) (f : GA r E → ℂ) : GA r E → ℂ := (Classical.epsilon (IsLocalZetaExpansion β Ψ f)).sum fun e y => X ^ e • y
variable (v)
def truncatedLocalMatrixCharacter (ξ : Mat r r E) (x : Mv r v) : ℂ := if ‖x‖ ≤ 1 then psi (adeleAt v (ξ.map (ev v) * of x).trace) else 0
structure IsLocal (α : Place E → Fin r → ℂ) (β : Multiset ℂ) (g : ℂ → ℂ) : Prop where
  roots : β.card ≤ r ∧ ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v
  poly (Ψ : Mv r v → ℂ) (f : GA r E → ℂ) : IsStep Ψ → InClass α f → ∃ Y, IsLocalZetaExpansion β Ψ f Y ∧ ∀ e, InClass α (Y e)
  kernel (Ψ : Mv r v → ℂ) : IsStep Ψ → ∃ Y : ℤ →₀ GL (Fin r) (Loc v) → ℂ, (∀ e, IsStep (Y e)) ∧ ∀ f X x₀, InClass α f →
    yl β Ψ X f x₀ = Y.sum fun e y => X ^ e * intAt fun x => y x * f (x₀ * matrixAt v x)
  unit (f : GA r E → ℂ) (b : Fin r → ℂ) (X : ℂ) : InClass α f → HasSatake v f b → yl β (truncatedLocalMatrixCharacter v 0) X f = f
  shape : ∃ (c : ℂ) (δ : ℤ), c ≠ 0 ∧ ∀ X ≠ 0, g X = c * X ^ δ * pol (β.map conj) (pnorm v * X)⁻¹
  equation (Ψ : Mv r v → ℂ) (f : GA r E → ℂ) (X : ℂ) : IsStep Ψ → InClass α f → (pnorm v : ℝ) ^ r ≤ ‖X‖ → yl β Ψ X f = g X • zl (-1) (ft Ψ) (pnorm v * X)⁻¹ f
end

def zInf (φ : RealMat r r E → ℂ) (s : ℂ) (f : GA r E → ℂ) (g : GA r E) : ℂ :=
  ∫ x in ((unitsOff r ∅ : Subgroup (GA r E)) : Set (GA r E)), φ (realMat x.1) * power (s + (r - 1) / 2) x * f (g * Spectrum.archGL (compArch x)) ∂.haar
def archMatrixCharacterTwist (φ : RealMat r r E → ℂ) (ξ : Mat r r E) (x : RealMat r r E) : ℂ := φ x * Real.fourierChar (tr (ξ.map arch * of x.curry).trace)
def FarRight (P : ℂ → Prop) : Prop := ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → P s
def FinOrder (J : ℂ → ℂ) : Prop := Differentiable ℂ J ∧ ∀ A : ℝ, ∃ C ρ : ℝ, ∀ s : ℂ, |s.re| ≤ A → ‖J s‖ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ)
def IsStd (β : Place E → Multiset ℂ) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ AnalyticOnNhd ℂ L {s | s.re < 0} ∧ FarRight fun s => L s = eulerTw 1 β s
def Beside (θ : ℝ) (k : ℕ) (s s' : ℂ) : Prop := -θ * k ≤ s'.re ∧ s'.re ≤ s.re ∧ |s'.im - s.im| ≤ 1
def Growth (a : ℕ → Place E → ℂ) (n : ℕ) (θ : ℝ) (k : ℕ) (C : ℝ) (β : Place E → Multiset ℂ) : Prop :=
  ∃ Λ L, FinOrder Λ ∧ IsStd β L ∧ (FarRight fun s => Λ s = ∏ i ∈ Finset.range n, eulerTw (a i) β s) ∧
    ∀ s : ℂ, s.re = 1 / 2 - k → ∃ s', Beside θ k s s' ∧ ‖Λ s‖ ≤ C * ‖L s'‖ ^ n

section
variable (a : ℕ → Place E → ℂ) (n : ℕ) (θ : ℝ) (r : ℕ) (𝒜 : Set (Place E → Fin r → ℂ))
def Hyp : Prop := ∀ᶠ k in atTop, ∃ C, ∀ α ∈ 𝒜, ∀ f : GA r E → ℂ, InClass α f → f ≠ 0 →
  ∃ (β : Place E → Multiset ℂ) (g : Place E → ℂ → ℂ), (∀ v, IsLocal v α (β v) (g v)) ∧ Growth a n θ k C β
def Continued : Prop := ∀ φ : RealMat r r E → ℂ, Bump φ → ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∃ C : ℝ, ∀ ξ, ∀ α ∈ 𝒜, ∀ f g, InClass α f → IsUniformlyBoundedBy f 1 →
  ∃ J, FinOrder J ∧ (FarRight fun s => J s = ops a φ (s + (r - 1) / 2) ξ n f g) ∧ ∀ s : ℂ, s.re = 1 / 2 - k → ‖J s‖ ≤ C * hts ξ n ^ (θ * k + B)
def CuspBound : Prop := ∀ (φ : RealMat r r E → ℂ) (R : ℝ) (η : ℝ → ℂ), Bump φ → r < R → ContDiff ℝ ∞ η → HasCompactSupport η →
  IsSmall n θ fun ξ x ε => ∀ α ∈ 𝒜, ∀ f, InClass α f → IsUniformlyBoundedBy f 1 → ∀ g, ‖ops a φ R ξ n (fun y => η (detPos y - detPos g - x) * f y) g‖ ≤ ε
end

instance (priority := high) measGL (v : Place E) : MeasurableSpace (GL (Fin r) (Loc v)) := borel _
instance borelGL (v : Place E) : BorelSpace (GL (Fin r) (Loc v)) := ⟨rfl⟩
def muAt (r : ℕ) (v : Place E) : Measure (GL (Fin r) (Loc v)) := (volume {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1})⁻¹ •
  ((volume : Measure (Mv r v)).withDensity fun x => (‖(of x).det‖ₑ ^ r)⁻¹).comap fun x => of.symm x.1

section
variable (E)
structure St_haar : Prop where
  haar (r : ℕ) (v : Place E) : (muAt r v).IsHaarMeasure ∧ (muAt r v).IsMulRightInvariant ∧ (muAt r v).IsInvInvariant ∧ SigmaFinite (muAt r v)
  one (r : ℕ) (v : Place E) : muAt r v (maximalCompact r v) = 1
  int (r : ℕ) (v : Place E) (F : GL (Fin r) (Loc v) → ℂ) : intAt F = ∫ x, F x ∂muAt r v
  le (r : ℕ) (v : Place E) (F : Mv r v → ℝ≥0∞) : ∫⁻ x, F (of.symm x.1) * ‖x.1.det‖ₑ ^ r ∂muAt r v ≤ 2 ^ r * ∫⁻ x, F x
  split (r : ℕ) (v : Place E) : MeasurePreserving (fun p : GA r E × GL (Fin r) (Loc v) => p.1 * matrixAt v p.2)
    ((Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)) .haar
structure St_class : Prop where
  zero (r : ℕ) (α : Place E → Fin r → ℂ) (T : Finset (Place E)) : InClass α 0 ∧ IsForm T α 0
  lin (r : ℕ) (α : Place E → Fin r → ℂ) (c : ℂ) (f f' : GA r E → ℂ) : (InClass α f → InClass α f' → InClass α (c • f + f')) ∧
    ∀ T, IsForm T α f → IsForm T α f' → IsForm T α (c • f + f')
  act (r : ℕ) (α : Place E → Fin r → ℂ) (k f : GA r E → ℂ) : Continuous k → HasCompactSupport k →
    (∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, k (κ * x) = k x) → InClass α f → InClass α (act k f)
  inf (r : ℕ) (α : Place E → Fin r → ℂ) (φ : RealMat r r E → ℂ) (s : ℂ) (f : GA r E → ℂ) : Bump φ → InClass α f →
    InClass α (zInf φ s f) ∧ ∀ T, IsForm T α f → IsForm T α (zInf φ s f)
  loc (r : ℕ) (α : Place E → Fin r → ℂ) (v : Place E) (y : GL (Fin r) (Loc v) → ℂ) (f : GA r E → ℂ) : IsStep y → InClass α f →
    InClass α (fun g => intAt fun x => y x * f (g * matrixAt v x)) ∧
    ∀ T, v ∈ T → IsForm T α f → IsForm T α fun g => intAt fun x => y x * f (g * matrixAt v x)
  twist (r : ℕ) (α : Place E → Fin r → ℂ) (s : ℂ) (f : GA r E → ℂ) : s.re = 0 → InClass α f →
    InClass (fun v i => placeNormNegPow v s * α v i) fun g => power s g * f g
def St_fin : Prop := ∀ r ≥ (1 : ℕ), ∀ U : ℝ, ∃ (c : Place E → ℝ) (C : ℝ), (∀ v, 1 ≤ c v) ∧ (∀ T : Finset _, ∏ v ∈ T, c v ≤ C) ∧
  ∀ v α β g (s' : ℂ), IsLocal v α β g → -s'.re ∈ Set.Icc ((r : ℝ) + 2) U → g (placeNormNegPow v s') ≠ 0 ∧ ∀ (ξ : Mat r r E) X f A, ‖X‖ ≤ ‖placeNormNegPow v s'‖ →
    InClass α f → IsUniformlyBoundedBy f A → IsUniformlyBoundedBy (yl β (truncatedLocalMatrixCharacter v ξ) X f) (c v * ‖g (placeNormNegPow v s')‖ * htAt (ξ.map (ev v)) ^ ((r + 1) / 2 - s'.re) * A)
def St_euler : Prop := ∀ r ≥ 1, ∃ σ : ℝ, ∀ α (β : Place E → Multiset ℂ) (g : Place E → ℂ → ℂ) T f φ (Ψ : ∀ v : Place E, Mv r v → ℂ) (c : Place E → ℂ) (s : ℂ),
  (∀ v, IsLocal v α (β v) (g v) ∧ IsStep (Ψ v) ∧ ‖c v‖ ≤ 1) → InClass α f → IsForm T α f → Bump φ → (∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) →
  (c = 1 ∨ ∀ v x, Ψ v x ≠ 0 → ‖x‖ ≤ 1) → σ < s.re →
  act (fun x => φ (realMat x.1) * (∏ᶠ v, Ψ v fun i j => ev v (x i j)) * chi c x * power (s + (r - 1) / 2) x) f =
    eulerTw c β s • zInf φ s (T.toList.foldr (fun v => yl (β v) (Ψ v) (c v * placeNormNegPow v s)) f)
def St_poisson : Prop := ∀ r ≥ 1, ∀ (Φ : Mat r r E → ℂ) f g (w : ℂ), IsBruhat Φ → (∀ X, X.det = 0 → Φ X = 0 ∧ hat Φ X = 0) → Aut f →
  (r < w.re → Grand.Jacquet.op Φ w f g = act (fun x => Φ x.1 * power w x) f g) ∧
  (w.re < 0 → Grand.Jacquet.op Φ w f g = ∫ x, hat Φ x.1 * power (r - w) x * f (g * x⁻¹) ∂.haar)
def St_tensor : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (φ : RealMat r r E → ℂ) (Ψ : ∀ v : Place E, Mv r v → ℂ) (Φ : Mat r r E → ℂ), Bump φ → (∀ v, IsStep (Ψ v)) →
  (∀ᶠ v in cofinite, Ψ v = truncatedLocalMatrixCharacter v 0) → (∀ X, Φ X = φ (realMat X) * ∏ᶠ v, Ψ v fun i j => ev v (X i j)) →
  IsBruhat Φ ∧ ∀ Y, hat Φ Y = c * (∫ x, archMatrixCharacterTwist φ (-Y) x) * ∏ᶠ v, ft (Ψ v) fun i j => ev v (Y i j)
def St_inf : Prop := ∀ r ≥ 1, ∃ B : ℝ, ∀ (φ : RealMat r r E → ℂ) θ, Bump φ → ∀ᶠ k : ℕ in atTop, ∃ C : ℝ,
  ∀ α (β : Place E → Multiset ℂ) (g : Place E → ℂ → ℂ) L T f A ξ (s s' : ℂ), (∀ v, IsLocal v α (β v) (g v)) → IsStd β L → InClass α f → IsForm T α f → IsUniformlyBoundedBy f A →
    T.Nonempty → (∀ v ∉ T, SelfDual (localAdditiveCharacter₂ 1 v)) → s.re = 1 / 2 - k → Beside θ k s s' →
    IsUniformlyBoundedBy ((L s' * ∏ v ∈ T, g v (placeNormNegPow v s')) • zInf (archMatrixCharacterTwist φ ξ) s f) (C * htInf ξ ^ (B - s'.re) * A)
def Each (P : (ℕ → Place E → ℂ) → ℕ → ℝ → ℕ → Prop) : Prop := ∀ a, Bdd a → ∀ n ≥ 1, ∀ θ ≥ 1, ∀ r ≥ 1, P a n θ r
def St_cont : Prop := Each E fun a n θ r => ∀ 𝒜, Hyp a n θ r 𝒜 → Continued a n θ r 𝒜
def St_line : Prop := Each E fun a n θ r => ∀ 𝒜, Continued a n θ r 𝒜 → CuspBound a n θ r 𝒜
end

def IsParabolicAutomorphicFunction (f : GA (r + r') E → ℂ) : Prop :=
  Bc f ∧ (∀ (t : Rad r r' E) g, f (radical t * g) = f g) ∧ ∀ (γ : GL (Fin r) E) (δ : GL (Fin r') E) g, f (levi (global γ, global δ) * g) = f g
def nj (j j' : ℝ) (F : Levi r r' E → ℂ) : ℝ≥0∞ := eLpNorm (fun m => wt j m.1 * wt j' m.2 * F m) 2 ((vol r E).prod (vol r' E))
def nP (f : GA (r + r') E → ℂ) : ℝ≥0∞ := ⨆ g, nj 0 0 fun m : Levi r r' E => f (levi m * g)
def IsIwasawa (Ω : Set (GA (r + r') E)) : Prop := IsCompact Ω ∧ Ω ⊆ (unitsOff (r + r') ∅ : Subgroup (GA (r + r') E)) ∧
  (∀ g, ∃ (m : Levi r r' E) (t : Rad r r' E), ∃ κ ∈ Ω, g = levi m * radical t * κ) ∧ ∃ ν : Measure (GA (r + r') E), IsFiniteMeasure ν ∧ ν Ωᶜ = 0 ∧
  (((Measure.haar.prod .haar).prod volume).prod ν).map (fun p : (Levi r r' E × Rad r r' E) × _ => levi p.1.1 * radical p.1.2 * p.2) = .haar

section
variable (a : ℕ → Place E → ℂ) (n : ℕ) (θ : ℝ) (r r' : ℕ)
def Tail : Prop := ∀ (φ : RealMat r r E → ℂ) (R : ℝ), Bump φ → r < R → ∃ B : ℝ, ∀ σ ≥ (0 : ℝ), ∃ C : ℝ, ∀ ξ j f, Aut f →
  n2 (wt j * ops a φ R ξ n f) ≤ .ofReal (C * hts ξ n ^ (θ * σ + B)) * n2 fun g => Real.exp (-σ * |detPos g - j|) * f g
def SmallOn (M : Submodule ℂ (Spectral.L2 r E)) : Prop := ∀ (φ : RealMat r r E → ℂ) (R : ℝ), Bump φ → r < R → IsSmall n θ fun ξ x ε =>
  ∀ j, ∀ w ∈ M, ‖wtL j (((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod (wtL (j + x) w))‖ ≤ ε * ‖w‖
def SmallP : Prop := ∀ (φ : RealMat (r + r') (r + r') E → ℂ) (R : ℝ), Bump φ → r + r' < R → IsSmall n θ fun ξ x ε =>
  ∀ j f, IsParabolicAutomorphicFunction f → nP (wt j * ops a φ R ξ n (wt (j + x) * f)) ≤ .ofReal ε * nP f
end

def HilbertSpaceMomentBound : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (D : H →L[ℂ] H) (ε : ℝ) (Y Y' : Set H), 0 < ε →
  (Submodule.span ℂ Y')ᗮ = ⊥ → (∀ y ∈ Y, ∀ y' ∈ Y', ∃ C, ∀ m : ℕ, ‖⟪y', ((star D * D) ^ m) y⟫_ℂ‖ ≤ C * ε ^ m) →
  ∀ w ∈ (Submodule.span ℂ Y).topologicalClosure, ‖D w‖ ≤ √ε * ‖w‖

section
variable (E)
def St_total : Prop := ∀ r ≥ 1, Spectral.cusp r E ≤ (Submodule.span ℂ {w | ∃ (η : ℝ → ℂ) (α : Place E → Fin r → ℂ) (f : _),
  Continuous η ∧ HasCompactSupport η ∧ InClass α f ∧ Spectral.Rep w fun g => η (detPos g) * f g}).topologicalClosure
def St_cusp : Prop := Each E fun a n θ r => CuspBound a n θ r .univ → SmallOn a n θ r (Spectral.cusp r E)
def St_iwasawa : Prop := ∀ r ≥ 1, ∀ r' ≥ 1, ∃ Ω : Set (GA (r + r') E), IsIwasawa Ω
def St_descent : Prop := ∀ r ≥ 1, ∀ r' ≥ 1, ∀ (Ω : Set (GA (r + r') E)) φ, IsIwasawa Ω → Bump φ →
  ∃ (φ₁ : RealMat r r E → ℂ) (φ₂ : RealMat r' r' E → ℂ), Bump φ₁ ∧ Bump φ₂ ∧ ∀ (R A : ℝ) n, r + r' < R → 0 ≤ A → ∃ C : ℝ, ∀ a f j j' (Δ : ℝ), Bdd a → IsParabolicAutomorphicFunction f → 0 ≤ Δ →
    (∀ κ ∈ Ω, ∀ ξ₁ ξ₂, nj j j' (fun m => ops a φ₁ (R - r') ξ₁ n (fun m₁ => ops a φ₂ R ξ₂ n (fun m₂ => f (levi (m₁, m₂) * κ)) m.2) m.1) ≤
      .ofReal (Δ * (hts ξ₁ n * hts ξ₂ n) ^ A)) →
    ∀ κ ∈ Ω, ∀ ξ, nj j j' (fun m : Levi r r' E => ops a φ R ξ n f (levi m * κ)) ≤ .ofReal (C * Δ * hts ξ n ^ A)
def St_norm : Prop := ∀ r ≥ 1, ∀ r' ≥ 1,
  (∀ f : GA (r + r') E → ℂ, IsParabolicAutomorphicFunction f → nP f < ⊤ ∧ (∀ Ω, IsIwasawa Ω → nP f = ⨆ κ ∈ Ω, ⨆ j, ⨆ j', nj j j' fun m : Levi r r' E => f (levi m * κ)) ∧
    (∀ k, Integrable k .haar → IsParabolicAutomorphicFunction (act k f) ∧ nP (act k f) ≤ (∫⁻ x, ‖k x‖ₑ ∂.haar) * nP f) ∧ ∀ j, IsParabolicAutomorphicFunction (wt j * f) ∧ nP (wt j * f) ≤ nP f) ∧
  (∀ Ω : Set (GA (r + r') E), IsCompact Ω → ∃ C : NNReal, ∀ f, IsParabolicAutomorphicFunction f → ∫⁻ g in Ω, ‖f g‖ₑ ∂.haar ≤ C * nP f) ∧
  ∀ f : GA (r + r') E → ℂ, Aut f → IsParabolicAutomorphicFunction (Spectral.constant r f) ∧ (∀ j, Spectral.constant r (wt j * f) = wt j * Spectral.constant r f) ∧
    ∀ k, Integrable k .haar → Spectral.constant r (act k f) = act k (Spectral.constant r f)
def St_levi : Prop := Each E fun a n θ r => ∀ r' ≥ 1, Tail a n θ r → Tail a n θ r' → SmallP a n θ r r'
def St_rest : Prop := Each E fun a n θ r => (∀ i ≥ 1, ∀ j ≥ 1, i + j = r → SmallP a n θ i j) → SmallOn a n θ r (Spectral.cusp r E)ᗮ
def St_tail : Prop := Each E fun a n θ r => SmallOn a n θ r (Spectral.cusp r E) → SmallOn a n θ r (Spectral.cusp r E)ᗮ → Tail a n θ r
end

variable (E n) in
structure Data where
  φ : RealMat (n + 1) (n + 1) E → ℂ
  bump : Bump φ
  narrow : ∀ x ∈ unitsOff (n + 1) ∅, φ (realMat (x : GA (n + 1) E).1) ≠ 0 → |detPos x| ≤ 1 / 2
  α : SchwartzMap (Fin (n + 1) → mixedEmbedding.mixedSpace E) ℂ
  ball : ∀ y, α y ≠ 0 → ‖y‖ ≤ 1

namespace Data
variable (D : Data E n) (a : ℕ → Place E → ℂ)
def cut (b : Fin (n + 1) → Adele E) : ℂ := ∫ y, if ∀ i, y i ∈ integral E then D.α (fun i => arch (y i)) * psi (b ⬝ᵥ y) else 0
def chain : ℕ → GA (n + 1) E → ℂ
  | 0, g => whittaker 1 (((unitsOff (n + 1) ∅ : Subgroup (GA (n + 1) E)) : Set (GA (n + 1) E)).indicator fun x => D.φ (realMat x.1)) g
  | i + 1, g => ∫ x, D.cut ((g * x⁻¹).1 (.last n)) * chain i (g * x⁻¹) * ker (a i) D.φ (n + 2) 0 x ∂.haar
def twisted (y : Fin (n + 1) → Adele E) (g : GA (n + 1) E) : ℂ :=
  ∑' γ, D.chain a (n + 1) (global γ * g) * psi ((global γ * g).1 (.last n) ⬝ᵥ y)
def rows (j : ℕ) (g : GA (n + 1) E) : ℂ := ∑' γ : GL (Fin (n + 1)) E,
  if ∀ i l : Fin (n + 1), j ≤ i.1 → l ≤ i → γ i l = (1 : GL (Fin (n + 1)) E) i l then D.chain a (n + 1) (global γ * g) else 0
end Data

def arc (M : ℝ) : Set (Fin n → Adele E) := {y | ∃ c : E, c ≠ 0 ∧ algebraMap E _ c ∈ cube E M ∧ ∀ i, algebraMap E _ c * y i ∈ cube E M}
def deep (v : Place E) (k : ℕ) : GA n E := Spectrum.centre (primeIdele v ^ k)
def Negligible (v : Place E) (U : GA n E → ℂ) : Prop := ∀ Ω ⊆ boundedDeterminantSet₂ n E (1 / 2), IsCompact Ω → ∀ ε > (0 : ℝ),
  ∀ᶠ k : ℕ in atTop, ∫⁻ g in Ω, ‖U (deep v k * g)‖ₑ ∂.haar ≤ .ofReal (ε ^ k)
def Major (D : Data E n) (a : ℕ → Place E → ℂ) (θ : ℝ) : Prop := ∃ B : ℝ, ∀ σ ≥ (0 : ℝ), ∃ C : ℝ, ∀ M ≥ (1 : ℝ), ∀ y ∈ arc M, ∀ x ≥ (0 : ℝ),
  n2 (wt x * D.twisted a y) ≤ .ofReal (C * M ^ (Module.finrank ℚ E * ((n + 1) * θ * σ + B)) * Real.exp (-σ * x))

section
variable (E)
def St_chain : Prop := ∀ n (D : Data E n) a, Bdd a → (∀ i, Continuous (D.chain a i) ∧ Integrable (D.chain a i) .haar ∧
    ∀ t : ℝ, ∃ Ω, IsCompact Ω ∧ ∀ x, D.chain a i x ≠ 0 → detPos x ≤ t → x ∈ Ω) ∧
  Continuous (Function.uncurry (D.twisted a)) ∧ (∀ j, Continuous (D.rows a j)) ∧ ∀ y g, D.rows a 0 (upper y * g) = adeleClassCharacter 1 (simple y) * D.rows a 0 g
def St_major : Prop := ∀ n (D : Data E n) a, Bdd a → ∀ θ ≥ 1, Tail a (n + 1) θ (n + 1) → Major D a θ
def St_dirichlet : Prop := ∀ n ≥ 1, (∃ C : ℝ, ∀ M ≥ (1 : ℝ), volume (arc M : Set (Fin n → Adele E)) ≤ .ofReal (C * M ^ (Module.finrank ℚ E * (n + 1)))) ∧
  ∀ v (Ω : Set (GA n E)), IsCompact Ω → ∃ C ≥ (1 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ g ∈ Ω, ∀ y : Fin n → Adele E, ∃ t : Fin n → E,
    (deep v k * g)⁻¹.1 *ᵥ (y + rat t) ∈ arc (E := E) (C * (pnorm v : ℝ) ^ ((k * n : ℝ) / ((n + 1) * Module.finrank ℚ E)))
def St_last : Prop := ∀ n (D : Data E n) a (θ : ℝ) v, Bdd a → (n + 1) * θ < n + 2 → Major D a θ → Negligible v (D.rows a n)
def St_rows : Prop := ∀ n (D : Data E n) a v, Bdd a → ∀ j < n, Negligible v (D.rows a (j + 1)) → Negligible v (D.rows a j)
def St_pieri : Prop := ∀ n (v : Place E) (c : ℕ → ℂ) (p : ℕ → GL (Fin n) (Loc v) → ℂ), SelfDual (localAdditiveCharacter₂ 1 v) →
  (∀ y, ∀ κ ∈ maximalCompact n v, p 0 (upper y * κ) = localAdditiveCharacter₂ 1 v (simple y)) → (∀ g, p 0 g ≠ 0 → ∃ y, ∃ κ ∈ maximalCompact n v, g = upper y * κ) →
  (∀ i g, p (i + 1) g = intAt fun x => if ∀ j l, ‖x j l‖ ≤ 1 then c i ^ (ordAt x.1.det).toNat * p i (g * x⁻¹) else 0) →
  (∀ i g, p i g ≠ 0 → ∃ y, ∀ j l, ‖(upper y * g : GL (Fin n) (Loc v)) j l‖ ≤ 1) ∧
  ∀ i ≤ n, ∀ k : ℕ, p i (heckeMatrix (fin v (primeIdele v) ^ k) i) = (∏ j ∈ Finset.range i, (pnorm v : ℂ) ^ j * c j) ^ k
def St_one : Prop := ∀ n, ∃ D : Data E n, ∀ a, Bdd a → D.rows a 0 1 ≠ 0
def St_deep : Prop := ∀ n (D : Data E n) a v k g, Bdd a → SelfDual (localAdditiveCharacter₂ 1 v) → comp v g ∈ maximalCompact (n + 1) v →
  D.rows a 0 (deep v k * g) = (∏ j ∈ Finset.range (n + 1), (pnorm v : ℂ) ^ j * a j v / (pnorm v : ℂ) ^ (n + 2)) ^ k * D.rows a 0 g
def St_circle : Prop := ∀ (a : ℕ → Place E → ℂ) v, Bdd a → SelfDual (localAdditiveCharacter₂ 1 v) → ∀ n ≥ 1, ∀ θ ≥ (1 : ℝ), (∀ i < n, a i v ≠ 0) → n * θ < n + 1 → ¬Tail a n θ n
def St_end : Prop := ∀ (a : ℕ → Place E → ℂ) v, Bdd a → SelfDual (localAdditiveCharacter₂ 1 v) → ∀ n ≥ 1, ∀ θ ≥ (1 : ℝ), (∀ i < n, a i v ≠ 0) → n * θ < n + 1 →
  ¬∀ r ∈ Set.Icc 1 n, Hyp a n θ r .univ
end

end GeneralLinearForms.Arcs
