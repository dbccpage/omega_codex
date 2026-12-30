import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def ad (i l j : ℕ) : Finset (ℕ × ℕ) := (Finset.range (i + 1) ×ˢ Finset.range (l + 1)).filter fun p => p.1 + p.2 = j
section
variable {k : Type} [Field k] [NumberField k] {n i l : ℕ}
def localMatrixSize (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : ℝ :=
  max 1 (max ‖fun p : Fin n × Fin n => x.val p.1 p.2‖ ‖fun p : Fin n × Fin n => x.inv p.1 p.2‖)
def hh (g : G k n) : ℝ := (1 + nm (glInfiniteComponent g)) * ∏ᶠ v, localMatrixSize v (gv v g)
def HasModerateGrowthOfOrder (r : ℕ) (Φ : G k n → ℂ) : Prop := Continuous Φ ∧ ∃ C, ∀ g, ‖Φ g‖ ≤ C * hh g ^ r
def IsRapidlyDecreasingOnBands (φ : G k n → ℂ) : Prop := ∀ (r : ℕ) (a b : ℝ), ∃ C, ∀ g, lnd g ∈ Set.Icc a b → ∃ γ, ‖φ g‖ * hh (rat γ * g) ^ r ≤ C
def InAdelicMaximalCompact (κ : G k n) : Prop := transposeInverse₃ (glInfiniteComponent κ) = glInfiniteComponent κ ∧ ∀ v, gv v κ ∈ KO v n
def PP (z : (Ad k)ˣ) (c : ℂ) (Θ : G k (i + l) → ℂ) : Prop := (∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) ∧
  (∀ γ γ' g, Θ (bl (rat γ) (rat γ') * g) = Θ g) ∧ ∀ g, Θ (blockScalarDiagonal i z * g) = c * Θ g
def CentralExponentRelation (i l : ℕ) (z : (Ad k)ˣ) (c : ℂ) (w y : ℝ) (ω : (Ad k)ˣ →* ℂ) : Prop := 0 < i ∧ 0 < w ∧ lnd (blockScalarDiagonal i z : G k i) = -w ∧ IsChar ω ∧
  c * exp ((y + l / 2) * w) = ω z
variable [AdeleTopologyProperties k]
def ct (i : ℕ) (Φ : G k n → ℂ) (g : G k n) : ℂ := avg fun x : Blk n i → Ad k => Φ (uni x * g)
variable (k n) in
def mb (w : ℝ) : Measure (G k n) := (qm k n n).restrict {g | lnd g ∈ Set.Ico 0 w}
structure ModerateHeckeVector (S : Finset (Pl k)) (b : Sys k) (ω : (Ad k)ˣ →* ℂ) (e : G k n → ℂ) : Prop where
  mg : HasModerateGrowthOfOrder 0 e
  sp : In ω S b e
  lev : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M e
  fin : FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => e (g * jE o)})
  rd : IsRapidlyDecreasingOnBands e
def dnI (y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (d : G k l) (a : G k i) : ℂ := Θ (bl a d) * exp (-(y + l / 2) * lnd a) * e (transposeInverse₃ a)
def dn (w y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (d : G k l) : ℂ := (∫ a, dnI y e Θ d a ∂mb k i w) * exp (i / 2 * lnd d)
end

structure AdelicHeightRules (k : Type) [Field k] [NumberField k] (n : ℕ) : Prop where
  one : ∀ g : G k n, 1 ≤ hh g ∧ hh g⁻¹ = hh g ∧ hh (transposeInverse₃ g) ≤ (n + 1) * hh g ∧ ∀ h : G k n, hh (g * h) ≤ hh g * hh h
  cont : Continuous (hh : G k n → ℝ)
  jE : ∀ y : GL (Fin n) (EE k), hh (jE y) = 1 + nm y
  jF : ∀ (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)), hh (finitePlaceEmbedding v x) ≤ 3 * localMatrixSize v x
  zr : ∀ (x : Fin n → ℝ) B, 0 ≤ B → (∀ j, |x j| ≤ B) → hh (dg fun j => zr k (x j) : G k n) ≤ 3 * Real.exp B
  bl : ∀ l (a : G k n) (d : G k l), hh (bl a d) ≤ hh a * hh d
def St_ht : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), AdelicHeightRules k n
def St_ht2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), ∃ c : ℕ, (∀ g : G k n, |lnd g| ≤ c * (1 + Real.log (hh g))) ∧
  ∀ γ (x : Fin n → ℝ) j, |x j| ≤ c * Real.log (hh (rat γ * dg fun j => zr k (x j) : G k n))
def AdelicIwasawaDecomposition₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ), InAdelicMaximalCompact (1 : G k n) ∧ (∀ κ : G k n, InAdelicMaximalCompact κ → InAdelicMaximalCompact κ⁻¹ ∧ lnd κ = 0 ∧ (∀ κ' : G k n, InAdelicMaximalCompact κ' → InAdelicMaximalCompact (κ * κ')) ∧
  ∀ i, InAdelicMaximalCompact (bl (1 : G k i) κ)) ∧ ∀ g : G k n, ∃ (y : G k n) (t : Fin n → (Ad k)ˣ) (κ : G k n), Uni y ∧ InAdelicMaximalCompact κ ∧ g = y * dg t * κ
def ModerateGrowthHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (Φ : G k n → ℂ) M, Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → Lev Set.univ M Φ →
  (∀ x : G k n, ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin n) (EE k), ‖Φ (jE y * x)‖ ≤ C * nm y ^ r) → ∃ r, HasModerateGrowthOfOrder r Φ
def BandVolumeFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), 0 < n → (∀ a b : ℝ, qm k n n {g | lnd g ∈ Set.Icc a b} < ⊤) ∧ ∀ (z : (Ad k)ˣ) (w : ℝ) (F : G k n → ℂ),
  0 < w → lnd (blockScalarDiagonal n z : G k n) = -w → Measurable F → IsInvariantRationalUnipotentFromRow n F → (∀ g, F (blockScalarDiagonal n z * g) = F g) →
    (∀ y : G k n, ∫ g, F (g * y) ∂mb k n w = ∫ g, F g ∂mb k n w) ∧ ∫ g, F (transposeInverse₃ g) ∂mb k n w = ∫ g, F g ∂mb k n w
def RapidDecayStability : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (e : G k n → ℂ), IsRapidlyDecreasingOnBands e → IsRapidlyDecreasingOnBands (e ∘ transposeInverse₃) ∧ (∀ c : ℂ, IsRapidlyDecreasingOnBands fun g => e g * exp (c * lnd g)) ∧
  (∀ r (F : G k n → ℂ) a b, HasModerateGrowthOfOrder r F → IsInvariantRationalUnipotentFromRow n F → ∃ C, ∀ g, lnd g ∈ Set.Icc a b → ‖F g * e g‖ ≤ C) ∧ (0 < n → (∀ z g, ‖e (blockScalarDiagonal n z * g)‖ = ‖e g‖) →
    (∃ C, ∀ g, ‖e g‖ ≤ C) ∧ ∀ r : ℕ, ∃ c : ℕ, ∀ a b : ℝ, ∃ C, ∀ g : G k n, lnd g ∈ Set.Icc a b → ∃ γ, ∀ y : G k n,
      ‖e (g * y)‖ * hh (rat γ * g) ^ r ≤ C * hh y ^ c)
def ConvolutionGrowthAndCuspidalDecay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) M (α : G k m → ℝ) (F : G k m → ℂ), 0 < m → Ker M α → HasModerateGrowthOfOrder r F → HasModerateGrowthOfOrder r (cv α F) ∧ (IsCuspidalFunction₂ F → IsRapidlyDecreasingOnBands (cv α F))
def St_iota : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (D : G k n → ℂ), Continuous D → IsCuspidalFunction₂ D → IsCuspidalFunction₂ (D ∘ transposeInverse₃)
def St_per : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (F : X → ℂ) (w : ℝ) (c : ℂ), Measurable l → 0 < w → c ≠ 0 →
  (∀ a b, IntegrableOn F {x | l x ∈ Set.Icc a b} μ) →
  (∀ a b, ∫ x in {x | l x ∈ Set.Ico (a + w) (b + w)}, F x ∂μ = c * ∫ x in {x | l x ∈ Set.Ico a b}, F x ∂μ) →
  (∀ y : ℂ, exp (y * w) = c → ∫ x in {x | l x ∈ Set.Ico 0 w}, F x * exp (-y * l x) ∂μ = 0) →
  ∀ a b, ∫ x in {x | l x ∈ Set.Icc a b}, F x ∂μ = 0
def St_adj : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) M (α : G k m → ℝ) (z : (Ad k)ˣ) (w : ℝ) (c c' : ℂ) (F H : G k m → ℂ), 0 < m → Ker M α → 0 < w →
  lnd (blockScalarDiagonal m z : G k m) = -w → HasModerateGrowthOfOrder r F → IsInvariantRationalUnipotentFromRow m F → Continuous H → IsInvariantRationalUnipotentFromRow m H → IsRapidlyDecreasingOnBands H → c * c' = 1 →
  (∀ g, F (blockScalarDiagonal m z * g) = c * F g ∧ H (blockScalarDiagonal m z * g) = c' * H g) → ∫ g, cv α F g * H g ∂mb k m w = ∫ g, F g * cv α H g ∂mb k m w
def DoubleSmoothingTwistedCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) h φ hφ M (α : G k m → ℝ) (y : ℂ), Pure ⟨m, h, φ, hφ⟩ → IsModulus₂ Set.univ M → Ker M α → ∃ S b ω, IsChar ω ∧
  ModerateHeckeVector S b ω fun g => cv α (cv α fun x => φ x * exp (y * lnd x)) g * exp (-(y.re : ℂ) * lnd g)
def NonzeroCuspidalEigenfunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m r : ℕ) (z : (Ad k)ˣ) (w : ℝ) (c : ℂ) (D : G k m → ℂ), 0 < m → 0 < w → lnd (blockScalarDiagonal m z : G k m) = -w → HasModerateGrowthOfOrder r D →
  IsCuspidalFunction₂ D → D ≠ 0 → (∀ g, D (blockScalarDiagonal m z * g) = c * D g) → ∃ (y : ℝ) (S : Finset (Pl k)) (b : Sys k) (ω : (Ad k)ˣ →* ℂ) (e : G k m → ℂ),
    CentralExponentRelation m 0 z c w y ω ∧ ModerateHeckeVector S b ω e ∧ ∫ g, D g * exp (-(y : ℂ) * lnd g) * e (transposeInverse₃ g) ∂mb k m w ≠ 0
def ConstantTermModerateGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) (Φ : G k (i + l) → ℂ), HasModerateGrowthOfOrder r Φ → IsInvariantRationalUnipotentFromRow (i + l) Φ → HasModerateGrowthOfOrder r (ct i Φ) ∧ PP 1 1 (ct i Φ) ∧
  (∀ v a, Sat v Φ a → Sat v (ct i Φ) a) ∧ ∀ (Φ' : G k (i + l) → ℂ) (c : ℂ), Continuous Φ' → ct i (c • Φ + Φ') = c • ct i Φ + ct i Φ'
def ConstantTermTransitivity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l i' : ℕ) (Φ : G k (i + l) → ℂ), i' < i → Continuous Φ → IsInvariantRationalUnipotentFromRow (i + l) Φ → ct i' Φ = 0 →
  ∀ g : G k (i + l), avg (fun x : Blk i i' → Ad k => ct i Φ (bl (uni x) (1 : G k l) * g)) = 0
def St_sat : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i l : ℕ) ϖ (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ), Unif v ϖ →
  (∀ (x : Blk (i + l) i → v.adicCompletion k) g, θ (uni x * g) = θ g) → (∀ x ∈ KO v (i + l), ∀ g, θ (g * x) = θ g) → ∀ j ≤ i + l,
    ∑ᶠ h ∈ MulAction.orbit (KO v (i + l)) ((blockScalarDiagonal j ϖ : GL (Fin (i + l)) _) : _ ⧸ KO v (i + l)), θ h.out =
    ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) *
      ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
        ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l), θ (bl h.out h'.out)
def St_nil : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (i l : ℕ) (a : Multiset ℂ) (A B : ℕ → R), a.card = i + l → A 0 = 1 → B 0 = 1 →
  (∀ j ≤ i + l, ∑ p ∈ ad i l j, A p.1 * B p.2 = algebraMap ℂ R (a.esymm j)) →
  ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval (A i) P = 0
def St_pol : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (i l : ℕ) ϖ (a : Multiset ℂ), Unif u ϖ → ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ Θ : G k (i + l) → ℂ,
  (∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) → Sat u Θ a → ∀ g : G k (i + l),
    P.sum (fun j c => c * Θ ((finitePlaceEmbedding u (blockScalarDiagonal i ϖ) : G k (i + l)) ^ j * g)) = 0
def St_eig : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (A : Set V) (P : Polynomial ℂ), P ≠ 0 →
  (∃ x ∈ A, x ≠ 0) → (∀ x ∈ A, Polynomial.aeval T P x = 0) → ∃ (Q : Polynomial ℂ) (c : ℂ), (∃ x ∈ A, Polynomial.aeval T Q x ≠ 0) ∧
    ∀ x ∈ A, T (Polynomial.aeval T Q x) = c • Polynomial.aeval T Q x
def St_dvd : Prop := ∀ (i l : ℕ) (a b : Multiset ℂ) (x : ℕ → ℂ), a.card = i + l → b.card = i →
  (∀ j ≤ i + l, ∑ p ∈ ad i l j, b.esymm p.1 * x p.2 = a.esymm j * x 0) →
  (x 0 ≠ 0 → b ≤ a) ∧ (b ≤ a → ∀ r ≤ l, x r = (a - b).esymm r * x 0)
def ConstantTermPairingProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) z c w y ω, CentralExponentRelation i l z c w y ω → ∃ r', ∀ (Θ : G k (i + l) → ℂ) (e : G k i → ℂ), HasModerateGrowthOfOrder r Θ → PP z c Θ →
  Continuous e → IsInvariantRationalUnipotentFromRow i e → IsRapidlyDecreasingOnBands e → (∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g) → (∀ d, Integrable (dnI y e Θ d) (mb k i w)) ∧
    HasModerateGrowthOfOrder r' (dn w y e Θ) ∧ IsInvariantRationalUnipotentFromRow l (dn w y e Θ) ∧ ∀ (x : G k i) d, dn w y e (fun g => Θ (g * bl x 1)) d =
      exp ((y + l / 2) * lnd x) * dn w y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d
def ConstantTermSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) z c w y ω (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) S b v a, CentralExponentRelation i l z c w y ω → HasModerateGrowthOfOrder r Θ → PP z c Θ →
  ModerateHeckeVector S b ω e → v ∉ S → Sat v Θ a → (dn w y e Θ ≠ 0 → (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) ≤ a) ∧
    ((b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) ≤ a → Sat v (dn w y e Θ) (a - (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ))))

end GeneralLinearForms.GodementJacquet
